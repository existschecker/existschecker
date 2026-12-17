from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState
from ast_types import (
    AtomicFormula,
    Forall,
    RefPrimPred,
    RefStruct,
    RefStructField,
    Struct,
    StructMemberField,
    StructVar,
    Term,
    Var,
)
from formatter import ExprFormatter
from logic_utils import (
    AlphaEquiv,
    Substitutor,
    alpha_safe_formula,
    beta_reduction_formula,
    collect_vars,
    mapping_adapter,
)
from to_html import Renderer


def _analyze_source(tmp_path, filename: str, source: str):
    file_path = tmp_path / filename
    file_path.write_text(source, encoding="utf-8")
    uri = uris.from_fs_path(str(file_path))
    assert uri is not None
    path = uris.to_fs_path(uri)
    assert path is not None
    analyzer = Analyzer()
    diags = analyzer.analyze(path)
    return analyzer, path, uri, diags


PRELUDE = """equality equal tex infix "="

primitive predicate in arity 2 tex infix "\\in"

definition predicate subset(x, y) as \\forall z (in(z, x) \\to in(z, y))

struct Lang {
  field {
    var,
    const
  }
  condition {
    c_var: subset(var, var)
  }
}

struct SubsetOf(X) {
  field {
    elem
  }
  condition {
    is_sub: subset(elem, X)
  }
}

struct Structure(lang: Lang) {
  field {
    dom,
    interp
  }
  condition {
    dom_ok: subset(dom, dom),
    interp_ok: subset(lang.const, dom)
  }
}

struct Assignment(lang: Lang, M: Structure(lang)) {
  field {
    val
  }
  condition {
    val_ok: subset(lang.var, val) \\wedge subset(val, M.dom)
  }
}
"""


def test_parameterized_struct_end_to_end(tmp_path):
    source = PRELUDE + """
struct Pair(lang: Lang) {
  field {
    M: Structure(lang),
    a: Assignment(lang, M)
  }
  condition {
    pair_ok: subset(a.val, M.dom)
  }
}

struct Structure predicate has_const(c) as in(c, lang.const) \\wedge in(c, dom)

theorem subsetof_trans \\forall X \\forall s: SubsetOf(X) \\forall z (in(z, s.elem) \\to in(z, X)) {
  any X, s: SubsetOf(X), z {
    assume in(z, s.elem) {
      apply invoke s.is_sub for z
    }
  }
}

theorem structure_const_in_dom \\forall L: Lang \\forall M: Structure(L) \\forall c (in(c, L.const) \\to M.has_const(c)) {
  any L: Lang, M: Structure(L), c {
    assume in(c, L.const) {
      apply invoke M.interp_ok for c
      connect in(c, L.const) \\wedge in(c, M.dom)
      assert M.has_const(c)
    }
  }
}

theorem assignment_var_in_dom \\forall L: Lang \\forall M: Structure(L) \\forall a: Assignment(L, M) \\forall v (in(v, L.var) \\to in(v, M.dom)) {
  any L: Lang, M: Structure(L), a: Assignment(L, M), v {
    assume in(v, L.var) {
      split a.val_ok
      apply invoke subset(L.var, a.val) for v
      apply invoke subset(a.val, M.dom) for v
    }
  }
}

theorem pair_uses_nested_dependent_field \\forall L: Lang \\forall p: Pair(L) \\forall v (in(v, L.var) \\to in(v, p.M.dom)) {
  any L: Lang, p: Pair(L), v {
    assume in(v, L.var) {
      apply invoke assignment_var_in_dom for L, p.M, p.a, v
    }
  }
}

theorem partial_apply_dependent \\forall L: Lang (\\forall M: Structure(L) \\forall c (in(c, L.const) \\to M.has_const(c))) {
  any L: Lang {
    apply structure_const_in_dom for L, _, _
  }
}

theorem partial_apply_and_use \\forall L: Lang \\forall M: Structure(L) \\forall a: Assignment(L, M) \\forall v (in(v, L.var) \\to in(v, M.dom)) {
  any L: Lang {
    apply assignment_var_in_dom for L, _, _, _
    any M: Structure(L), a: Assignment(L, M), v {
      assume in(v, L.var) {
        apply invoke \\forall M: Structure(L) \\forall a: Assignment(L, M) \\forall v (in(v, L.var) \\to in(v, M.dom)) for M, a, v
      }
    }
  }
}

theorem dom_unique \\forall L: Lang \\forall M: Structure(L) \\exists! d (equal(d, M.dom)) {
  any L: Lang, M: Structure(L) {
    assert equal(M.dom, M.dom)
    any d' {
      assume equal(d', M.dom) {
        assert equal(d', M.dom)
      }
    }
    connect equal(M.dom, M.dom) \\wedge \\forall d' (equal(d', M.dom) \\to equal(d', M.dom))
    characterize for M.dom conclude \\exists! d (equal(d, M.dom))
  }
}

struct Structure constant domcon by dom_unique

theorem use_struct_con_on_param_struct \\forall L: Lang \\forall p: Pair(L) (equal(p.M.domcon, p.M.dom)) {
  any L: Lang, p: Pair(L) {
    assert p.M.domcon.existence
  }
}

theorem use_struct_con_uniq \\forall L: Lang \\forall M: Structure(L) \\forall d (equal(d, M.dom) \\to equal(d, M.domcon)) {
  any L: Lang, M: Structure(L), d {
    assume equal(d, M.dom) {
      apply invoke M.domcon.uniqueness for d
    }
  }
}

theorem substitute_preserves_free_struct_var \\forall X \\forall Y \\forall s: SubsetOf(X) (equal(X, Y) \\wedge in(X, s.elem) \\to in(Y, s.elem)) {
  any X, Y, s: SubsetOf(X) {
    assume equal(X, Y) \\wedge in(X, s.elem) {
      split equal(X, Y) \\wedge in(X, s.elem)
      substitute in(X, s.elem) for X: Y
      assert in(Y, s.elem)
    }
  }
}
"""
    analyzer, path, uri, diags = _analyze_source(tmp_path, "param_struct_ok.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags

    units = analyzer.old_workspace.file_units[path]
    assign_unit = next(u for u in units if isinstance(u.elaborated_unit.ast, Struct) and u.elaborated_unit.ast.name == "Assignment")

    # Formatter checks
    lang_ref = RefStruct("Lang")
    struct_ref = RefStruct("Structure")
    assign_ref = RefStruct("Assignment")
    l_var = StructVar("L", lang_ref)
    m_var = StructVar("M", struct_ref, (l_var,))
    a_var = StructVar("a", assign_ref, (l_var, m_var))
    f = Forall(l_var, Forall(m_var, Forall(a_var, AtomicFormula(RefPrimPred("in"), (Var("x"), StructMemberField(m_var, RefStructField("dom"), None))))))
    formatted = ExprFormatter(assign_unit.decl, "source").pretty_formula(f)
    assert formatted == "\\forall L: Lang\\forall M: Structure(L)\\forall a: Assignment(L, M) (in( x , M.dom ))"

    # PROOF STATUS & HTML rendering for parameterized struct
    assign_line = assign_unit.lexed_unit.tokens[0].line - 1
    html = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=assign_line, character=0)))
    assert "✅Passed" in html
    assert "<td>param</td>" in html
    assert "<td>field</td>" in html
    assert "Structure" in html

    rendered = Renderer(assign_unit.decl, assign_unit.checked_unit.proofs).render_node(assign_unit.elaborated_unit.ast)
    assert "Assignment" in rendered
    assert "Structure" in rendered


def test_logic_utils_parameterized_struct():
    lang_ref = RefStruct("Lang")
    struct_ref = RefStruct("Structure")
    in_pred = RefPrimPred("in")

    # AlphaEquiv positive: renaming dependent StructVar binders
    l1 = StructVar("L", lang_ref)
    m1 = StructVar("M", struct_ref, (l1,))
    f1 = Forall(l1, Forall(m1, AtomicFormula(in_pred, (Var("x"), StructMemberField(m1, RefStructField("dom"), None)))))

    l2 = StructVar("lang", lang_ref)
    m2 = StructVar("N", struct_ref, (l2,))
    f2 = Forall(l2, Forall(m2, AtomicFormula(in_pred, (Var("x"), StructMemberField(m2, RefStructField("dom"), None)))))

    assert AlphaEquiv().alpha_equiv(f1, f2)

    # AlphaEquiv negative: mismatched type_args
    la = StructVar("L1", lang_ref)
    lb = StructVar("L2", lang_ref)
    ma = StructVar("M", struct_ref, (la,))
    mb = StructVar("M", struct_ref, (lb,))
    fa = Forall(la, Forall(lb, Forall(ma, AtomicFormula(in_pred, (Var("x"), StructMemberField(ma, RefStructField("dom"), None))))))
    fb = Forall(la, Forall(lb, Forall(mb, AtomicFormula(in_pred, (Var("x"), StructMemberField(mb, RefStructField("dom"), None))))))
    assert not AlphaEquiv().alpha_equiv(fa, fb)

    # collect_vars collects free vars inside Forall StructVar type_args
    free_l = StructVar("L_free", lang_ref)
    bound_m = StructVar("M", struct_ref, (free_l,))
    f_free = Forall(bound_m, AtomicFormula(in_pred, (Var("x"), Var("x"))))
    fv, bv, _, _, _, _ = collect_vars(f_free)
    assert free_l in fv
    assert bound_m in bv

    # Capture-avoiding substitution with nested dependent StructVar
    x_var = Var("X")
    sub_ref = RefStruct("SubsetOf")
    s_x = StructVar("s", sub_ref, (x_var,))
    f_cap = Forall(s_x, AtomicFormula(in_pred, (x_var, StructMemberField(s_x, RefStructField("elem"), None))))
    # Substitute X -> s (collides with bound struct var name "s")
    mapping: dict[Term, Term] = {x_var: Var("s")}
    renamed = alpha_safe_formula(f_cap, mapping)
    substituted = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))
    assert isinstance(substituted, Forall)
    assert isinstance(substituted.var, StructVar)
    assert substituted.var.name != "s"
    assert substituted.var.type_args == (Var("s"),)
    assert isinstance(substituted.body, AtomicFormula)
    assert substituted.body.args[0] == Var("s")
    assert substituted.body.args[1] == StructMemberField(substituted.var, RefStructField("elem"), None)

    # Free StructVar whose type_args mentions outer `x` inside inner `\forall x` (test46 case)
    box_ref = RefStruct("Box")
    pair_ref = RefStruct("BoxPair")
    x = Var("x")
    z = Var("z")
    b_x = StructVar("b", box_ref, (x,))
    b_v = StructMemberField(b_x, RefStructField("v"), None)
    e_inner_x = Forall(x, AtomicFormula(in_pred, (b_v, x)))
    e_inner_z = Forall(z, AtomicFormula(in_pred, (b_v, z)))
    assert AlphaEquiv().alpha_equiv(e_inner_x, e_inner_z)
    assert AlphaEquiv().alpha_equiv(e_inner_z, e_inner_x)

    # Same for nested StructMemberField p.b.v under inner `\forall x`
    p_x = StructVar("p", pair_ref, (x,))
    p_b = StructMemberField(p_x, RefStructField("b"), box_ref, (x,))
    p_b_v = StructMemberField(p_b, RefStructField("v"), None)
    assert AlphaEquiv().alpha_equiv(
        Forall(x, AtomicFormula(in_pred, (p_b_v, x))),
        Forall(z, AtomicFormula(in_pred, (p_b_v, z))),
    )

    # collect_vars sees outer `x` from free b: Box(x) even inside `\forall x`
    fv_inner, bv_inner, _, _, _, _ = collect_vars(e_inner_x)
    assert x in fv_inner
    assert b_x in fv_inner
    assert x in bv_inner

    # alpha_safe_formula renames ONLY bound `x`, leaving free b: Box(x)'s type_args intact
    renamed_inner = alpha_safe_formula(e_inner_x, {x: Var("y")})
    assert isinstance(renamed_inner, Forall)
    assert isinstance(renamed_inner.var, Var)
    assert renamed_inner.var.name != "x"
    assert isinstance(renamed_inner.body, AtomicFormula)
    assert renamed_inner.body.args[0] == b_v
    assert renamed_inner.body.args[1] == renamed_inner.var

    # Substitutor leaves free b: Box(x)'s type_args intact when substituting inner bound x -> y
    y = Var("y")
    sub_body = Substitutor(({x: y}, {}, {})).substitute_formula(AtomicFormula(in_pred, (b_v, x)))
    assert sub_body == AtomicFormula(in_pred, (b_v, y))

    # Substitutor DOES rewrite bound StructVar's type_args in Forall(b: Box(x), ...)
    sub_forall = Substitutor(({x: y}, {}, {})).substitute_formula(Forall(b_x, AtomicFormula(in_pred, (b_v, x))))
    b_y = StructVar("b", box_ref, (y,))
    b_y_v = StructMemberField(b_y, RefStructField("v"), None)
    assert sub_forall == Forall(b_y, AtomicFormula(in_pred, (b_y_v, y)))


def test_soundness_arity_and_kind_errors(tmp_path):
    # 1. Missing type argument
    src_missing = PRELUDE + """
theorem bad \\forall M: Structure (subset(M.dom, M.dom)) {
  any M: Structure {
    assert M.dom_ok
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_missing_arg.proof", src_missing)
    assert any("expects 1 type argument(s), got 0" in d.message for d in diags[uri]), diags[uri]

    # 2. Extra type argument on non-parameterized struct
    src_extra = PRELUDE + """
theorem bad \\forall x \\forall L: Lang(x) (subset(L.var, L.var)) {
  any x, L: Lang(x) {
    assert L.c_var
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_extra_arg.proof", src_extra)
    assert any("expects 0 type argument(s), got 1" in d.message for d in diags[uri]), diags[uri]

    # 3. Untyped var passed for struct param
    src_untyped = PRELUDE + """
theorem bad \\forall x \\forall M: Structure(x) (subset(M.dom, M.dom)) {
  any x, M: Structure(x) {
    assert M.dom_ok
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_untyped_for_struct.proof", src_untyped)
    assert any("Struct Lang is expected" in d.message for d in diags[uri]), diags[uri]

    # 4. Wrong struct type passed for struct param
    src_wrong_struct = PRELUDE + """
theorem bad \\forall X \\forall s: SubsetOf(X) \\forall M: Structure(s) (subset(M.dom, M.dom)) {
  any X, s: SubsetOf(X), M: Structure(s) {
    assert M.dom_ok
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_wrong_struct.proof", src_wrong_struct)
    assert any("Struct Lang is expected" in d.message and "got SubsetOf" in d.message for d in diags[uri]), diags[uri]


def test_soundness_dependent_type_arg_mismatch(tmp_path):
    # 1. Mismatch in `any`: Assignment(L1, M2) where M2: Structure(L2)
    src_any = PRELUDE + """
theorem bad \\forall L1: Lang \\forall L2: Lang \\forall M2: Structure(L2) \\forall a: Assignment(L1, M2) (subset(L1.var, L1.var)) {
  any L1: Lang, L2: Lang, M2: Structure(L2), a: Assignment(L1, M2) {
    assert L1.c_var
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_dep_any.proof", src_any)
    assert any("type argument mismatch" in d.message.lower() for d in diags[uri]), diags[uri]

    # 2. Mismatch in `axiom` quantifier
    src_axiom = PRELUDE + """
axiom bad \\forall L1: Lang \\forall L2: Lang \\forall M2: Structure(L2) \\forall a: Assignment(L1, M2) (subset(a.val, M2.dom))
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_dep_axiom.proof", src_axiom)
    assert any("type argument mismatch" in d.message.lower() for d in diags[uri]), diags[uri]

    # 3. Mismatch in `struct` field
    src_struct = PRELUDE + """
struct BadPair(L1: Lang, L2: Lang) {
  field {
    M2: Structure(L2),
    a: Assignment(L1, M2)
  }
  condition {
    ok: subset(M2.dom, M2.dom)
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_dep_struct.proof", src_struct)
    assert any("type argument mismatch" in d.message.lower() for d in diags[uri]), diags[uri]

    # 4. Mismatch in `apply`: passing M2: Structure(L2) where Structure(L1) is expected
    src_apply = PRELUDE + """
theorem helper \\forall L: Lang \\forall M: Structure(L) (subset(L.const, M.dom)) {
  any L: Lang, M: Structure(L) {
    assert M.interp_ok
  }
}

theorem bad \\forall L1: Lang \\forall L2: Lang \\forall M2: Structure(L2) (subset(L1.const, M2.dom)) {
  any L1: Lang, L2: Lang, M2: Structure(L2) {
    apply helper for L1, M2
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_apply_mismatch.proof", src_apply)
    assert any("type argument mismatch" in d.message.lower() for d in diags[uri]), diags[uri]

    # 5. Soundness of partial apply skipping depended-on variable (even with identical name `L`!)
    src_partial_skip = PRELUDE + """
theorem helper \\forall L: Lang \\forall M: Structure(L) (subset(L.const, M.dom)) {
  any L: Lang, M: Structure(L) {
    assert M.interp_ok
  }
}

theorem bad \\forall L: Lang \\forall M: Structure(L) \\forall L2: Lang (subset(L2.const, M.dom)) {
  any L: Lang, M: Structure(L) {
    apply helper for _, M
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_partial_skip.proof", src_partial_skip)
    assert any("depends on skipped quantifier variable" in d.message for d in diags[uri]), diags[uri]


def test_soundness_scope_leakage_and_struct_con(tmp_path):
    # 1. Scope leakage via `some` where local var `w` appears ONLY inside `SubsetOf(w)` type_args
    src_leak = PRELUDE + """
theorem bad \\forall y (\\exists w (equal(w, y)) \\to \\forall s: SubsetOf(y) (subset(s.elem, s.elem))) {
  any y {
    assume \\exists w (equal(w, y)) {
      some w such \\exists w (equal(w, y)) {
        any s: SubsetOf(w) {
          any z {
            assume in(z, s.elem) {
              assert in(z, s.elem)
            }
          }
          fold for subset conclude subset(s.elem, s.elem)
        }
      }
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_scope_leak.proof", src_leak)
    assert any("Conclusion depends on local variable w" in d.message for d in diags[uri]), diags[uri]

    # 2. Invalid struct constant theorem (extra / wrong parameter quantifiers)
    src_bad_con = PRELUDE + """
theorem bad_thm \\forall L1: Lang \\forall L2: Lang \\forall M: Structure(L1) \\exists! d (equal(d, M.dom)) {
  any L1: Lang, L2: Lang, M: Structure(L1) {
    assert equal(M.dom, M.dom)
    any d' {
      assume equal(d', M.dom) {
        assert equal(d', M.dom)
      }
    }
    connect equal(M.dom, M.dom) \\wedge \\forall d' (equal(d', M.dom) \\to equal(d', M.dom))
    characterize for M.dom conclude \\exists! d (equal(d, M.dom))
  }
}

struct Structure constant bad_con by bad_thm
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad_struct_con.proof", src_bad_con)
    assert any("is not a form of" in d.message for d in diags[uri]), diags[uri]
