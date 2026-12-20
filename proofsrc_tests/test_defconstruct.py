from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState
from ast_types import DefConStruct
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

theorem subset_refl \\forall x (subset(x, x)) {
  any x {
    any z {
      assume in(z, x) {}
    }
    fold for subset conclude subset(x, x)
  }
}

axiom a_exists \\exists! x (equal(x, x) \\wedge subset(x, x))
theorem a_ex \\exists! x (equal(x, x) \\wedge subset(x, x)) {
  assert a_exists
}
definition constant cA by a_ex

axiom b_exists \\exists! x (subset(x, cA))
theorem b_ex \\exists! x (subset(x, cA)) {
  assert b_exists
}
definition constant cB by b_ex

struct Lang {
  field {
    var,
    const
  }
  condition {
    c_var: subset(var, var)
  }
}

theorem lang_canon_ex \\forall L: Lang \\exists! y (equal(y, L.var)) {
  any L: Lang {
    any y' {
      assume equal(y', L.var) {}
    }
    connect equal(L.var, L.var) \\wedge \\forall y' (equal(y', L.var) \\to equal(y', L.var))
    characterize for L.var conclude \\exists! y (equal(y, L.var))
  }
}

struct Lang constant canon by lang_canon_ex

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

struct Structure predicate has_const(x) as in(x, lang.const) \\wedge in(x, dom)

theorem dom_has_const \\forall L: Lang \\forall M: Structure(L) \\forall x (in(x, L.const) \\to M.has_const(x)) {
  any L: Lang, M: Structure(L), x {
    assume in(x, L.const) {
      apply invoke M.interp_ok for x
      connect in(x, L.const) \\wedge in(x, M.dom)
      assert M.has_const(x)
    }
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

struct Wrapper(L: Lang) {
  field {
    st: Structure(L),
    asgn: Assignment(L, st)
  }
  condition {
    ok: subset(L.const, st.dom)
  }
}
"""


def test_defconstruct_end_to_end(tmp_path):
    source = PRELUDE + """
definition constant base_lang: Lang with cA, cB {
  apply subset_refl for cA
}

definition constant base_struct: Structure(base_lang) with cA, cB {
  apply subset_refl for cA
  assert cB.existence
}

definition constant base_asgn: Assignment(base_lang, base_struct) with cA {
  apply subset_refl for cA
  connect subset(cA, cA) \\wedge subset(cA, cA)
}

definition constant base_wrap: Wrapper(base_lang) with base_struct, base_asgn {
  assert base_struct.interp_ok
}

theorem use_defconstruct_members \\forall x (in(x, cB) \\to base_struct.has_const(x) \\wedge in(x, cA)) {
  any x {
    assume in(x, cB) {
      apply invoke dom_has_const for base_lang, base_struct, x
      split 2 base_struct.has_const(x)
      connect base_struct.has_const(x) \\wedge in(x, cA)
    }
  }
}

theorem use_defconstruct_field_eq_and_expand_fold equal(base_lang.var, cA) \\wedge equal(base_wrap.st.dom, cA) {
  assert base_lang.c_var
  expand subset(base_lang.var, base_lang.var) for base_lang
  fold for base_lang conclude subset(base_lang.var, base_lang.var)
  connect equal(base_lang.var, cA) \\wedge equal(base_wrap.st.dom, cA)
}

theorem use_defconstruct_struct_con equal(base_lang.canon, cA) {
  assert base_lang.canon.existence
}

theorem use_defconstruct_in_quantifier_and_construct \\forall M: Structure(base_lang) \\forall x (in(x, cB) \\to in(x, M.dom)) {
  any M: Structure(base_lang), x {
    assume in(x, cB) {
      apply invoke dom_has_const for base_lang, M, x
      split 2 M.has_const(x)
    }
  }
}

theorem use_defconstruct_nested_in_construct \\forall x (in(x, base_wrap.st.dom) \\to in(x, cA)) {
  any x {
    assume in(x, base_wrap.st.dom) {
      assert base_struct.interp_ok
      construct w: Wrapper(base_lang) with base_struct, base_asgn {
        assert in(x, cA)
      }
    }
  }
}
"""
    analyzer, path, uri, diags = _analyze_source(tmp_path, "defconstruct_ok.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags

    units = analyzer.old_workspace.file_units[path]
    dcs_unit = next(
        u for u in units
        if isinstance(u.elaborated_unit.ast, DefConStruct) and u.elaborated_unit.ast.name == "base_lang"
    )
    dcs_ast = dcs_unit.elaborated_unit.ast
    assert isinstance(dcs_ast, DefConStruct)

    # HTML rendering
    renderer = Renderer(dcs_unit.decl, dcs_unit.checked_unit.proofs)
    html = renderer.render_node(dcs_ast)
    assert "base_lang" in html
    assert "Lang" in html
    assert "with" in html

    # PROOF STATUS panel
    start_tok = dcs_unit.lexed_unit.tokens[0]
    info = analyzer.get_proofinfo(
        CursorState(uri=uri, position=lsp.Position(line=start_tok.line - 1, character=start_tok.column - 1))
    )
    assert "base_lang" in info
    assert "Passed" in info

    # Go-to-definition & references on base_lang usage
    lines = source.splitlines()
    usage_line = next(i for i, l in enumerate(lines) if "Structure(base_lang)" in l)
    usage_col = lines[usage_line].index("base_lang")
    loc = analyzer.get_definition(
        lsp.DefinitionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=usage_line, character=usage_col),
        )
    )
    assert loc is not None
    assert loc.range.start.line == start_tok.line - 1

    refs = analyzer.get_references(
        lsp.ReferenceParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=usage_line, character=usage_col),
            context=lsp.ReferenceContext(include_declaration=True),
        )
    )
    assert len(refs) >= 5

    # Completion on `base_lang.`
    dot_line = next(i for i, l in enumerate(lines) if "assert base_lang.c_var" in l)
    dot_col = lines[dot_line].index("base_lang.") + len("base_lang.")
    member_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=dot_line, character=dot_col),
        ),
        source,
    )
    member_labels = {item.label for item in member_items}
    assert {"var", "const", "c_var", "canon"} <= member_labels

    # Completion on nested `base_wrap.st.`
    nested_line = next(i for i, l in enumerate(lines) if "equal(base_wrap.st.dom, cA)" in l)
    nested_col = lines[nested_line].index("base_wrap.st.") + len("base_wrap.st.")
    nested_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=nested_line, character=nested_col),
        ),
        source,
    )
    nested_labels = {item.label for item in nested_items}
    assert {"dom", "interp", "dom_ok", "interp_ok", "has_const"} <= nested_labels

    # Signature help on `base_struct.has_const(`
    call_line = next(i for i, l in enumerate(lines) if "base_struct.has_const(x)" in l)
    call_col = lines[call_line].index("base_struct.has_const(") + len("base_struct.has_const(")
    sig = analyzer.get_signature_help(
        lsp.SignatureHelpParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=call_line, character=call_col),
        ),
        source,
    )
    assert sig is not None
    assert len(sig.signatures) == 1
    assert "base_struct.has_const(x)" in sig.signatures[0].label

    # Semantic tokens succeed
    sem = analyzer.semantic_tokens_full(
        lsp.SemanticTokensParams(text_document=lsp.TextDocumentIdentifier(uri=uri))
    )
    assert len(sem.data) > 0


def test_defconstruct_without_equality(tmp_path):
    source = """primitive predicate P arity 1
primitive predicate Q arity 1

axiom ax_a \\exists! x (P(x))
theorem thm_a \\exists! x (P(x)) {
  assert ax_a
}
definition constant cA by thm_a

struct HasP {
  field {
    x
  }
  condition {
    px: P(x)
  }
}

definition constant hp: HasP with cA {
  assert cA.existence
}

theorem use_hp P(hp.x) \\wedge P(cA) {
  assert hp.px
  connect P(hp.x) \\wedge P(cA)
}
"""
    _, _, _, diags = _analyze_source(tmp_path, "defconstruct_no_eq.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags


def test_defconstruct_errors(tmp_path):
    # 1. Condition not proved
    s1 = PRELUDE + """
definition constant bad_lang: Lang with cA, cB {
}

theorem cannot_use_bad_lang subset(bad_lang.var, bad_lang.var) {
  assert bad_lang.c_var
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad1.proof", s1)
    msgs = [d.message for d in diags[uri]]
    assert any("Condition c_var is not proved" in m for m in msgs), msgs
    assert any("bad_lang is unknown" in m for m in msgs), msgs

    # 2. Duplicate constant name
    s2 = PRELUDE + """
definition constant cA: Lang with cA, cB {
  apply subset_refl for cA
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad2.proof", s2)
    assert any("cA is already used" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 3. Unknown struct name
    s3 = PRELUDE + """
definition constant bad: NoSuchStruct with cA {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad3.proof", s3)
    assert any("NoSuchStruct is unknown" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 4. Wrong type argument arity
    s4 = PRELUDE + """
definition constant bad: Structure with cA, cB {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad4.proof", s4)
    assert any("expects 1 type argument(s)" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 5. Wrong field argument arity
    s5 = PRELUDE + """
definition constant bad: Lang with cA {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad5.proof", s5)
    assert any("expects 2 field argument(s)" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 6. Struct passed for non-struct field
    s6 = PRELUDE + """
definition constant ok_lang: Lang with cA, cB {
  apply subset_refl for cA
}

definition constant bad: Lang with ok_lang, cB {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad6.proof", s6)
    assert any("Non-struct term is expected for field var" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 7. Non-struct passed for struct parameter
    s7 = PRELUDE + """
definition constant bad: Structure(cA) with cA, cB {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad7.proof", s7)
    assert any("Struct Lang is expected for parameter lang" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 8. Dependent struct field type_args mismatch
    s8 = PRELUDE + """
definition constant lang1: Lang with cA, cB {
  apply subset_refl for cA
}

definition constant lang2: Lang with cA, cB {
  apply subset_refl for cA
}

definition constant st1: Structure(lang1) with cA, cB {
  apply subset_refl for cA
  assert cB.existence
}

definition constant st2: Structure(lang2) with cA, cB {
  apply subset_refl for cA
  assert cB.existence
}

definition constant asgn2: Assignment(lang2, st2) with cA {
  apply subset_refl for cA
  connect subset(cA, cA) \\wedge subset(cA, cA)
}

definition constant bad_wrap: Wrapper(lang1) with st1, asgn2 {
  assert st1.interp_ok
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad8.proof", s8)
    assert any("Struct type argument mismatch for field asgn" in d.message for d in diags[uri]), [d.message for d in diags[uri]]
