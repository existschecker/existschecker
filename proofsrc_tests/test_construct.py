from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState
from ast_types import Theorem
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

struct Lang {
  field {
    var,
    const
  }
  condition {
    c_var: subset(var, var)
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
"""


def test_construct_end_to_end(tmp_path):
    source = PRELUDE + """
theorem use_construct_zero_and_one_param \\forall V \\forall C \\forall D \\forall I \\forall x (subset(C, D) \\wedge in(x, C) \\to in(x, D)) {
  any V, C, D, I, x {
    assume subset(C, D) \\wedge in(x, C) {
      split subset(C, D) \\wedge in(x, C)
      apply subset_refl for V
      construct L: Lang with V, C {
        apply subset_refl for D
        substitute subset(C, D) for C: L.const
        construct M: Structure(L) with D, I {
          substitute in(x, C) for C: L.const
          apply invoke dom_has_const for L, M, x
          split 2 M.has_const(x)
          substitute in(x, M.dom) for M.dom: D
        }
      }
    }
  }
}

theorem use_construct_to_instantiate_forall_struct \\forall L: Lang \\forall D \\forall I (subset(L.const, D) \\wedge \\forall M: Structure(L) (equal(M.dom, D) \\wedge equal(M.interp, I) \\to subset(L.const, M.dom)) \\to subset(L.const, D)) {
  any L: Lang, D, I {
    assume subset(L.const, D) \\wedge \\forall M: Structure(L) (equal(M.dom, D) \\wedge equal(M.interp, I) \\to subset(L.const, M.dom)) {
      split subset(L.const, D) \\wedge \\forall M: Structure(L) (equal(M.dom, D) \\wedge equal(M.interp, I) \\to subset(L.const, M.dom))
      apply subset_refl for D
      construct M: Structure(L) with D, I {
        connect equal(M.dom, D) \\wedge equal(M.interp, I)
        apply invoke \\forall M: Structure(L) (equal(M.dom, D) \\wedge equal(M.interp, I) \\to subset(L.const, M.dom)) for M
        substitute subset(L.const, M.dom) for M.dom: D
      }
    }
  }
}

theorem use_construct_nested_struct_and_bottom \\forall L: Lang \\forall D \\forall I \\forall A (subset(L.const, D) \\wedge subset(L.var, A) \\wedge subset(A, D) \\to \\neg(\\neg(subset(L.var, A)))) {
  any L: Lang, D, I, A {
    assume subset(L.const, D) \\wedge subset(L.var, A) \\wedge subset(A, D) {
      split subset(L.const, D) \\wedge subset(L.var, A) \\wedge subset(A, D)
      apply subset_refl for D
      deny \\neg(subset(L.var, A)) {
        construct M: Structure(L) with D, I {
          substitute subset(A, D) for D: M.dom
          connect subset(L.var, A) \\wedge subset(A, M.dom)
          construct a: Assignment(L, M) with A {
            split 1 a.val_ok
            substitute subset(L.var, a.val) for a.val: A
            contradict subset(L.var, A)
          }
        }
      }
    }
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

theorem use_construct_with_struct_fields \\forall L: Lang \\forall M: Structure(L) \\forall a: Assignment(L, M) \\forall x (in(x, a.val) \\to in(x, M.dom)) {
  any L: Lang, M: Structure(L), a: Assignment(L, M), x {
    assume in(x, a.val) {
      assert M.interp_ok
      construct w: Wrapper(L) with M, a {
        substitute in(x, a.val) for a.val: w.asgn.val
        split 2 w.asgn.val_ok
        apply invoke subset(w.asgn.val, w.st.dom) for x
        substitute in(x, w.st.dom) for w.st.dom: M.dom
      }
    }
  }
}
"""
    analyzer, path, uri, diags = _analyze_source(tmp_path, "construct_ok.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags

    # Verify HTML & PROOF STATUS rendering for Construct
    units = analyzer.old_workspace.file_units[path]
    thm_unit = next(u for u in units if isinstance(u.elaborated_unit.ast, Theorem) and u.elaborated_unit.ast.name == "use_construct_zero_and_one_param")
    thm_ast = thm_unit.elaborated_unit.ast
    assert isinstance(thm_ast, Theorem)
    renderer = Renderer(thm_unit.decl, thm_unit.checked_unit.proofs)
    html = renderer.render_node(thm_ast)
    assert "construct" in html
    assert "with" in html

    # Find Construct node and check PROOF STATUS panel
    construct_tok = next(
        tok for tok in thm_unit.lexed_unit.tokens if tok.type == "CONSTRUCT"
    )
    info = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=construct_tok.line - 1, character=construct_tok.column - 1)))
    assert "construct" in info
    assert "Lang" in info

    # Completion at statement position inside construct block includes `construct`
    comp_line = construct_tok.line  # line right inside construct block
    items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=comp_line, character=8),
        ),
        source,
    )
    labels = {item.label for item in items}
    assert "construct" in labels

    # Completion on `L.` inside construct block includes Lang fields and conditions
    lines = source.splitlines()
    dot_line = comp_line + 1  # `substitute subset(C, D) for C: L.const`
    dot_col = lines[dot_line].index("L.") + 2
    member_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=dot_line, character=dot_col),
        ),
        source,
    )
    member_labels = {item.label for item in member_items}
    assert "const" in member_labels
    assert "var" in member_labels
    assert "c_var" in member_labels


def test_construct_without_equality(tmp_path):
    source = """primitive predicate P arity 1

struct HasP {
  field {
    x
  }
  condition {
    px: P(x)
  }
}

theorem test_no_eq \\forall a (P(a) \\to P(a)) {
  any a {
    assume P(a) {
      construct h: HasP with a {
        assert P(a)
      }
    }
  }
}
"""
    _, _, _, diags = _analyze_source(tmp_path, "construct_no_eq.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags


def test_construct_soundness_errors(tmp_path):
    # 1. Missing condition
    s1 = PRELUDE + """
theorem bad_missing_cond \\forall L: Lang \\forall D \\forall I (subset(D, D)) {
  any L: Lang, D, I {
    apply subset_refl for D
    construct M: Structure(L) with D, I {
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad1.proof", s1)
    assert any("interp_ok" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 2. Wrong field arity
    s2 = PRELUDE + """
theorem bad_field_arity \\forall L: Lang \\forall D (subset(D, D)) {
  any L: Lang, D {
    apply subset_refl for D
    construct M: Structure(L) with D {
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad2.proof", s2)
    assert any("expects 2 field argument(s)" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 3. Scope leakage directly via M.dom
    s3 = PRELUDE + """
theorem bad_leak_direct \\forall L: Lang \\forall D \\forall I (subset(L.const, D) \\to subset(D, D)) {
  any L: Lang, D, I {
    assume subset(L.const, D) {
      apply subset_refl for D
      construct M: Structure(L) with D, I {
        assert M.dom_ok
      }
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad3.proof", s3)
    assert any("Conclusion depends on local variable M" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 4. Scope leakage via another bound struct's type_args
    s4 = PRELUDE + """
theorem bad_leak_type_args \\forall L: Lang \\forall D \\forall I (subset(L.const, D) \\to subset(D, D)) {
  any L: Lang, D, I {
    assume subset(L.const, D) {
      apply subset_refl for D
      construct M: Structure(L) with D, I {
        any a: Assignment(L, M) {
          assert subset(D, D)
        }
      }
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad4.proof", s4)
    assert any("Conclusion depends on local variable M" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 5. Passing struct where non-struct field is expected
    s5 = PRELUDE + """
theorem bad_kind_struct_for_var \\forall L: Lang \\forall D (subset(D, D)) {
  any L: Lang, D {
    construct M: Structure(L) with L, D {
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad5.proof", s5)
    assert any("Non-struct term is expected" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 6. Dependent struct field type_args mismatch
    s6 = PRELUDE + """
struct Wrapper(L: Lang) {
  field {
    st: Structure(L),
    asgn: Assignment(L, st)
  }
  condition {
    ok: subset(L.const, st.dom)
  }
}

theorem bad_dep_field_mismatch \\forall L: Lang \\forall M1: Structure(L) \\forall M2: Structure(L) \\forall a: Assignment(L, M2) (subset(M1.dom, M1.dom)) {
  any L: Lang, M1: Structure(L), M2: Structure(L), a: Assignment(L, M2) {
    assert M1.interp_ok
    construct w: Wrapper(L) with M1, a {
      assert M1.dom_ok
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad6.proof", s6)
    assert any("Struct type argument mismatch for field asgn" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 7. Empty construct body rejected
    s7 = PRELUDE + """
theorem bad_empty_body \\forall L: Lang \\forall D \\forall I (subset(L.const, D) \\to subset(D, D)) {
  any L: Lang, D, I {
    assume subset(L.const, D) {
      apply subset_refl for D
      construct M: Structure(L) with D, I {}
      assert subset(D, D)
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad7.proof", s7)
    assert any("Local context must extend the parent context" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 8. Name already used in outer scope
    s8 = PRELUDE + """
theorem bad_dup_name \\forall L: Lang \\forall M \\forall I (subset(L.const, M) \\to subset(M, M)) {
  any L: Lang, M, I {
    assume subset(L.const, M) {
      apply subset_refl for M
      construct M: Structure(L) with M, I {
        assert subset(M, M)
      }
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad8.proof", s8)
    assert any("M is already used" in d.message for d in diags[uri]), [d.message for d in diags[uri]]
