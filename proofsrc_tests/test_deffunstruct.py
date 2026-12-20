from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState
from ast_types import DefFunStruct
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

struct Subset {
  field {
    X,
    Y
  }
  condition {
    relation: subset(X, Y)
  }
}

struct Refines(p: Subset) {
  field {
    Z
  }
  condition {
    subX: subset(Z, p.X)
  }
}

struct Refines predicate inZandY(a) as in(a, Z) \\wedge in(a, p.Y)

theorem refines_in_Y \\forall p: Subset \\forall r: Refines(p) \\forall a (in(a, r.Z) \\to r.inZandY(a)) {
  any p: Subset, r: Refines(p), a {
    assume in(a, r.Z) {
      apply invoke r.subX for a
      apply invoke p.relation for a
      connect in(a, r.Z) \\wedge in(a, p.Y)
      assert r.inZandY(a)
    }
  }
}

theorem refines_base_ex \\forall p: Subset \\forall r: Refines(p) \\exists! x (equal(x, r.Z)) {
  any p: Subset, r: Refines(p) {
    any x' {
      assume equal(x', r.Z) {}
    }
    connect equal(r.Z, r.Z) \\wedge \\forall x' (equal(x', r.Z) \\to equal(x', r.Z))
    characterize for r.Z conclude \\exists! x (equal(x, r.Z))
  }
}

struct Refines constant base by refines_base_ex

struct Chain(p: Subset, r: Refines(p)) {
  field {
    W
  }
  condition {
    subZ: subset(W, r.Z)
  }
}

theorem chain_in_Y \\forall p: Subset \\forall r: Refines(p) \\forall c: Chain(p, r) \\forall a (in(a, c.W) \\to in(a, p.Y)) {
  any p: Subset, r: Refines(p), c: Chain(p, r), a {
    assume in(a, c.W) {
      apply invoke c.subZ for a
      apply invoke r.subX for a
      apply invoke p.relation for a
    }
  }
}

struct ChainPair(p: Subset) {
  field {
    r: Refines(p),
    c: Chain(p, r)
  }
  condition {
    ok: subset(c.W, p.Y)
  }
}
"""


def test_deffunstruct_end_to_end(tmp_path):
    source = PRELUDE + """
definition function mk_subset(A): Subset with A, A {
  apply subset_refl for A
}

definition function mk_refines(p: Subset): Refines(p) with p.X {
  apply subset_refl for p.X
}

definition function mk_chain(p: Subset, r: Refines(p)): Chain(p, r) with r.Z {
  apply subset_refl for r.Z
}

definition function mk_pair(p: Subset): ChainPair(p) with mk_refines(p), mk_chain(p, mk_refines(p)) {
  assert p.relation
}

theorem use_deffunstruct_basic \\forall A \\forall a (in(a, A) \\to mk_refines(mk_subset(A)).inZandY(a)) {
  any A, a {
    assume in(a, A) {
      apply invoke refines_in_Y for mk_subset(A), mk_refines(mk_subset(A)), a
    }
  }
}

theorem use_deffunstruct_members_and_autoexpand \\forall p: Subset (equal(mk_pair(p).c.W, p.X) \\wedge equal(mk_refines(p).base, p.X)) {
  any p: Subset {
    assert mk_refines(p).base.existence
    assert mk_pair(p).c.subZ
    connect equal(mk_pair(p).c.W, p.X) \\wedge equal(mk_refines(p).base, p.X)
  }
}

theorem use_deffunstruct_expand_fold_substitute \\forall A \\forall B \\forall a (equal(A, B) \\wedge in(a, mk_subset(A).X) \\to in(a, mk_subset(B).Y)) {
  any A, B, a {
    assume equal(A, B) \\wedge in(a, mk_subset(A).X) {
      split equal(A, B) \\wedge in(a, mk_subset(A).X)
      expand in(a, mk_subset(A).X) for mk_subset
      substitute in(a, A) for A: B
      fold for mk_subset conclude in(a, mk_subset(B).Y)
    }
  }
}

theorem use_deffunstruct_in_quantifier_and_construct \\forall A \\forall r: Refines(mk_subset(A)) \\forall a (in(a, r.Z) \\to in(a, A)) {
  any A, r: Refines(mk_subset(A)), a {
    assume in(a, r.Z) {
      apply invoke refines_in_Y for mk_subset(A), r, a
      split 2 r.inZandY(a)
      construct cp: ChainPair(mk_subset(A)) with r, mk_chain(mk_subset(A), r) {
        assert in(a, A)
      }
    }
  }
}

theorem use_deffunstruct_with_nested_chain \\forall p: Subset \\forall a (in(a, p.X) \\to in(a, p.Y)) {
  any p: Subset, a {
    assume in(a, p.X) {
      apply invoke chain_in_Y for p, mk_refines(p), mk_chain(p, mk_refines(p)), a
    }
  }
}
"""
    analyzer, path, uri, diags = _analyze_source(tmp_path, "deffunstruct_ok.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags

    units = analyzer.old_workspace.file_units[path]
    dfs_unit = next(
        u for u in units
        if isinstance(u.elaborated_unit.ast, DefFunStruct) and u.elaborated_unit.ast.name == "mk_refines"
    )
    dfs_ast = dfs_unit.elaborated_unit.ast
    assert isinstance(dfs_ast, DefFunStruct)

    # HTML rendering
    renderer = Renderer(dfs_unit.decl, dfs_unit.checked_unit.proofs)
    html = renderer.render_node(dfs_ast)
    assert "mk_refines" in html
    assert "Refines" in html
    assert "with" in html

    # PROOF STATUS panel
    start_tok = dfs_unit.lexed_unit.tokens[0]
    info = analyzer.get_proofinfo(
        CursorState(uri=uri, position=lsp.Position(line=start_tok.line - 1, character=start_tok.column - 1))
    )
    assert "mk_refines" in info
    assert "Passed" in info

    # Go-to-definition & references on mk_refines usage
    lines = source.splitlines()
    usage_line = next(i for i, l in enumerate(lines) if "assert mk_refines(p).base.existence" in l)
    usage_col = lines[usage_line].index("mk_refines")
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

    # Completion on `mk_refines(p).`
    dot_col = lines[usage_line].index("mk_refines(p).") + len("mk_refines(p).")
    member_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=usage_line, character=dot_col),
        ),
        source,
    )
    member_labels = {item.label for item in member_items}
    assert {"Z", "subX", "inZandY", "base"} <= member_labels

    # Completion on nested `mk_pair(p).c.`
    nested_line = next(i for i, l in enumerate(lines) if "assert mk_pair(p).c.subZ" in l)
    nested_col = lines[nested_line].index("mk_pair(p).c.") + len("mk_pair(p).c.")
    nested_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=nested_line, character=nested_col),
        ),
        source,
    )
    nested_labels = {item.label for item in nested_items}
    assert {"W", "subZ"} <= nested_labels

    # Signature help on `mk_refines(`
    fn_col = lines[usage_line].index("mk_refines(") + len("mk_refines(")
    fn_sig = analyzer.get_signature_help(
        lsp.SignatureHelpParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=usage_line, character=fn_col),
        ),
        source,
    )
    assert fn_sig is not None
    assert len(fn_sig.signatures) == 1
    assert "mk_refines(p)" in fn_sig.signatures[0].label

    # Signature help on `mk_refines(mk_subset(A)).inZandY(`
    pred_line = next(i for i, l in enumerate(lines) if "mk_refines(mk_subset(A)).inZandY(a)" in l)
    pred_col = lines[pred_line].index("inZandY(") + len("inZandY(")
    pred_sig = analyzer.get_signature_help(
        lsp.SignatureHelpParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=pred_line, character=pred_col),
        ),
        source,
    )
    assert pred_sig is not None
    assert len(pred_sig.signatures) == 1
    assert "mk_refines.inZandY(a)" in pred_sig.signatures[0].label

    # Semantic tokens succeed
    sem = analyzer.semantic_tokens_full(
        lsp.SemanticTokensParams(text_document=lsp.TextDocumentIdentifier(uri=uri))
    )
    assert len(sem.data) > 0


def test_deffunstruct_without_equality(tmp_path):
    source = """primitive predicate P arity 1

axiom ax_all \\forall x (P(x))

struct HasP {
  field {
    x
  }
  condition {
    px: P(x)
  }
}

definition function mk_hp(a): HasP with a {
  apply ax_all for a
}

theorem use_mk_hp \\forall a (P(mk_hp(a).x) \\wedge P(a)) {
  any a {
    assert mk_hp(a).px
    connect P(mk_hp(a).x) \\wedge P(a)
  }
}
"""
    _, _, _, diags = _analyze_source(tmp_path, "deffunstruct_no_eq.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags


def test_deffunstruct_errors(tmp_path):
    # 1. Condition not proved
    s1 = PRELUDE + """
definition function bad_subset(A, B): Subset with A, B {
}

theorem cannot_use_bad \\forall A \\forall B (subset(bad_subset(A, B).X, B)) {
  any A, B {
    assert bad_subset(A, B).relation
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad1.proof", s1)
    msgs = [d.message for d in diags[uri]]
    assert any("Condition relation is not proved" in m for m in msgs), msgs
    assert any("bad_subset is unknown" in m for m in msgs), msgs

    # 2. Wrong argument count at call site
    s2 = PRELUDE + """
definition function mk_subset(A): Subset with A, A {
  apply subset_refl for A
}

theorem bad_arity \\forall A \\forall B (subset(mk_subset(A, B).X, A)) {
  any A, B {
    assert mk_subset(A, B).relation
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad2.proof", s2)
    assert any("expects 1 argument(s)" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 3. Struct passed where non-struct param expected
    s3 = PRELUDE + """
definition function mk_subset(A): Subset with A, A {
  apply subset_refl for A
}

theorem bad_kind \\forall p: Subset (subset(mk_subset(p).X, p.X)) {
  any p: Subset {
    assert mk_subset(p).relation
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad3.proof", s3)
    assert any("Non-struct term is expected for parameter A" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 4. Non-struct passed where struct param expected
    s4 = PRELUDE + """
definition function mk_refines(p: Subset): Refines(p) with p.X {
  apply subset_refl for p.X
}

theorem bad_kind2 \\forall A (subset(mk_refines(A).Z, A)) {
  any A {
    assert mk_refines(A).subX
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad4.proof", s4)
    assert any("Struct Subset is expected for parameter p" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 5. Dependent struct parameter type_args mismatch at call site (in theorem formula & assert)
    s5 = PRELUDE + """
definition function mk_chain(p: Subset, r: Refines(p)): Chain(p, r) with r.Z {
  apply subset_refl for r.Z
}

theorem bad_dep_arg \\forall p1: Subset \\forall p2: Subset \\forall r2: Refines(p2) (subset(r2.Z, r2.Z)) {
  any p1: Subset, p2: Subset, r2: Refines(p2) {
    assert mk_chain(p1, r2).subZ
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad5.proof", s5)
    assert any("Struct type argument mismatch for parameter r" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 6. Dependent struct field mismatch in definition function body
    s6 = PRELUDE + """
definition function bad_pair(p1: Subset, p2: Subset, r1: Refines(p1), c2: Chain(p2, r2)): ChainPair(p1) with r1, c2 {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad6.proof", s6)
    assert len(diags[uri]) > 0

    s6b = PRELUDE + """
definition function bad_pair(p1: Subset, p2: Subset, r1: Refines(p1), r2: Refines(p2), c2: Chain(p2, r2)): ChainPair(p1) with r1, c2 {
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad6b.proof", s6b)
    assert any("Struct type argument mismatch for field c" in d.message for d in diags[uri]), [d.message for d in diags[uri]]

    # 7. Scope leakage via StructFunApp inside some block
    s7 = PRELUDE + """
definition function mk_subset(A): Subset with A, A {
  apply subset_refl for A
}

theorem bad_leak \\forall y (\\exists x (equal(x, y)) \\to subset(y, y)) {
  any y {
    assume \\exists x (equal(x, y)) {
      some x such \\exists x (equal(x, y)) {
        assert mk_subset(x).relation
      }
      apply subset_refl for y
    }
  }
}
"""
    _, _, uri, diags = _analyze_source(tmp_path, "bad7.proof", s7)
    assert any("Conclusion depends on local variable" in d.message for d in diags[uri]), [d.message for d in diags[uri]]
