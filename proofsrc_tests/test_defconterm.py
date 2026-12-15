import os
from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState, TokenType
from ast_types import DefConTerm, RefDefConTerm
from formatter import ExprFormatter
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


def test_defconterm_expand_fold_substitute_and_struct(tmp_path):
    source = """equality equal tex infix "="

axiom base_axiom \\exists! x (equal(x, x))
theorem base_exists \\exists! x (equal(x, x)) {
  assert base_axiom
}
definition constant zero_base by base_exists tex "0_b"

axiom step_axiom \\forall x \\exists! y (equal(y, x))
theorem step_exists \\forall x \\exists! y (equal(y, x)) {
  assert step_axiom
}
definition function step by step_exists

definition constant zero as zero_base tex "0"
definition constant one as step(zero) tex "1"
definition constant two as step(one)

theorem test_expand_fold equal(one, step(zero)) {
  assert equal(step(zero), step(zero))
  fold for one[1] conclude equal(one, step(zero))
}

theorem test_chained_expand equal(two, step(step(zero_base))) {
  assert equal(two, two)
  expand equal(two, two) for two[2]
  expand equal(two, step(one)) for one
  expand equal(two, step(step(zero))) for zero
}

theorem test_multi_ref_expand equal(one, step(zero_base)) {
  assert equal(one, one)
  expand equal(one, one) for one[2], zero
}

theorem test_apply_lift_substitute \\forall x (equal(x, x)) {
  any x {
    assert equal(x, x)
  }
}

theorem test_use_in_apply_lift \\exists x (equal(x, one)) {
  apply test_apply_lift_substitute for one
  lift for one conclude \\exists x (equal(x, one))
}

theorem test_substitute \\forall x (equal(one, x) \\to equal(x, one)) {
  any x {
    assume equal(one, x) {
      substitute equal(one, one) for one[1]: x
    }
  }
}

struct WithOne {
  field {
    a
  }
  condition {
    c1: equal(a, one)
  }
}

theorem test_struct_with_defconterm \\forall w: WithOne (equal(w.a, step(zero))) {
  any w: WithOne {
    assert w.c1
    expand equal(w.a, one) for one
  }
}
"""
    analyzer, path, uri, diags = _analyze_source(tmp_path, "defconterm_ok.proof", source)
    assert all(len(d) == 0 for d in diags.values()), diags

    units = analyzer.old_workspace.file_units[path]
    one_unit = next(u for u in units if isinstance(u.elaborated_unit.ast, DefConTerm) and u.elaborated_unit.ast.name == "one")
    two_unit = next(u for u in units if isinstance(u.elaborated_unit.ast, DefConTerm) and u.elaborated_unit.ast.name == "two")

    # Formatter checks (source mode vs tex mode)
    assert ExprFormatter(one_unit.decl, "source").pretty_term(RefDefConTerm("one")) == "one"
    assert ExprFormatter(one_unit.decl, "tex").pretty_term(RefDefConTerm("one")) == "1"
    assert ExprFormatter(two_unit.decl, "tex").pretty_term(RefDefConTerm("two")) == "\\mathrm{two}"

    # PROOF STATUS rendering (line 16, 0-based line 15: definition constant one as step(zero) tex "1")
    html = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=15, character=0)))
    assert "[DefConTerm]" not in html
    assert "✅Passed" in html
    assert "<span class='syntax-declarations'>definition</span>" in html
    assert "<span class='syntax-controls'>constant</span>" in html
    assert "<span class='semantic-constant'>one</span>" in html
    assert r"\(1\)" in html
    assert "<span class='syntax-controls'>as</span>" in html
    assert r"\(\mathrm{step}( 0 )\)" in html

    # Standalone HTML rendering
    rendered_node = Renderer(one_unit.decl, one_unit.checked_unit.proofs).render_node(one_unit.elaborated_unit.ast)
    assert "block-header" in rendered_node
    assert "定数記号定義" in rendered_node

    # Go to definition from usage of `one` in `definition constant two as step(one)` (line 17, 0-based line 16)
    def_loc = analyzer.get_definition(
        lsp.DefinitionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=16, character=33),
        )
    )
    assert def_loc is not None
    assert def_loc.range.start.line == 15

    # References to `one`
    refs = analyzer.get_references(
        lsp.ReferenceParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=15, character=20),
            context=lsp.ReferenceContext(include_declaration=True),
        )
    )
    assert len(refs) >= 5

    # Semantic tokens include CONSTANT for `one`
    tokens = analyzer.semantic_tokens_full(
        lsp.SemanticTokensParams(text_document=lsp.TextDocumentIdentifier(uri=uri))
    )
    assert len(tokens.data) > 0
    # Verify line 15 contains a TokenType.CONSTANT token for `one`
    line = 0
    col = 0
    found_one_token = False
    for i in range(0, len(tokens.data), 5):
        dline, dcol, length, ttype, _ = tokens.data[i:i + 5]
        line += dline
        col = dcol if dline > 0 else col + dcol
        if line == 15 and col == 20 and length == 3 and ttype == TokenType.CONSTANT:
            found_one_token = True
            break
    assert found_one_token


def test_defconterm_completion(tmp_path):
    source = """equality equal tex infix "="

axiom base_axiom \\exists! x (equal(x, x))
theorem base_exists \\exists! x (equal(x, x)) {
  assert base_axiom
}
definition constant zero_base by base_exists

definition constant one as zero_base tex "1"

theorem t equal(one, one) {
  assert equal(one, one)
  expand equal(one, one) for 
}
"""
    analyzer, _, uri, _ = _analyze_source(tmp_path, "defconterm_comp.proof", source)

    # Completion after `expand ... for ` includes DefConTerm `one`
    expand_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=12, character=29),
        ),
        source,
    )
    expand_labels = {item.label for item in expand_items}
    assert "one" in expand_labels

    # Completion after `definition constant foo ` (typing `a`) suggests `by` and `as`
    snippet = source + "\ndefinition constant foo a\n"
    kw_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=15, character=25),
        ),
        snippet,
    )
    kw_labels = {item.label for item in kw_items}
    assert "by" in kw_labels
    assert "as" in kw_labels

    # Completion after `definition constant foo as ` (typing `o`) includes DefConTerm `one`
    snippet_as = source + "\ndefinition constant foo as o\n"
    as_items = analyzer.get_completion(
        lsp.CompletionParams(
            text_document=lsp.TextDocumentIdentifier(uri=uri),
            position=lsp.Position(line=15, character=28),
        ),
        snippet_as,
    )
    as_labels = {item.label for item in as_items}
    assert "one" in as_labels
    assert "zero_base" in as_labels


def test_defconterm_errors(tmp_path):
    # Unknown free variable in constant term
    source_free = """equality equal tex infix "="
definition constant bad as x
"""
    _, _, uri, diags = _analyze_source(tmp_path, "defconterm_free.proof", source_free)
    assert len(diags[uri]) > 0

    # Duplicate name
    source_dup = """equality equal tex infix "="
axiom base_axiom \\exists! x (equal(x, x))
theorem base_exists \\exists! x (equal(x, x)) {
  assert base_axiom
}
definition constant zero by base_exists
definition constant zero as zero
"""
    _, _, uri, diags = _analyze_source(tmp_path, "defconterm_dup.proof", source_dup)
    assert len(diags[uri]) > 0

    # Wrong tex arity
    source_tex = """equality equal tex infix "="
axiom base_axiom \\exists! x (equal(x, x))
theorem base_exists \\exists! x (equal(x, x)) {
  assert base_axiom
}
definition constant zero by base_exists
definition constant one as zero tex "a", "b"
"""
    _, _, uri, diags = _analyze_source(tmp_path, "defconterm_tex.proof", source_tex)
    assert len(diags[uri]) > 0

    # Missing by/as after constant name
    source_syntax = """equality equal tex infix "="
definition constant bad zero
"""
    _, _, uri, diags = _analyze_source(tmp_path, "defconterm_syntax.proof", source_syntax)
    assert len(diags[uri]) > 0
