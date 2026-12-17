import os
from lsprotocol import types as lsp
from pygls import uris

from analyzer import Analyzer, CursorState
from to_html import Renderer


def test_struct_proof_status_rendering():
    raw_path = os.path.abspath(os.path.join("test-files", "test", "test_struct.proof"))
    uri = uris.from_fs_path(raw_path)
    assert uri is not None
    path = uris.to_fs_path(uri)
    assert path is not None

    analyzer = Analyzer()
    diagnostics = analyzer.analyze(path)
    assert all(len(diags) == 0 for diags in diagnostics.values())

    # Struct declaration: struct Subset (line 7, 0-based line 6)
    html_struct = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=6, character=0)))
    assert "[Struct]" not in html_struct
    assert "✅Passed" in html_struct
    assert "<span class='syntax-declarations'>struct</span>" in html_struct
    assert "<span class='semantic-struct'>Subset</span>" in html_struct
    assert "<td>field</td>" in html_struct
    assert r"\(X\), \(Y\)" in html_struct
    assert "<span class='semantic-function'>relation</span>" in html_struct
    assert r"\(\mathrm{subset}( X , Y )\)" in html_struct

    # Nested Struct declaration: struct SubsetPair (line 46, 0-based line 45)
    html_nested = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=45, character=0)))
    assert "<span class='semantic-struct'>SubsetPair</span>" in html_nested
    assert r"\(u\): <span class='semantic-struct'>Subset</span>" in html_nested
    assert r"\(v\): <span class='semantic-struct'>Subset</span>" in html_nested

    # StructPred declaration: struct Subset predicate inX(a) as in(a, X) (line 96, 0-based line 95)
    html_pred = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=95, character=0)))
    assert "[StructPred]" not in html_pred
    assert "✅Passed" in html_pred
    assert "<span class='syntax-declarations'>struct</span>" in html_pred
    assert "<span class='semantic-struct'>Subset</span>" in html_pred
    assert "<span class='syntax-controls'>predicate</span>" in html_pred
    assert "<span class='semantic-variable'>inX</span>" in html_pred
    assert r"\(inX(a)\)" in html_pred
    assert r"\( a \in X \)" in html_pred

    # StructPred referencing another StructPred and StructCon via StructSelf (line 413, 0-based line 412)
    html_pred_self = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=412, character=0)))
    assert "[StructPred]" not in html_pred_self
    assert "FormatError" not in html_pred_self
    assert "<span class='semantic-variable'>firstSubY</span>" in html_pred_self
    assert r"inFirst" in html_pred_self
    assert r"inY" in html_pred_self
    assert r"first" in html_pred_self

    # StructCon declaration: struct Subset constant first by test24 (line 315, 0-based line 314)
    html_con = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=314, character=0)))
    assert "[StructCon]" not in html_con
    assert "✅Passed" in html_con
    assert "<span class='syntax-declarations'>struct</span>" in html_con
    assert "<span class='semantic-struct'>Subset</span>" in html_con
    assert "<span class='syntax-controls'>constant</span>" in html_con
    assert "<span class='semantic-variable'>first</span>" in html_con
    assert "<span class='syntax-controls'>by</span>" in html_con
    assert "<span class='semantic-function'>test24</span>" in html_con


def test_struct_to_html_render_node():
    path = os.path.abspath(os.path.join("test-files", "test", "test_struct.proof"))
    analyzer = Analyzer()
    analyzer.analyze(path)
    units = analyzer.old_workspace.file_units[path]

    for unit in units:
        html = Renderer(unit.decl, unit.checked_unit.proofs).render_node(unit.elaborated_unit.ast)
        assert "block-header" in html


def test_struct_condition_natural_sort_order():
    keys = ["condition10", "condition2", "condition1", "condition11"]
    assert sorted(keys, key=Renderer.natural_sort_key) == [
        "condition1",
        "condition2",
        "condition10",
        "condition11",
    ]


def test_any_multi_var_proof_status(tmp_path):
    source = """primitive predicate in arity 2 tex infix "\\in"
definition predicate subset(x, y) as \\forall z (in(z, x) \\to in(z, y))
struct Subset {
  field { X, Y }
  condition { relation: subset(X, Y) }
}
theorem t \\forall p: Subset \\forall z (in(z, p.X) \\to in(z, p.Y)) {
  any p: Subset, z {
    assume in(z, p.X) {
      apply invoke p.relation for z
    }
  }
}
"""
    file_path = tmp_path / "any_multi.proof"
    file_path.write_text(source, encoding="utf-8")
    uri = uris.from_fs_path(str(file_path))
    assert uri is not None
    path = uris.to_fs_path(uri)
    assert path is not None

    analyzer = Analyzer()
    diagnostics = analyzer.analyze(path)
    assert all(len(diags) == 0 for diags in diagnostics.values())

    # `  any p: Subset, z {` (line 8, 0-based line 7)
    html_any = analyzer.get_proofinfo(CursorState(uri=uri, position=lsp.Position(line=7, character=2)))
    assert r"<td>Conclusions of this statement</td><td>\(\forall p: Subset\forall z" in html_any
    assert r"<td>New symbols in this block</td><td>\(p\), \(z\)</td>" in html_any
