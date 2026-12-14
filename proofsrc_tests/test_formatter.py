from ast_types import (
    DeclarationContextNameSpace,
    RefStruct,
    StructVar,
    RefStructField,
    StructMemberField,
    Forall,
    AtomicFormula,
    RefPrimPred,
    Var,
    RefStructCon,
    StructMemberCon
)
from formatter import ExprFormatter

def test_format_struct_member_field():
    formatter = ExprFormatter(DeclarationContextNameSpace.init())
    s = RefStruct("Subset")
    sp = RefStruct("SubsetPair")
    p = StructVar("p", sp)
    p_u = StructMemberField(p, RefStructField("u"), s)
    p_u_x = StructMemberField(p_u, RefStructField("X"), None)

    assert formatter.pretty_term(p) == "p"
    assert formatter.pretty_term(p_u) == "p.u"
    assert formatter.pretty_term(p_u_x) == "p.u.X"

def test_format_forall_struct_var():
    formatter = ExprFormatter(DeclarationContextNameSpace.init())
    s = RefStruct("Subset")
    p = StructVar("p", s)
    p_x = StructMemberField(p, RefStructField("X"), None)
    formula = Forall(p, AtomicFormula(RefPrimPred("in"), (Var("z"), p_x)))

    assert formatter.pretty_formula(formula) == "\\forall p: Subset (in( z , p.X ))"

def test_format_struct_member_con():
    formatter = ExprFormatter(DeclarationContextNameSpace.init())
    s = RefStruct("Subset")
    sp = RefStruct("SubsetPair")
    p = StructVar("p", sp)
    p_u = StructMemberField(p, RefStructField("u"), s)
    p_u_first = StructMemberCon(p_u, RefStructCon("first"))

    assert formatter.pretty_term(p_u_first) == "p.u.first"
