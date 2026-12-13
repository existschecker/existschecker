from types import SimpleNamespace
from immutables import Map
from ast_types import (
    DeclarationContext,
    DeclarationContextNameSpace,
    RefPrimPred,
    RefStruct,
    RefStructCondition,
    RefStructField,
    RefStructMemberCondition,
    Struct,
    StructVar,
    StructMemberField,
    Var,
    AtomicFormula,
)
from decl_logic import collect_struct_conditions, make_formula_from_fact

def make_decl_with_structs(*structs: Struct) -> DeclarationContextNameSpace:
    decls = {
        s.name: SimpleNamespace(elaborated_unit=SimpleNamespace(ast=s))
        for s in structs
    }
    return DeclarationContextNameSpace({"test.proof": DeclarationContext(decls)})  # type: ignore[arg-type]

def test_collect_struct_conditions_nested():
    subset_ref = RefStruct("Subset")
    pair_ref = RefStruct("SubsetPair")
    rel_cond = RefStructCondition("relation")
    pair_cond = RefStructCondition("same")

    # struct Subset { field { X, Y } condition { relation: sub(X, Y) } }
    subset = Struct(
        name="Subset",
        ref=subset_ref,
        fields=(Var("X"), Var("Y")),
        conditions=Map({
            rel_cond: AtomicFormula(RefPrimPred("sub"), (Var("X"), Var("Y"))),
        }),
    )

    # struct SubsetPair { field { u: Subset } condition { same: eq(u.X, u.Y) } }
    u_var = StructVar("u", subset_ref)
    pair = Struct(
        name="SubsetPair",
        ref=pair_ref,
        fields=(u_var,),
        conditions=Map({
            pair_cond: AtomicFormula(
                RefPrimPred("eq"),
                (
                    StructMemberField(u_var, RefStructField("X"), None),
                    StructMemberField(u_var, RefStructField("Y"), None),
                ),
            ),
        }),
    )

    decl = make_decl_with_structs(subset, pair)
    q = StructVar("q", pair_ref)
    q_u = StructMemberField(q, RefStructField("u"), subset_ref)
    q_u_x = StructMemberField(q_u, RefStructField("X"), None)
    q_u_y = StructMemberField(q_u, RefStructField("Y"), None)

    conditions = collect_struct_conditions(q, decl)

    assert conditions[(q_u, rel_cond)] == AtomicFormula(RefPrimPred("sub"), (q_u_x, q_u_y))
    assert conditions[(q, pair_cond)] == AtomicFormula(RefPrimPred("eq"), (q_u_x, q_u_y))

    fact = RefStructMemberCondition("q.u.relation", q_u, rel_cond)
    assert make_formula_from_fact(fact, decl) == AtomicFormula(RefPrimPred("sub"), (q_u_x, q_u_y))
