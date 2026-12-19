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
    Equality,
    ExistsUniq,
    Forall,
    Implies,
    RefEquality,
    RefStructCon,
    RefStructMemberConExist,
    RefStructMemberConUniq,
    RefTheorem,
    StructCon,
    StructMemberCon,
    Theorem,
)
from decl_logic import collect_struct_conditions, make_formula_from_fact

def make_decl_with_structs(*structs: Struct) -> DeclarationContextNameSpace:
    decls = {
        s.name: SimpleNamespace(
            elaborated_unit=SimpleNamespace(ast=s),
            resolved_unit=SimpleNamespace(resolved_ast=None),
        )
        for s in structs
    }
    return DeclarationContextNameSpace.from_namespace({"test.proof": DeclarationContext(Map(decls))})  # type: ignore[arg-type]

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

def test_struct_member_con_existence_and_uniqueness():
    eq_ref = RefEquality("equal")
    eq_decl = Equality(name="equal", ref=eq_ref, tex=("", "=", ""))
    subset_ref = RefStruct("Subset")
    pair_ref = RefStruct("SubsetPair")

    subset = Struct(
        name="Subset",
        ref=subset_ref,
        fields=(Var("X"), Var("Y")),
        conditions=Map({}),
    )
    u_var = StructVar("u", subset_ref)
    pair = Struct(
        name="SubsetPair",
        ref=pair_ref,
        fields=(u_var,),
        conditions=Map({}),
    )

    p_var = StructVar("p", subset_ref)
    x_var = Var("x")
    thm_ref = RefTheorem("first_thm")
    thm = Theorem(
        name="first_thm",
        ref=thm_ref,
        conclusion=Forall(
            p_var,
            ExistsUniq(
                x_var,
                AtomicFormula(eq_ref, (x_var, StructMemberField(p_var, RefStructField("X"), None))),
            ),
        ),
        proof=(),
    )
    con_ref = RefStructCon("first")
    struct_con = StructCon(name="Subset.first", ref_struct=subset_ref, ref=con_ref, ref_theorem=thm_ref)

    decls = {
        d.name: SimpleNamespace(
            elaborated_unit=SimpleNamespace(ast=d),
            resolved_unit=SimpleNamespace(resolved_ast=None),
        )
        for d in (eq_decl, subset, pair, thm, struct_con)
    }
    decl = DeclarationContextNameSpace.from_namespace({"test.proof": DeclarationContext(Map(decls))})  # type: ignore[arg-type]

    # ネストした構造体フィールド q.u.first の existence / uniqueness
    q = StructVar("q", pair_ref)
    q_u = StructMemberField(q, RefStructField("u"), subset_ref)
    q_u_x = StructMemberField(q_u, RefStructField("X"), None)
    q_u_first = StructMemberCon(q_u, con_ref)

    exist_formula = make_formula_from_fact(RefStructMemberConExist("q.u.first.existence", q_u_first), decl)
    assert exist_formula == AtomicFormula(eq_ref, (q_u_first, q_u_x))

    uniq_formula = make_formula_from_fact(RefStructMemberConUniq("q.u.first.uniqueness", q_u_first), decl)
    assert isinstance(uniq_formula, Forall)
    assert isinstance(uniq_formula.var, Var)
    assert uniq_formula.body == Implies(
        AtomicFormula(eq_ref, (uniq_formula.var, q_u_x)),
        AtomicFormula(eq_ref, (uniq_formula.var, q_u_first)),
    )

    # 変数衝突ケース: StructVar 名が定理の \exists! 束縛変数 "x" と同名
    x_struct = StructVar("x", subset_ref)
    x_first = StructMemberCon(x_struct, con_ref)
    exist_collision = make_formula_from_fact(RefStructMemberConExist("x.first.existence", x_first), decl)
    assert exist_collision == AtomicFormula(eq_ref, (x_first, StructMemberField(x_struct, RefStructField("X"), None)))
