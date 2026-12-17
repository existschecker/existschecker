from logic_utils import AlphaEquiv, alpha_safe_formula, Substitutor, beta_reduction_formula, mapping_adapter
from ast_types import Term, Var, PredTemplate, PredLambda, AtomicFormula, Not, Forall, Exists, RefStruct, StructVar, RefStructField, StructMemberField, RefPrimPred, RefStructCon, StructMemberCon

def test_predicate_lambda_substitution():
    x = Var("x")
    p = PredTemplate("p", 1)
    formula = AtomicFormula(p, (x,))
    mapping: dict[Term, Term] = {p: PredLambda((x,), Not(AtomicFormula(p, (x,))))}

    renamed_formula = alpha_safe_formula(formula, mapping)
    substituted = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed_formula))

    assert renamed_formula == AtomicFormula(p, (x,))
    assert substituted == Not(AtomicFormula(p, (x,)))

def test_struct_member_field_substitution():
    s = RefStruct("Subset")
    sp = RefStruct("SubsetPair")
    p = StructVar("p", s)
    q = StructVar("q", sp)
    q_u = StructMemberField(q, RefStructField("u"), s)
    p_x = StructMemberField(p, RefStructField("X"), None)
    q_u_x = StructMemberField(q_u, RefStructField("X"), None)

    formula = AtomicFormula(RefPrimPred("in"), (Var("z"), p_x))
    mapping: dict[Term, Term] = {p: q_u}

    renamed = alpha_safe_formula(formula, mapping)
    substituted = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))

    assert substituted == AtomicFormula(RefPrimPred("in"), (Var("z"), q_u_x))

def test_struct_member_con_substitution():
    s = RefStruct("Subset")
    sp = RefStruct("SubsetPair")
    p = StructVar("p", s)
    q = StructVar("q", sp)
    q_u = StructMemberField(q, RefStructField("u"), s)
    first = RefStructCon("first")
    p_first = StructMemberCon(p, first)
    q_u_first = StructMemberCon(q_u, first)

    formula = AtomicFormula(RefPrimPred("in"), (Var("z"), p_first))
    mapping: dict[Term, Term] = {p: q_u}
    renamed = alpha_safe_formula(formula, mapping)
    substituted = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))
    assert substituted == AtomicFormula(RefPrimPred("in"), (Var("z"), q_u_first))

    # StructMemberCon そのものの置換
    y = Var("y")
    mapping2: dict[Term, Term] = {p_first: y}
    renamed2 = alpha_safe_formula(formula, mapping2)
    substituted2 = beta_reduction_formula(Substitutor(mapping_adapter(mapping2)).substitute_formula(renamed2))
    assert substituted2 == AtomicFormula(RefPrimPred("in"), (Var("z"), y))


def test_alpha_equiv_free_bound_collision_and_shadowing():
    in_pred = RefPrimPred("in")
    x = Var("x")
    y = Var("y")
    z = Var("z")

    # Free x in e1 vs bound x in e2 must NOT be alpha-equivalent
    e1 = Exists(y, AtomicFormula(in_pred, (x, y)))
    e2 = Exists(x, AtomicFormula(in_pred, (x, x)))
    assert not AlphaEquiv().alpha_equiv(e1, e2)
    assert not AlphaEquiv().alpha_equiv(e2, e1)

    # Valid alpha-equivalence with swapped bound variable names and free z
    a1 = Forall(x, Forall(y, AtomicFormula(in_pred, (x, y))))
    a2 = Forall(y, Forall(x, AtomicFormula(in_pred, (y, x))))
    assert AlphaEquiv().alpha_equiv(a1, a2)

    # Asymmetric shadowing in e1: free y in e1 vs outer bound y in e2
    s1 = Forall(x, Forall(x, AtomicFormula(in_pred, (x, y))))
    s2 = Forall(y, Forall(z, AtomicFormula(in_pred, (z, y))))
    assert not AlphaEquiv().alpha_equiv(s1, s2)
    assert not AlphaEquiv().alpha_equiv(s2, s1)

    # Asymmetric shadowing in e2: outer bound x in e1 vs inner bound y in e2
    t1 = Forall(x, Forall(y, AtomicFormula(in_pred, (x, y))))
    t2 = Forall(y, Forall(y, AtomicFormula(in_pred, (y, y))))
    assert not AlphaEquiv().alpha_equiv(t1, t2)
    assert not AlphaEquiv().alpha_equiv(t2, t1)
