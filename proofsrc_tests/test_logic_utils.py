from logic_utils import alpha_safe_formula, Substitutor, beta_reduction_formula, mapping_adapter
from ast_types import Term, Var, PredTemplate, PredLambda, AtomicFormula, Not, RefStruct, StructVar, RefStructField, StructMemberField, RefPrimPred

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
