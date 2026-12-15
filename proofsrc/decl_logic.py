from ast_types import RefFact, RefAxiom, RefTheorem, RefDefConExist, RefDefConUniq, RefDefFunExist, RefDefFunUniq, DeclarationContextNameSpace, Formula, Axiom, Theorem, DefCon, DefFun, ExistsUniq, RefDefCon, RefDefFun, Forall, Implies, AtomicFormula, Compound, Var, RefEquality, StructVar, StructMemberField, RefStructCondition, Struct, Term, RefStructField, RefStructMemberCondition, StructCon, StructMemberCon, RefStructMemberConExist, RefStructMemberConUniq, StructSelf
from logic_utils import Substitutor, collect_vars, fresh_var, strip_forall_vars, make_forall_vars, beta_reduction_formula, alpha_safe_formula, mapping_adapter

class DeclLogicError(Exception):
    def __init__(self, msg: str):
        self.msg = msg

def make_formula_from_fact(fact: RefFact, decl: DeclarationContextNameSpace) -> Formula:
    if isinstance(fact, RefAxiom):
        formula = decl.get_ast(Axiom, fact.name).conclusion
    elif isinstance(fact, RefTheorem):
        formula = decl.get_ast(Theorem, fact.name).conclusion
    elif isinstance(fact, RefDefConExist):
        existsuniq = decl.get_ast(Theorem, decl.get_ast(DefCon, fact.parent.name).ref_theorem.name).conclusion
        if not isinstance(existsuniq, ExistsUniq):
            raise DeclLogicError(f"conclusion of theorem for constant {fact.parent.name} is not a form of \\exists! ...")
        formula = beta_reduction_formula(Substitutor(({existsuniq.var: RefDefCon(fact.parent.name)}, {}, {})).substitute_formula(existsuniq.body))
    elif isinstance(fact, RefDefConUniq):
        existsuniq = decl.get_ast(Theorem, decl.get_ast(DefCon, fact.parent.name).ref_theorem.name).conclusion
        if not isinstance(existsuniq, ExistsUniq):
            raise DeclLogicError(f"conclusion of theorem for constant {fact.parent.name} is not a form of \\exists! ...")
        fv, bv, fpt, bpt, fft, bft = collect_vars(existsuniq.body)
        var = fresh_var(existsuniq.var, fv | bv | fpt | bpt | fft | bft)
        body = beta_reduction_formula(Substitutor(({existsuniq.var: var}, {}, {})).substitute_formula(existsuniq.body))
        equality = decl.get_equality()
        if equality is None:
            raise DeclLogicError("uniqueness requires equality, but equality has not been declared yet")
        formula = Forall(var, Implies(body, AtomicFormula(RefEquality(equality.ref.name), (var, RefDefCon(fact.parent.name)))))
    elif isinstance(fact, RefDefFunExist):
        args, body = strip_forall_vars(decl.get_ast(Theorem, decl.get_ast(DefFun, fact.parent.name).ref_theorem.name).conclusion)
        if isinstance(body, ExistsUniq):
            existence_formula = beta_reduction_formula(Substitutor(({body.var: Compound(RefDefFun(fact.parent.name), tuple(args))}, {}, {})).substitute_formula(body.body))
        elif isinstance(body, Implies) and isinstance(body.right, ExistsUniq):
            existence_formula = Implies(body.left, beta_reduction_formula(Substitutor(({body.right.var: Compound(RefDefFun(fact.parent.name), tuple(args))}, {}, {})).substitute_formula(body.right.body)))
        else:
            raise DeclLogicError(f"conclusion of theorem for function {fact.parent.name} is not a form of \\forall ... \\forall \\exists! ...")
        formula = make_forall_vars(existence_formula, args)
    elif isinstance(fact, RefDefFunUniq):
        args, body = strip_forall_vars(decl.get_ast(Theorem, decl.get_ast(DefFun, fact.parent.name).ref_theorem.name).conclusion)
        equality = decl.get_equality()
        if equality is None:
            raise DeclLogicError("uniqueness requires equality, but equality has not been declared yet")
        if isinstance(body, ExistsUniq):
            uniqueness_formula = Forall(body.var, Implies(body.body, AtomicFormula(RefEquality(equality.ref.name), (Var(body.var.name), Compound(RefDefFun(fact.parent.name), tuple(args))))))
        elif isinstance(body, Implies) and isinstance(body.right, ExistsUniq):
            uniqueness_formula = Implies(body.left, Forall(body.right.var, Implies(body.right.body, AtomicFormula(RefEquality(equality.ref.name), (Var(body.right.var.name), Compound(RefDefFun(fact.parent.name), tuple(args)))))))
        else:
            raise DeclLogicError(f"conclusion of theorem for function {fact.parent.name} is not a form of \\forall ... \\forall \\exists! ...")
        formula = make_forall_vars(uniqueness_formula, args)
    elif isinstance(fact, RefStructMemberCondition):
        conditions = collect_struct_conditions(fact.parent, decl)
        key = (fact.parent, fact.struct_condition)
        if key not in conditions:
            raise DeclLogicError(f"condition {fact.struct_condition.name} is not found")
        formula = conditions[key]
    elif isinstance(fact, (RefStructMemberConExist, RefStructMemberConUniq)):
        target = fact.parent.parent
        if isinstance(target, StructSelf):
            raise DeclLogicError(f"Unexpected StructSelf: {target}")
        ref_struct = target.ref_struct
        if ref_struct is None:
            raise DeclLogicError(f"ref_struct of {target} is unknown")
        struct_con = decl.get_ast(StructCon, f"{ref_struct.name}.{fact.parent.struct_con.name}")
        theorem_formula = decl.get_ast(Theorem, struct_con.ref_theorem.name).conclusion
        if not (isinstance(theorem_formula, Forall) and isinstance(theorem_formula.var, StructVar) and isinstance(theorem_formula.body, ExistsUniq)):
            raise DeclLogicError(f"conclusion of theorem for struct constant {struct_con.name} is not a form of \\forall x: {ref_struct.name} \\exists! y ...")
        mapping_struct: dict[Term, Term] = {theorem_formula.var: target}
        renamed_existsuniq = alpha_safe_formula(theorem_formula.body, mapping_struct)
        instantiated_existsuniq = beta_reduction_formula(Substitutor(mapping_adapter(mapping_struct)).substitute_formula(renamed_existsuniq))
        if not isinstance(instantiated_existsuniq, ExistsUniq):
            raise DeclLogicError(f"Expected ExistsUniq, got {type(instantiated_existsuniq)}")
        if isinstance(fact, RefStructMemberConExist):
            mapping_con: dict[Term, Term] = {instantiated_existsuniq.var: fact.parent}
            renamed_body = alpha_safe_formula(instantiated_existsuniq.body, mapping_con)
            formula = beta_reduction_formula(Substitutor(mapping_adapter(mapping_con)).substitute_formula(renamed_body))
        else:
            fv1, bv1, fpt1, bpt1, fft1, bft1 = collect_vars(instantiated_existsuniq.body)
            fv2, bv2, fpt2, bpt2, fft2, bft2 = collect_vars(fact.parent)
            var = fresh_var(
                instantiated_existsuniq.var,
                fv1 | bv1 | fpt1 | bpt1 | fft1 | bft1 | fv2 | bv2 | fpt2 | bpt2 | fft2 | bft2,
            )
            body = beta_reduction_formula(Substitutor(({instantiated_existsuniq.var: var}, {}, {})).substitute_formula(instantiated_existsuniq.body))
            equality = decl.get_equality()
            if equality is None:
                raise DeclLogicError("uniqueness requires equality, but equality has not been declared yet")
            formula = Forall(var, Implies(body, AtomicFormula(RefEquality(equality.ref.name), (var, fact.parent))))
    else:
        raise DeclLogicError(f"Unexpected type {type(fact)}")

    return formula

def collect_struct_conditions(
    target: StructVar | StructMemberField,
    decl: DeclarationContextNameSpace,
) -> dict[tuple[StructVar | StructMemberField, RefStructCondition], Formula]:
    ref_struct = target.ref_struct
    if ref_struct is None:
        raise DeclLogicError(f"ref_struct of {target} is unknown")
    struct = decl.get_ast(Struct, ref_struct.name)
    mapping: dict[Term, Term] = {}
    conditions: dict[tuple[StructVar | StructMemberField, RefStructCondition], Formula] = {}
    for field in struct.fields:
        if isinstance(field, Var):
            member = StructMemberField(target, RefStructField(field.name), None)
            mapping[field] = member
        else:
            member = StructMemberField(target, RefStructField(field.name), field.ref_struct)
            mapping[field] = member
            conditions.update(collect_struct_conditions(member, decl))
    for ref_cond, cond_formula in struct.conditions.items():
        renamed = alpha_safe_formula(cond_formula, mapping)
        instantiated = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))
        conditions[(target, ref_cond)] = instantiated
    return conditions
