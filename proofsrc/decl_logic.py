from ast_types import RefFact, RefAxiom, RefTheorem, RefDefConExist, RefDefConUniq, RefDefFunExist, RefDefFunUniq, DeclarationContextNameSpace, Formula, Axiom, Theorem, DefCon, DefFun, ExistsUniq, RefDefCon, RefDefFun, Forall, Implies, AtomicFormula, Compound, Var, RefEquality, StructVar, RefDefConStruct, StructFunApp, StructMemberField, RefStructCondition, Struct, Term, RefStructField, RefStructMemberCondition, StructCon, StructMemberCon, RefStructMemberConExist, RefStructMemberConUniq, StructSelf
from logic_utils import AlphaEquiv, Substitutor, collect_vars, fresh_var, strip_forall_vars, make_forall_vars, beta_reduction_formula, beta_reduction_var_term, alpha_safe_formula, mapping_adapter

class DeclLogicError(Exception):
    def __init__(self, msg: str):
        self.msg = msg

def extract_struct_con_theorem(struct: Struct, theorem_formula: Formula) -> tuple[tuple[Var | StructVar, ...], StructVar, ExistsUniq]:
    cur = theorem_formula
    param_vars: list[Var | StructVar] = []
    param_mapping: dict[Term, Term] = {}
    for param in struct.params:
        if not isinstance(cur, Forall):
            raise DeclLogicError(f"conclusion of theorem for struct constant of {struct.name} must bind parameter {param.name}")
        q = cur.var
        if isinstance(param, Var):
            if not isinstance(q, Var):
                raise DeclLogicError(f"parameter {param.name} of {struct.name} must be a variable, got {type(q)}")
        else:
            if not isinstance(q, StructVar) or q.ref_struct != param.ref_struct:
                raise DeclLogicError(f"parameter {param.name} of {struct.name} must have type {param.ref_struct.name}")
            expected_type_args = tuple(
                beta_reduction_var_term(Substitutor(mapping_adapter(param_mapping)).substitute_var_term(arg))
                for arg in param.type_args
            )
            if len(q.type_args) != len(expected_type_args) or not all(
                AlphaEquiv().alpha_equiv_var_term(actual_a, expected_a)
                for actual_a, expected_a in zip(q.type_args, expected_type_args)
            ):
                raise DeclLogicError(f"parameter {param.name} of {struct.name} has mismatched type arguments")
        param_vars.append(q)
        param_mapping[param] = q
        cur = cur.body
    if not isinstance(cur, Forall) or not isinstance(cur.var, StructVar) or cur.var.ref_struct != struct.ref:
        raise DeclLogicError(f"conclusion of theorem for struct constant of {struct.name} is not a form of \\forall ... \\forall x: {struct.name} \\exists! y ...")
    m_var = cur.var
    if len(m_var.type_args) != len(param_vars) or not all(
        AlphaEquiv().alpha_equiv_var_term(actual_a, expected_a)
        for actual_a, expected_a in zip(m_var.type_args, param_vars)
    ):
        raise DeclLogicError(f"struct variable {m_var.name} must be parameterized by the theorem's parameters")
    if not isinstance(cur.body, ExistsUniq):
        raise DeclLogicError(f"conclusion of theorem for struct constant of {struct.name} is not a form of \\forall ... \\forall x: {struct.name} \\exists! y ...")
    return tuple(param_vars), m_var, cur.body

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
        struct = decl.get_ast(Struct, ref_struct.name)
        struct_con = decl.get_ast(StructCon, f"{ref_struct.name}.{fact.parent.struct_con.name}")
        theorem_formula = decl.get_ast(Theorem, struct_con.ref_theorem.name).conclusion
        param_vars, m_var, existsuniq_body = extract_struct_con_theorem(struct, theorem_formula)
        if len(target.type_args) != len(param_vars):
            raise DeclLogicError(f"{ref_struct.name} expects {len(param_vars)} type argument(s), got {len(target.type_args)}")
        mapping_struct: dict[Term, Term] = {}
        for param_var, arg in zip(param_vars, target.type_args):
            mapping_struct[param_var] = arg
        mapping_struct[m_var] = target
        renamed_existsuniq = alpha_safe_formula(existsuniq_body, mapping_struct)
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
    target: StructVar | StructMemberField | RefDefConStruct | StructFunApp,
    decl: DeclarationContextNameSpace,
) -> dict[tuple[StructVar | StructMemberField | RefDefConStruct | StructFunApp, RefStructCondition], Formula]:
    ref_struct = target.ref_struct
    if ref_struct is None:
        raise DeclLogicError(f"ref_struct of {target} is unknown")
    struct = decl.get_ast(Struct, ref_struct.name)
    if len(target.type_args) != len(struct.params):
        raise DeclLogicError(f"{ref_struct.name} expects {len(struct.params)} type argument(s), got {len(target.type_args)}")
    mapping: dict[Term, Term] = {}
    for param, arg in zip(struct.params, target.type_args):
        mapping[param] = arg
    conditions: dict[tuple[StructVar | StructMemberField | RefDefConStruct | StructFunApp, RefStructCondition], Formula] = {}
    for field in struct.fields:
        if isinstance(field, Var):
            member = StructMemberField(target, RefStructField(field.name), None)
            mapping[field] = member
        else:
            inst_type_args = tuple(
                beta_reduction_var_term(Substitutor(mapping_adapter(mapping)).substitute_var_term(arg))
                for arg in field.type_args
            )
            member = StructMemberField(target, RefStructField(field.name), field.ref_struct, inst_type_args)
            mapping[field] = member
            conditions.update(collect_struct_conditions(member, decl))
    for ref_cond, cond_formula in struct.conditions.items():
        renamed = alpha_safe_formula(cond_formula, mapping)
        instantiated = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))
        conditions[(target, ref_cond)] = instantiated
    return conditions
