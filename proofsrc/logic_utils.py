from ast_types import Or, Not, Forall, Exists, ExistsUniq, Implies, Iff, And, AtomicFormula, Compound, RefDefCon, RefDefConTerm, RefDefConStruct, RefDefFunStruct, StructFunApp, Var, Bottom, Term, Formula, PredTemplate, PredLambda, VarTerm, PredTerm, FunTemplate, FunTerm, FunLambda, RefPrimPred, RefDefPred, RefDefFun, RefDefFunTerm, RefEquality, LogicError, DeclarationContextNameSpace, DefConTerm, DefConStruct, DefFunTerm, DefFunStruct, DefPred, StructVar, StructMemberField, StructMemberPred, StructPred, Struct, RefStructField, StructMemberCon, StructSelf
from typing import Mapping, Sequence
from dataclasses import dataclass, field
import re

def flatten_op(expr: Formula, op: type[And] | type[Or]) -> list[Formula]:
    if isinstance(expr, op):
        return flatten_op(expr.left, op) + flatten_op(expr.right, op)
    else:
        return [expr]

@dataclass(frozen=True)
class AlphaEnv:
    env1: dict[Var | StructVar | PredTemplate | FunTemplate, int] = field(default_factory=dict)
    env2: dict[Var | StructVar | PredTemplate | FunTemplate, int] = field(default_factory=dict)
    next_level: int = 0

    def bind(self, v1: Var | StructVar | PredTemplate | FunTemplate, v2: Var | StructVar | PredTemplate | FunTemplate) -> "AlphaEnv":
        level = self.next_level
        return AlphaEnv(self.env1 | {v1: level}, self.env2 | {v2: level}, level + 1)

class AlphaEquiv:
    def begin_log(self, depth: int, e1: Formula | Term, e2: Formula | Term, env: AlphaEnv):
        if False:
            print(f"{'  ' * depth}[{e1.__class__.__name__}] e1: {e1}")
            print(f"{'  ' * depth}[{e2.__class__.__name__}] e2: {e2}")
            print(f"{'  ' * depth}[env1] {", ".join([str(k) + ": " + str(v) for k, v in env.env1.items()])}")
            print(f"{'  ' * depth}[env2] {", ".join([str(k) + ": " + str(v) for k, v in env.env2.items()])}")

    def end_log(self, depth: int, result: bool):
        if False:
            mark = "✅ True" if result else f"❌ False"
            print(f"{'  ' * depth}{mark}")

    def alpha_equiv_var(self, e1: Var | StructVar | PredTemplate | FunTemplate, e2: Var | StructVar | PredTemplate | FunTemplate, env: AlphaEnv, depth: int) -> bool:
        if type(e1) is not type(e2):
            return False
        in1 = e1 in env.env1
        in2 = e2 in env.env2
        if in1 or in2:
            return in1 and in2 and env.env1[e1] == env.env2[e2]
        if isinstance(e1, StructVar) and isinstance(e2, StructVar):
            return (
                e1.name == e2.name
                and e1.ref_struct == e2.ref_struct
                and len(e1.type_args) == len(e2.type_args)
                and all(self.alpha_equiv_var_term(a1, a2, AlphaEnv(), depth + 1) for a1, a2 in zip(e1.type_args, e2.type_args))
            )
        return e1 == e2

    def alpha_equiv_con(self, e1: RefDefCon | RefDefConTerm | RefDefConStruct | RefPrimPred | RefDefPred | RefDefFun | RefDefFunTerm | RefDefFunStruct, e2: RefDefCon | RefDefConTerm | RefDefConStruct | RefPrimPred | RefDefPred | RefDefFun | RefDefFunTerm | RefDefFunStruct, depth: int) -> bool:
        if type(e1) is not type(e2):
            return False
        return e1.name == e2.name

    def alpha_equiv_compound(self, e1: Compound, e2: Compound, env: AlphaEnv, depth: int) -> bool:
        if not self.alpha_equiv_fun_term(e1.fun, e2.fun, env, depth+1):
            return False
        if len(e1.args) != len(e2.args):
            return False
        for a, b in zip(e1.args, e2.args):
            if not self.alpha_equiv_term(a, b, env, depth+1):
                return False
        return True

    def alpha_equiv_pred_lambda(self, e1: PredLambda, e2: PredLambda, env: AlphaEnv, depth: int) -> bool:
        if len(e1.args) != len(e2.args):
            return False
        newenv = env
        for a, b in zip(e1.args, e2.args):
            newenv = newenv.bind(a, b)
        return self.alpha_equiv_formula(e1.body, e2.body, newenv, depth+1)

    def alpha_equiv_fun_lambda(self, e1: FunLambda, e2: FunLambda, env: AlphaEnv, depth: int) -> bool:
        if len(e1.args) != len(e2.args):
            return False
        newenv = env
        for a, b in zip(e1.args, e2.args):
            newenv = newenv.bind(a, b)
        return self.alpha_equiv_var_term(e1.body, e2.body, newenv, depth+1)

    def alpha_equiv_var_term(self, e1: VarTerm, e2: VarTerm, env: AlphaEnv | None = None, depth: int = 0) -> bool:
        if env is None:
            env = AlphaEnv()
        self.begin_log(depth, e1, e2, env)
        if isinstance(e1, (Var, StructVar)) and isinstance(e2, (Var, StructVar)):
            result = self.alpha_equiv_var(e1, e2, env, depth)
        elif isinstance(e1, StructMemberField) and isinstance(e2, StructMemberField):
            result = (
                e1.struct_field == e2.struct_field
                and e1.ref_struct == e2.ref_struct
                and self.alpha_equiv_var_term(e1.parent, e2.parent, env, depth + 1)
            )
        elif isinstance(e1, StructMemberCon) and isinstance(e2, StructMemberCon):
            result = (
                e1.struct_con == e2.struct_con
                and self.alpha_equiv_var_term(e1.parent, e2.parent, env, depth + 1)
            )
        elif isinstance(e1, StructSelf) and isinstance(e2, StructSelf):
            result = e1.ref_struct == e2.ref_struct
        elif isinstance(e1, RefDefCon) and isinstance(e2, RefDefCon):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, RefDefConTerm) and isinstance(e2, RefDefConTerm):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, RefDefConStruct) and isinstance(e2, RefDefConStruct):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, StructFunApp) and isinstance(e2, StructFunApp):
            result = (
                self.alpha_equiv_con(e1.fun, e2.fun, depth)
                and e1.ref_struct == e2.ref_struct
                and len(e1.args) == len(e2.args)
                and all(self.alpha_equiv_var_term(a1, a2, env, depth + 1) for a1, a2 in zip(e1.args, e2.args))
                and len(e1.type_args) == len(e2.type_args)
                and all(self.alpha_equiv_var_term(t1, t2, env, depth + 1) for t1, t2 in zip(e1.type_args, e2.type_args))
            )
        elif isinstance(e1, Compound) and isinstance(e2, Compound):
            result = self.alpha_equiv_compound(e1, e2, env, depth)
        else:
            result = False
        self.end_log(depth, result)
        return result

    def alpha_equiv_pred_term(self, e1: PredTerm, e2: PredTerm, env: AlphaEnv, depth: int) -> bool:
        self.begin_log(depth, e1, e2, env)
        if isinstance(e1, PredTemplate) and isinstance(e2, PredTemplate):
            result = self.alpha_equiv_var(e1, e2, env, depth)
        elif isinstance(e1, RefEquality) and isinstance(e2, RefEquality):
            result = True
        elif isinstance(e1, RefPrimPred) and isinstance(e2, RefPrimPred):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, RefDefPred) and isinstance(e2, RefDefPred):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, PredLambda) and isinstance(e2, PredLambda):
            result = self.alpha_equiv_pred_lambda(e1, e2, env, depth)
        elif isinstance(e1, StructMemberPred) and isinstance(e2, StructMemberPred):
            result = (e1.struct_pred == e2.struct_pred and self.alpha_equiv_var_term(e1.parent, e2.parent, env, depth + 1))
        else:
            result = False
        self.end_log(depth, result)
        return result

    def alpha_equiv_fun_term(self, e1: FunTerm, e2: FunTerm, env: AlphaEnv, depth: int) -> bool:
        self.begin_log(depth, e1, e2, env)
        if isinstance(e1, RefDefFun) and isinstance(e2, RefDefFun):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, RefDefFunTerm) and isinstance(e2, RefDefFunTerm):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, RefDefFunStruct) and isinstance(e2, RefDefFunStruct):
            result = self.alpha_equiv_con(e1, e2, depth)
        elif isinstance(e1, FunTemplate) and isinstance(e2, FunTemplate):
            result = self.alpha_equiv_var(e1, e2, env, depth)
        elif isinstance(e1, FunLambda) and isinstance(e2, FunLambda):
            result = self.alpha_equiv_fun_lambda(e1, e2, env, depth)
        else:
            result = False
        self.end_log(depth, result)
        return result

    def alpha_equiv_term(self, e1: Term, e2: Term, env: AlphaEnv, depth: int) -> bool:
        if isinstance(e1, VarTerm) and isinstance(e2, VarTerm):
            result = self.alpha_equiv_var_term(e1, e2, env, depth)
        elif isinstance(e1, PredTerm) and isinstance(e2, PredTerm):
            result = self.alpha_equiv_pred_term(e1, e2, env, depth)
        elif isinstance(e1, FunTerm) and isinstance(e2, FunTerm):
            result = self.alpha_equiv_fun_term(e1, e2, env, depth)
        else:
            result = False
        return result

    def alpha_equiv_symbol(self, e1: AtomicFormula, e2: AtomicFormula, env: AlphaEnv, depth: int) -> bool:
        if not self.alpha_equiv_pred_term(e1.pred, e2.pred, env, depth+1):
            return False
        if len(e1.args) != len(e2.args):
            return False
        if isinstance(e1.pred, RefEquality):
            a1, b1 = e1.args
            a2, b2 = e2.args
            return (self.alpha_equiv_term(a1, a2, env, depth+1) and self.alpha_equiv_term(b1, b2, env, depth+1)) or (self.alpha_equiv_term(a1, b2, env, depth+1) and self.alpha_equiv_term(b1, a2, env, depth+1))
        for a, b in zip(e1.args, e2.args):
            if not self.alpha_equiv_term(a, b, env, depth+1):
                return False
        return True

    def alpha_equiv_not(self, e1: Not, e2: Not, env: AlphaEnv, depth: int) -> bool:
        return self.alpha_equiv_formula(e1.body, e2.body, env, depth+1)

    def alpha_equiv_and(self, e1: Formula, e2: Formula, env: AlphaEnv, op: type[And] | type[Or], depth: int) -> bool:
        parts1 = flatten_op(e1, op)
        parts2 = flatten_op(e2, op)

        if len(parts1) != len(parts2):
            return False

        matched = [False] * len(parts2)
        for p1 in parts1:
            found = False
            for i, p2 in enumerate(parts2):
                if not matched[i] and self.alpha_equiv_formula(p1, p2, env, depth+1):
                    matched[i] = True
                    found = True
                    break
            if not found:
                return False

        return True

    def alpha_equiv_implies(self, e1: Implies | Iff, e2: Implies | Iff, env: AlphaEnv, depth: int) -> bool:
        return self.alpha_equiv_formula(e1.left, e2.left, env, depth+1) and self.alpha_equiv_formula(e1.right, e2.right, env, depth+1)

    def alpha_equiv_quantifier(self, e1: Forall | Exists | ExistsUniq, e2: Forall | Exists | ExistsUniq, env: AlphaEnv, quantifier_type: type[Forall] | type[Exists] | type[ExistsUniq], depth: int) -> bool:
        if type(e1) is not type(e2):
            return False
        if isinstance(e1, Forall):
            vars1, body1 = strip_forall_vars(e1)
            vars2, body2 = strip_forall_vars(e2)
        else:
            vars1, body1 = strip_exists_vars(e1, type(e1))
            vars2, body2 = strip_exists_vars(e2, type(e1))

        if len(vars1) != len(vars2):
            return False

        newenv = env
        for v1, v2 in zip(vars1, vars2):
            if type(v1) is not type(v2):
                return False
            if isinstance(v1, StructVar) and isinstance(v2, StructVar):
                if v1.ref_struct != v2.ref_struct or len(v1.type_args) != len(v2.type_args):
                    return False
                if not all(self.alpha_equiv_var_term(a1, a2, newenv, depth + 1) for a1, a2 in zip(v1.type_args, v2.type_args)):
                    return False
            if isinstance(v1, PredTemplate) and isinstance(v2, PredTemplate):
                if v1.arity != v2.arity:
                    return False
            if isinstance(v1, FunTemplate) and isinstance(v2, FunTemplate):
                if v1.arity != v2.arity:
                    return False
            newenv = newenv.bind(v1, v2)
        return self.alpha_equiv_formula(body1, body2, newenv, depth+1)

    def alpha_equiv_formula(self, e1: Formula, e2: Formula, env: AlphaEnv, depth: int) -> bool:
        self.begin_log(depth, e1, e2, env)
        if isinstance(e1, AtomicFormula) and isinstance(e2, AtomicFormula):
            result = self.alpha_equiv_symbol(e1, e2, env, depth)
        elif isinstance(e1, Not) and isinstance(e2, Not):
            result = self.alpha_equiv_not(e1, e2, env, depth)
        elif isinstance(e1, And) and isinstance(e2, And):
            result = self.alpha_equiv_and(e1, e2, env, And, depth)
        elif isinstance(e1, Or) and isinstance(e2, Or):
            result = self.alpha_equiv_and(e1, e2, env, Or, depth)
        elif isinstance(e1, Implies) and isinstance(e2, Implies):
            result = self.alpha_equiv_implies(e1, e2, env, depth)
        elif isinstance(e1, Iff) and isinstance(e2, Iff):
            result = self.alpha_equiv_implies(e1, e2, env, depth)
        elif isinstance(e1, Forall) and isinstance(e2, Forall):
            result = self.alpha_equiv_quantifier(e1, e2, env, Forall, depth)
        elif isinstance(e1, Exists) and isinstance(e2, Exists):
            result = self.alpha_equiv_quantifier(e1, e2, env, Exists, depth)
        elif isinstance(e1, ExistsUniq) and isinstance(e2, ExistsUniq):
            result = self.alpha_equiv_quantifier(e1, e2, env, ExistsUniq, depth)
        else:
            result = False
        self.end_log(depth, result)
        return result

    def alpha_equiv(self, e1: Formula, e2: Formula) -> bool:
        return self.alpha_equiv_formula(e1, e2, AlphaEnv(), 0)

def strip_forall_vars(e: Formula) -> tuple[list[Var | StructVar | PredTemplate | FunTemplate], Formula]:
    vars_: list[Var | StructVar | PredTemplate | FunTemplate] = []
    body = e
    while isinstance(body, Forall):
        vars_.append(body.var)
        body = body.body
    return vars_, body

def strip_exists_vars(e: Formula, quantifier_type: type[Exists] | type[ExistsUniq]) -> tuple[list[Var], Formula]:
    vars_: list[Var] = []
    body = e
    while isinstance(body, quantifier_type):
        vars_.append(body.var)
        body = body.body
    return vars_, body

def make_forall_vars(e: Formula, vars_: list[Var | StructVar | PredTemplate | FunTemplate]) -> Formula:
    body = e
    for var in reversed(vars_):
        body = Forall(var, body)
    return body

def make_exists_vars(e: Formula, quantifier_type: type[Exists] | type[ExistsUniq], vars_: list[Var]) -> Formula:
    body = e
    for var in reversed(vars_):
        body = quantifier_type(var, body)
    return body

def collect_vars(expr: Formula | Term, used_bv: set[Var | StructVar] | None = None, used_bpt: set[PredTemplate] | None = None, used_bft: set[FunTemplate] | None = None) -> tuple[set[Var | StructVar], set[Var | StructVar], set[PredTemplate], set[PredTemplate], set[FunTemplate], set[FunTemplate]]:
    if used_bv is None:
        used_bv = set()
    if used_bpt is None:
        used_bpt = set()
    if used_bft is None:
        used_bft = set()

    if isinstance(expr, Var):
        if expr in used_bv:
            return set(), set(), set(), set(), set(), set()
        else:
            return {expr}, set(), set(), set(), set(), set()
    elif isinstance(expr, StructVar):
        if expr in used_bv:
            return set(), set(), set(), set(), set(), set()
        found_fv: set[Var | StructVar] = {expr}
        found_bv: set[Var | StructVar] = set()
        found_fpt: set[PredTemplate] = set()
        found_bpt: set[PredTemplate] = set()
        found_fft: set[FunTemplate] = set()
        found_bft: set[FunTemplate] = set()
        for arg in expr.type_args:
            fv, bv, fpt, bpt, fft, bft = collect_vars(arg, set(), set(), set())
            found_fv.update(fv)
            found_bv.update(bv)
            found_fpt.update(fpt)
            found_bpt.update(bpt)
            found_fft.update(fft)
            found_bft.update(bft)
        return found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft
    elif isinstance(expr, StructFunApp):
        found_fv: set[Var | StructVar] = set()
        found_bv: set[Var | StructVar] = set()
        found_fpt: set[PredTemplate] = set()
        found_bpt: set[PredTemplate] = set()
        found_fft: set[FunTemplate] = set()
        found_bft: set[FunTemplate] = set()
        for arg in expr.args + expr.type_args:
            fv, bv, fpt, bpt, fft, bft = collect_vars(arg, used_bv, used_bpt, used_bft)
            found_fv.update(fv)
            found_bv.update(bv)
            found_fpt.update(fpt)
            found_bpt.update(bpt)
            found_fft.update(fft)
            found_bft.update(bft)
        return found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft
    elif isinstance(expr, (StructMemberField, StructMemberPred, StructMemberCon)):
        return collect_vars(expr.parent, used_bv, used_bpt, used_bft)
    elif isinstance(expr, PredTemplate):
        if expr in used_bpt:
            return set(), set(), set(), set(), set(), set()
        else:
            return set(), set(), {expr}, set(), set(), set()
    elif isinstance(expr, FunTemplate):
        if expr in used_bft:
            return set(), set(), set(), set(), set(), set()
        else:
            return set(), set(), set(), set(), {expr}, set()
    elif isinstance(expr, (RefDefCon, RefDefConTerm, RefDefConStruct, RefEquality, RefPrimPred, RefDefPred, RefDefFun, RefDefFunTerm, RefDefFunStruct, StructSelf)):
        return set(), set(), set(), set(), set(), set()
    elif isinstance(expr, (AtomicFormula, Compound)):
        if isinstance(expr, AtomicFormula):
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.pred, used_bv, used_bpt, used_bft)
        else:
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.fun, used_bv, used_bpt, used_bft)
        for arg in expr.args:
            fv, bv, fpt, bpt, fft, bft = collect_vars(arg, used_bv, used_bpt, used_bft)
            found_fv.update(fv)
            found_bv.update(bv)
            found_fpt.update(fpt)
            found_bpt.update(bpt)
            found_fft.update(fft)
            found_bft.update(bft)
        return found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft
    elif isinstance(expr, Not):
        return collect_vars(expr.body, used_bv, used_bpt, used_bft)
    elif isinstance(expr, (And, Or, Implies, Iff)):
        found_fv1, found_bv1, found_fpt1, found_bpt1, found_fft1, found_bft1 = collect_vars(expr.left, used_bv, used_bpt, used_bft)
        found_fv2, found_bv2, found_fpt2, found_bpt2, found_fft2, found_bft2 = collect_vars(expr.right, used_bv, used_bpt, used_bft)
        return found_fv1 | found_fv2, found_bv1 | found_bv2, found_fpt1 | found_fpt2, found_bpt1 | found_bpt2, found_fft1 | found_fft2, found_bft1 | found_bft2
    elif isinstance(expr, (Forall, Exists, ExistsUniq)):
        if isinstance(expr.var, Var):
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.body, used_bv | {expr.var}, used_bpt, used_bft)
            found_bv.add(expr.var)
        elif isinstance(expr.var, StructVar):
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.body, used_bv | {expr.var}, used_bpt, used_bft)
            for arg in expr.var.type_args:
                fv, bv, fpt, bpt, fft, bft = collect_vars(arg, used_bv, used_bpt, used_bft)
                found_fv.update(fv)
                found_bv.update(bv)
                found_fpt.update(fpt)
                found_bpt.update(bpt)
                found_fft.update(fft)
                found_bft.update(bft)
            found_bv.add(expr.var)
        elif isinstance(expr.var, PredTemplate):
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.body, used_bv, used_bpt | {expr.var}, used_bft)
            found_bpt.add(expr.var)
        elif isinstance(expr.var, FunTemplate):
            found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.body, used_bv, used_bpt, used_bft | {expr.var})
            found_bft.add(expr.var)
        else:
            raise LogicError(f"Unexpected type: {type(expr.var)}")
        return found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft
    elif isinstance(expr, (PredLambda, FunLambda)):
        found_fv, found_bv, found_fpt, found_bpt, found_fft, found_bft = collect_vars(expr.body, used_bv | set(expr.args), used_bpt, used_bft)
        return found_fv, found_bv | set(expr.args), found_fpt, found_bpt, found_fft, found_bft
    else:
        raise LogicError(f"Unexpected type {type(expr)}")

@dataclass
class ExpansionCache:
    by_value: dict[Formula, Formula] = field(default_factory=dict)
    by_id: dict[int, tuple[Formula, Formula]] = field(default_factory=dict)

def expand_default_formula(e: Formula, decl: DeclarationContextNameSpace, cache: ExpansionCache | None = None) -> Formula:
    if cache is None:
        return normalize_neg(DefExpander([], decl).expand_defs_formula(e))
    by_id = cache.by_id.get(id(e))
    if by_id is not None and by_id[0] is e:
        return by_id[1]
    cached = cache.by_value.get(e)
    if cached is not None:
        cache.by_id[id(e)] = (e, cached)
        return cached
    expanded = normalize_neg(DefExpander([], decl).expand_defs_formula(e))
    cache.by_value[e] = expanded
    cache.by_id[id(e)] = (e, expanded)
    return expanded

def alpha_equiv_with_defs(e1: Bottom | Formula, e2: Bottom | Formula, decl: DeclarationContextNameSpace, refs: list[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred] | None = None, cache: ExpansionCache | None = None) -> bool:
    if isinstance(e1, Bottom) or isinstance(e2, Bottom):
        return isinstance(e1, Bottom) and isinstance(e2, Bottom)
    if not refs:
        e1_exp = expand_default_formula(e1, decl, cache)
        e2_exp = expand_default_formula(e2, decl, cache)
    else:
        e1_exp = normalize_neg(DefExpander(refs, decl).expand_defs_formula(e1))
        e2_exp = normalize_neg(DefExpander(refs, decl).expand_defs_formula(e2))
    return AlphaEquiv().alpha_equiv(e1_exp, e2_exp)

def expand_struct_member_pred_once(expr: AtomicFormula, decl: DeclarationContextNameSpace) -> Formula:
    if not isinstance(expr.pred, StructMemberPred):
        raise LogicError(f"Expected StructMemberPred, got {type(expr.pred)}")
    expander = DefExpander([], decl)
    structpred, mapping = expander._expand_struct_member_pred(expr.pred)
    for def_arg, ref_arg in zip(structpred.args, expr.args):
        mapping[def_arg] = ref_arg
    renamed_formula = alpha_safe_formula(structpred.formula, mapping)
    return beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed_formula))

@dataclass
class DefExpander:
    refs: Sequence[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred]
    decl: DeclarationContextNameSpace
    indexes: Mapping[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, Sequence[int]] = field(default_factory=dict[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, list[int]])
    counter: dict[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, int] = field(init=False, default_factory=dict[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, int])

    def _expand_struct_member_pred(self, pred: StructMemberPred) -> tuple[StructPred, dict[Term, Term]]:
        if isinstance(pred.parent, StructSelf):
            raise LogicError(f"Unexpected StructSelf in {pred}")
        if pred.parent.ref_struct is None:
            raise LogicError(f"ref_struct of {pred.parent} is unknown")
        struct = self.decl.get_ast(Struct, pred.parent.ref_struct.name)
        structpred = self.decl.get_ast(StructPred, f"{pred.parent.ref_struct.name}.{pred.struct_pred.name}")
        mapping: dict[Term, Term] = {StructSelf(pred.parent.ref_struct): pred.parent}
        for param, arg in zip(struct.params, pred.parent.type_args):
            mapping[param] = arg
        for f in struct.fields:
            if isinstance(f, Var):
                mapping[f] = StructMemberField(pred.parent, RefStructField(f.name), None)
            else:
                inst_type_args = tuple(
                    beta_reduction_var_term(Substitutor(mapping_adapter(mapping)).substitute_var_term(arg))
                    for arg in f.type_args
                )
                mapping[f] = StructMemberField(pred.parent, RefStructField(f.name), f.ref_struct, inst_type_args)
        return structpred, mapping

    def expand_defs_var_term(self, expr: VarTerm) -> VarTerm:
        if isinstance(expr, (Var, StructSelf, RefDefCon, RefDefConStruct)):
            return expr
        elif isinstance(expr, StructVar):
            return StructVar(expr.name, expr.ref_struct, tuple(self.expand_defs_var_term(arg) for arg in expr.type_args))
        elif isinstance(expr, StructFunApp):
            return StructFunApp(
                expr.fun,
                tuple(self.expand_defs_var_term(arg) for arg in expr.args),
                expr.ref_struct,
                tuple(self.expand_defs_var_term(arg) for arg in expr.type_args),
            )
        elif isinstance(expr, StructMemberField):
            new_parent = self.expand_defs_var_term(expr.parent)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            if isinstance(new_parent, RefDefConStruct):
                should_expand = False
                if len(self.refs) == 0:
                    should_expand = True
                elif new_parent in self.refs:
                    target_indexes = self.indexes.get(new_parent, [])
                    self.counter[new_parent] = self.counter.get(new_parent, 0) + 1
                    if not target_indexes or self.counter[new_parent] in target_indexes:
                        should_expand = True
                if should_expand:
                    defconstruct = self.decl.get_ast(DefConStruct, new_parent.name)
                    struct = self.decl.get_ast(Struct, defconstruct.ref_struct.name)
                    field_idx = next(i for i, f in enumerate(struct.fields) if f.name == expr.struct_field.name)
                    return self.expand_defs_var_term(defconstruct.args[field_idx])
            elif isinstance(new_parent, StructFunApp):
                should_expand = False
                if len(self.refs) == 0:
                    should_expand = True
                elif new_parent.fun in self.refs:
                    target_indexes = self.indexes.get(new_parent.fun, [])
                    self.counter[new_parent.fun] = self.counter.get(new_parent.fun, 0) + 1
                    if not target_indexes or self.counter[new_parent.fun] in target_indexes:
                        should_expand = True
                if should_expand:
                    deffunstruct = self.decl.get_ast(DefFunStruct, new_parent.fun.name)
                    struct = self.decl.get_ast(Struct, deffunstruct.ref_struct.name)
                    field_idx = next(i for i, f in enumerate(struct.fields) if f.name == expr.struct_field.name)
                    mapping: dict[Term, Term] = dict(zip(deffunstruct.params, new_parent.args))
                    renamed_term = alpha_safe_var_term(deffunstruct.args[field_idx], mapping)
                    expanded = beta_reduction_var_term(Substitutor(mapping_adapter(mapping)).substitute_var_term(renamed_term))
                    return self.expand_defs_var_term(expanded)
            return StructMemberField(new_parent, expr.struct_field, expr.ref_struct, tuple(self.expand_defs_var_term(arg) for arg in expr.type_args))
        elif isinstance(expr, StructMemberCon):
            new_parent = self.expand_defs_var_term(expr.parent)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberCon(new_parent, expr.struct_con)
        elif isinstance(expr, RefDefConTerm):
            defconterm = self.decl.get_ast(DefConTerm, expr.name)
            should_expand = False
            if expr in self.refs:
                target_indexes = self.indexes.get(expr, [])
                self.counter[expr] = self.counter.get(expr, 0) + 1
                if not target_indexes:
                    should_expand = True
                elif self.counter[expr] in target_indexes:
                    should_expand = True
            if should_expand:
                return self.expand_defs_var_term(defconterm.varterm)
            return expr
        elif isinstance(expr, Compound):
            if isinstance(expr.fun, RefDefFunTerm):
                deffunterm = self.decl.get_ast(DefFunTerm, expr.fun.name)
                should_expand = False
                if expr.fun in self.refs:
                    target_indexes = self.indexes.get(expr.fun, [])
                    self.counter[expr.fun] = self.counter.get(expr.fun, 0) + 1
                    if not target_indexes:
                        should_expand = True
                    elif self.counter[expr.fun] in target_indexes:
                        should_expand = True
                if should_expand:
                    mapping: dict[Term, Term] = dict(zip(deffunterm.args, expr.args))
                    renamed_term = alpha_safe_var_term(deffunterm.varterm, mapping)
                    expanded = Substitutor(mapping_adapter(mapping)).substitute_var_term(renamed_term)
                    return self.expand_defs_var_term(expanded)
            return Compound(expr.fun, tuple(self.expand_defs_term(arg) for arg in expr.args))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def expand_defs_pred_term(self, expr: PredTerm) -> PredTerm:
        if isinstance(expr, (PredTemplate, RefPrimPred, RefDefPred)):
            return expr
        elif isinstance(expr, PredLambda):
            return PredLambda(expr.args, self.expand_defs_formula(expr.body))
        elif isinstance(expr, StructMemberPred):
            if len(self.refs) == 0:
                structpred, mapping = self._expand_struct_member_pred(expr)
                renamed = alpha_safe_formula(structpred.formula, mapping)
                formula = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed))
                return PredLambda(structpred.args, self.expand_defs_formula(formula))
            new_parent = self.expand_defs_var_term(expr.parent)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberPred(new_parent, expr.struct_pred)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def expand_defs_fun_term(self, expr: FunTerm) -> FunTerm:
        if isinstance(expr, (FunTemplate, RefDefFun, RefDefFunTerm, RefDefFunStruct)):
            return expr
        elif isinstance(expr, FunLambda):
            return FunLambda(expr.args, self.expand_defs_var_term(expr.body))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def expand_defs_term(self, expr: Term) -> Term:
        if isinstance(expr, VarTerm):
            return self.expand_defs_var_term(expr)
        elif isinstance(expr, PredTerm):
            return self.expand_defs_pred_term(expr)
        elif isinstance(expr, FunTerm):
            return self.expand_defs_fun_term(expr)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def expand_defs_formula(self, expr: Formula) -> Formula:
        if isinstance(expr, AtomicFormula):
            if isinstance(expr.pred, RefDefPred):
                defpred = self.decl.get_ast(DefPred, expr.pred.name)
                should_expand = False
                if len(self.refs) == 0 and defpred.autoexpand:
                    should_expand = True
                elif expr.pred in self.refs:
                    target_indexes = self.indexes.get(expr.pred, [])
                    self.counter[expr.pred] = self.counter.get(expr.pred, 0) + 1
                    if not target_indexes:
                        should_expand = True
                    elif self.counter[expr.pred] in target_indexes:
                        should_expand = True
                if should_expand:
                    mapping: dict[Term, Term] = dict(zip(defpred.args, expr.args))
                    renamed_formula = alpha_safe_formula(defpred.formula, mapping)
                    expanded = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed_formula))
                    return self.expand_defs_formula(expanded)
            elif isinstance(expr.pred, StructMemberPred):
                if len(self.refs) == 0:
                    structpred, mapping = self._expand_struct_member_pred(expr.pred)
                    for def_arg, ref_arg in zip(structpred.args, expr.args):
                        mapping[def_arg] = ref_arg
                    renamed_formula = alpha_safe_formula(structpred.formula, mapping)
                    expanded = beta_reduction_formula(Substitutor(mapping_adapter(mapping)).substitute_formula(renamed_formula))
                    return self.expand_defs_formula(expanded)
            return AtomicFormula(expr.pred, tuple(self.expand_defs_term(arg) for arg in expr.args))
        elif isinstance(expr, Not):
            return Not(self.expand_defs_formula(expr.body))
        elif isinstance(expr, (And, Or, Implies, Iff)):
            return type(expr)(self.expand_defs_formula(expr.left), self.expand_defs_formula(expr.right))
        elif isinstance(expr, Forall):
            if isinstance(expr.var, StructVar):
                new_var = StructVar(expr.var.name, expr.var.ref_struct, tuple(self.expand_defs_var_term(arg) for arg in expr.var.type_args))
                return Forall(new_var, self.expand_defs_formula(expr.body))
            return Forall(expr.var, self.expand_defs_formula(expr.body))
        elif isinstance(expr, (Exists, ExistsUniq)):
            return type(expr)(expr.var, self.expand_defs_formula(expr.body))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

def normalize_neg(expr: Formula) -> Formula:
    if isinstance(expr, AtomicFormula):
        return expr
    elif isinstance(expr, Not):
        if isinstance(expr.body, Not):
            return expr.body.body
        else:
            return expr
    elif isinstance(expr, (And, Or, Implies, Iff)):
        return type(expr)(normalize_neg(expr.left), normalize_neg(expr.right))
    elif isinstance(expr, Forall):
        return Forall(expr.var, normalize_neg(expr.body))
    elif isinstance(expr, (Exists, ExistsUniq)):
        return type(expr)(expr.var, normalize_neg(expr.body))
    else:
        raise LogicError(f"Unexpected type: {type(expr)}")

def fresh_name(item: Var | StructVar | PredTemplate | FunTemplate, used_items: set[Var | StructVar | PredTemplate | FunTemplate]) -> str:
    used_names = {item.name for item in used_items}
    if item.name not in used_names:
        return item.name
    match = re.match(r"^(.*)_(\d+)$", item.name)
    if match:
        base_name = match.group(1)
        i = int(match.group(2)) + 1
    else:
        base_name = item.name
        i = 0
    new_name = f"{base_name}_{i}"
    while new_name in used_names:
        i += 1
        new_name = f"{base_name}_{i}"
    return new_name

def fresh_var(var: Var, used_items: set[Var | StructVar | PredTemplate | FunTemplate]) -> Var:
    return Var(fresh_name(var, used_items))

def fresh_struct_var(var: StructVar, used_items: set[Var | StructVar | PredTemplate | FunTemplate]) -> StructVar:
    return StructVar(fresh_name(var, used_items), var.ref_struct, var.type_args)

def fresh_pred_tmpl(pred_tmpl: PredTemplate, used_items: set[Var | StructVar | PredTemplate | FunTemplate]) -> PredTemplate:
    return PredTemplate(fresh_name(pred_tmpl, used_items), pred_tmpl.arity)

def fresh_fun_tmpl(fun_tmpl: FunTemplate, used_items: set[Var | StructVar | PredTemplate | FunTemplate]) -> FunTemplate:
    return FunTemplate(fresh_name(fun_tmpl, used_items), fun_tmpl.arity)

@dataclass
class Substitutor:
    mapping: tuple[Mapping[VarTerm, VarTerm], Mapping[PredTerm, PredTerm], Mapping[FunTerm, FunTerm]]
    indexes: Mapping[Term, Sequence[int]] = field(default_factory=dict[Term, list[int]])
    rewrite_type_args: bool = True
    counter: dict[Term, int] = field(init=False, default_factory=dict[Term, int])

    def _apply_substitute[T: Term](self, expr: T, mapping: Mapping[T, T]) -> T | None:
        if not mapping:
            return None
        v = mapping.get(expr)
        if v is not None:
            self.counter[expr] = self.counter.get(expr, 0) + 1
            target_indices = self.indexes.get(expr, [])
            if not target_indices or self.counter[expr] in target_indices:
                return v
            else:
                return expr
        return None

    def substitute_var_term(
        self,
        expr: VarTerm,
        bound_struct: dict[StructVar, StructVar] | None = None,
        shadowed: frozenset[Var | StructVar | PredTemplate | FunTemplate] = frozenset(),
    ) -> VarTerm:
        if bound_struct is None:
            bound_struct = {}
        if isinstance(expr, StructVar) and expr in bound_struct:
            return bound_struct[expr]
        if not isinstance(expr, (Var, StructVar)) or expr not in shadowed:
            substituted = self._apply_substitute(expr, self.mapping[0])
            if substituted is not None:
                return substituted
        if isinstance(expr, (Var, StructVar, StructSelf, RefDefCon, RefDefConTerm, RefDefConStruct)):
            return expr
        elif isinstance(expr, StructFunApp):
            new_args = tuple(self.substitute_var_term(a, bound_struct, shadowed) for a in expr.args)
            new_type_args = tuple(self.substitute_var_term(a, bound_struct, shadowed) for a in expr.type_args) if self.rewrite_type_args else expr.type_args
            return StructFunApp(expr.fun, new_args, expr.ref_struct, new_type_args)
        elif isinstance(expr, StructMemberField):
            new_parent = self.substitute_var_term(expr.parent, bound_struct, shadowed)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            if new_parent == expr.parent:
                return expr
            new_type_args = tuple(self.substitute_var_term(arg, bound_struct, shadowed) for arg in expr.type_args) if self.rewrite_type_args else expr.type_args
            return StructMemberField(new_parent, expr.struct_field, expr.ref_struct, new_type_args)
        elif isinstance(expr, StructMemberCon):
            new_parent = self.substitute_var_term(expr.parent, bound_struct, shadowed)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberCon(new_parent, expr.struct_con)
        elif isinstance(expr, Compound):
            return Compound(self.substitute_fun_term(expr.fun, bound_struct, shadowed), tuple(self.substitute_term(arg, bound_struct, shadowed) for arg in expr.args))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def substitute_pred_term(
        self,
        expr: PredTerm,
        bound_struct: dict[StructVar, StructVar] | None = None,
        shadowed: frozenset[Var | StructVar | PredTemplate | FunTemplate] = frozenset(),
    ) -> PredTerm:
        if bound_struct is None:
            bound_struct = {}
        if not isinstance(expr, PredTemplate) or expr not in shadowed:
            substituted = self._apply_substitute(expr, self.mapping[1])
            if substituted is not None:
                return substituted
        if isinstance(expr, (PredTemplate, RefEquality, RefPrimPred, RefDefPred)):
            return expr
        elif isinstance(expr, PredLambda):
            return PredLambda(expr.args, self.substitute_formula(expr.body, bound_struct, shadowed | set(expr.args)))
        elif isinstance(expr, StructMemberPred):
            new_parent = self.substitute_var_term(expr.parent, bound_struct, shadowed)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberPred(new_parent, expr.struct_pred)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def substitute_fun_term(
        self,
        expr: FunTerm,
        bound_struct: dict[StructVar, StructVar] | None = None,
        shadowed: frozenset[Var | StructVar | PredTemplate | FunTemplate] = frozenset(),
    ) -> FunTerm:
        if bound_struct is None:
            bound_struct = {}
        if not isinstance(expr, FunTemplate) or expr not in shadowed:
            substituted = self._apply_substitute(expr, self.mapping[2])
            if substituted is not None:
                return substituted
        if isinstance(expr, (FunTemplate, RefDefFun, RefDefFunTerm, RefDefFunStruct)):
            return expr
        elif isinstance(expr, FunLambda):
            return FunLambda(expr.args, self.substitute_var_term(expr.body, bound_struct, shadowed | set(expr.args)))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def substitute_term(
        self,
        expr: Term,
        bound_struct: dict[StructVar, StructVar] | None = None,
        shadowed: frozenset[Var | StructVar | PredTemplate | FunTemplate] = frozenset(),
    ) -> Term:
        if isinstance(expr, VarTerm):
            return self.substitute_var_term(expr, bound_struct, shadowed)
        elif isinstance(expr, PredTerm):
            return self.substitute_pred_term(expr, bound_struct, shadowed)
        elif isinstance(expr, FunTerm):
            return self.substitute_fun_term(expr, bound_struct, shadowed)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def substitute_formula(
        self,
        expr: Formula,
        bound_struct: dict[StructVar, StructVar] | None = None,
        shadowed: frozenset[Var | StructVar | PredTemplate | FunTemplate] = frozenset(),
    ) -> Formula:
        if bound_struct is None:
            bound_struct = {}
        if isinstance(expr, AtomicFormula):
            return AtomicFormula(self.substitute_pred_term(expr.pred, bound_struct, shadowed), tuple(self.substitute_term(arg, bound_struct, shadowed) for arg in expr.args))

        elif isinstance(expr, Not):
            return Not(self.substitute_formula(expr.body, bound_struct, shadowed))

        elif isinstance(expr, (And, Or, Implies, Iff)):
            return type(expr)(self.substitute_formula(expr.left, bound_struct, shadowed), self.substitute_formula(expr.right, bound_struct, shadowed))

        elif isinstance(expr, Forall):
            if self.rewrite_type_args and isinstance(expr.var, StructVar) and expr.var.type_args:
                new_var = StructVar(expr.var.name, expr.var.ref_struct, tuple(self.substitute_var_term(arg, bound_struct, shadowed) for arg in expr.var.type_args))
                return Forall(new_var, self.substitute_formula(expr.body, bound_struct | {expr.var: new_var}, shadowed | {expr.var}))
            return Forall(expr.var, self.substitute_formula(expr.body, bound_struct, shadowed | {expr.var}))

        elif isinstance(expr, (Exists, ExistsUniq)):
            return type(expr)(expr.var, self.substitute_formula(expr.body, bound_struct, shadowed | {expr.var}))

        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

def beta_reduction_var_term(term: VarTerm) -> VarTerm:
    if isinstance(term, Compound):
        if isinstance(term.fun, FunLambda):
            mapping: dict[VarTerm, VarTerm] = {}
            for a, b in zip(term.fun.args, term.args):
                if not isinstance(b, VarTerm):
                    raise LogicError(f"Unexpected type: {type(b)}")
                mapping[a] = b
            return beta_reduction_var_term(Substitutor((mapping, {}, {})).substitute_var_term(term.fun.body))
        else:
            return Compound(term.fun, tuple(beta_reduction_term(arg) for arg in term.args))
    elif isinstance(term, StructVar):
        if term.type_args:
            return StructVar(term.name, term.ref_struct, tuple(beta_reduction_var_term(arg) for arg in term.type_args))
        return term
    elif isinstance(term, StructFunApp):
        new_args = tuple(beta_reduction_var_term(arg) for arg in term.args)
        new_type_args = tuple(beta_reduction_var_term(arg) for arg in term.type_args)
        return StructFunApp(term.fun, new_args, term.ref_struct, new_type_args)
    elif isinstance(term, StructMemberField):
        new_parent = beta_reduction_var_term(term.parent)
        if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
            raise LogicError(f"Unexpected type: {type(new_parent)}")
        new_type_args = tuple(beta_reduction_var_term(arg) for arg in term.type_args)
        return StructMemberField(new_parent, term.struct_field, term.ref_struct, new_type_args)
    elif isinstance(term, StructMemberCon):
        new_parent = beta_reduction_var_term(term.parent)
        if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
            raise LogicError(f"Unexpected type: {type(new_parent)}")
        return StructMemberCon(new_parent, term.struct_con)
    else:
        return term

def beta_reduction_term(term: Term) -> Term:
    if isinstance(term, VarTerm):
        return beta_reduction_var_term(term)
    elif isinstance(term, StructMemberPred):
        new_parent = beta_reduction_var_term(term.parent)
        if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
            raise LogicError(f"Unexpected type: {type(new_parent)}")
        return StructMemberPred(new_parent, term.struct_pred)
    elif isinstance(term, PredLambda):
        return PredLambda(term.args, beta_reduction_formula(term.body))
    elif isinstance(term, FunLambda):
        return FunLambda(term.args, beta_reduction_var_term(term.body))
    else:
        return term

def beta_reduction_formula(formula: Formula) -> Formula:
    if isinstance(formula, AtomicFormula):
        if isinstance(formula.pred, PredLambda):
            mapping: dict[VarTerm, VarTerm] = {}
            for a, b in zip(formula.pred.args, formula.args):
                if not isinstance(b, VarTerm):
                    raise LogicError(f"Unexpected type: {type(b)}")
                mapping[a] = b
            return beta_reduction_formula(Substitutor((mapping, {}, {})).substitute_formula(formula.pred.body))
        else:
            pred = formula.pred
            if isinstance(pred, StructMemberPred):
                new_parent = beta_reduction_var_term(pred.parent)
                if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                    raise LogicError(f"Unexpected type: {type(new_parent)}")
                pred = StructMemberPred(new_parent, pred.struct_pred)
            return AtomicFormula(pred, tuple(beta_reduction_term(arg) for arg in formula.args))
    elif isinstance(formula, Not):
        return Not(beta_reduction_formula(formula.body))
    elif isinstance(formula, (And, Or, Implies, Iff)):
        return type(formula)(beta_reduction_formula(formula.left), beta_reduction_formula(formula.right))
    elif isinstance(formula, Forall):
        if isinstance(formula.var, StructVar) and formula.var.type_args:
            new_var = StructVar(formula.var.name, formula.var.ref_struct, tuple(beta_reduction_var_term(arg) for arg in formula.var.type_args))
            return Forall(new_var, beta_reduction_formula(formula.body))
        return Forall(formula.var, beta_reduction_formula(formula.body))
    elif isinstance(formula, (Exists, ExistsUniq)):
        return type(formula)(formula.var, beta_reduction_formula(formula.body))
    else:
        raise LogicError(f"Unexpected type: {type(formula)}")

@dataclass(frozen=True)
class RenameEnv:
    var: dict[Var, Var] = field(default_factory=dict)
    struct_var: dict[StructVar, StructVar] = field(default_factory=dict)
    pred_tmpl: dict[PredTemplate, PredTemplate] = field(default_factory=dict)
    fun_tmpl: dict[FunTemplate, FunTemplate] = field(default_factory=dict)

    def bind_var(self, old: Var, new: Var) -> "RenameEnv":
        return RenameEnv(self.var | {old: new}, self.struct_var, self.pred_tmpl, self.fun_tmpl)

    def bind_struct_var(self, old: StructVar, new: StructVar) -> "RenameEnv":
        return RenameEnv(self.var, self.struct_var | {old: new}, self.pred_tmpl, self.fun_tmpl)

    def bind_pred_tmpl(self, old: PredTemplate, new: PredTemplate) -> "RenameEnv":
        return RenameEnv(self.var, self.struct_var, self.pred_tmpl | {old: new}, self.fun_tmpl)

    def bind_fun_tmpl(self, old: FunTemplate, new: FunTemplate) -> "RenameEnv":
        return RenameEnv(self.var, self.struct_var, self.pred_tmpl, self.fun_tmpl | {old: new})

class AlphaRename:
    def __init__(self, rename_map_var: dict[Var, Var], rename_map_struct_var: dict[StructVar, StructVar], rename_map_pred_tmpl: dict[PredTemplate, PredTemplate], rename_map_fun_tmpl: dict[FunTemplate, FunTemplate]) -> None:
        self.rename_map_var = rename_map_var
        self.rename_map_struct_var = rename_map_struct_var
        self.rename_map_pred_tmpl = rename_map_pred_tmpl
        self.rename_map_fun_tmpl = rename_map_fun_tmpl

    def alpha_rename_var(self, expr: Var, active: RenameEnv) -> Var:
        return active.var.get(expr, expr)

    def alpha_rename_struct_var(self, expr: StructVar, active: RenameEnv) -> StructVar:
        return active.struct_var.get(expr, expr)

    def alpha_rename_pred_tmpl(self, expr: PredTemplate, active: RenameEnv) -> PredTemplate:
        return active.pred_tmpl.get(expr, expr)

    def alpha_rename_fun_tmpl(self, expr: FunTemplate, active: RenameEnv) -> FunTemplate:
        return active.fun_tmpl.get(expr, expr)

    def alpha_rename_var_term(self, expr: VarTerm, active: RenameEnv | None = None) -> VarTerm:
        if active is None:
            active = RenameEnv()
        if isinstance(expr, Var):
            return self.alpha_rename_var(expr, active)
        elif isinstance(expr, StructVar):
            return self.alpha_rename_struct_var(expr, active)
        elif isinstance(expr, StructFunApp):
            new_args = tuple(self.alpha_rename_var_term(arg, active) for arg in expr.args)
            new_type_args = tuple(self.alpha_rename_var_term(arg, active) for arg in expr.type_args)
            return StructFunApp(expr.fun, new_args, expr.ref_struct, new_type_args)
        elif isinstance(expr, StructMemberField):
            new_parent = self.alpha_rename_var_term(expr.parent, active)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            if new_parent == expr.parent:
                return expr
            new_type_args = tuple(self.alpha_rename_var_term(arg, active) for arg in expr.type_args)
            return StructMemberField(new_parent, expr.struct_field, expr.ref_struct, new_type_args)
        elif isinstance(expr, StructMemberCon):
            new_parent = self.alpha_rename_var_term(expr.parent, active)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberCon(new_parent, expr.struct_con)
        elif isinstance(expr, (RefDefCon, RefDefConTerm, RefDefConStruct, StructSelf)):
            return expr
        elif isinstance(expr, Compound):
            return Compound(self.alpha_rename_fun_term(expr.fun, active), tuple(self.alpha_rename_term(a, active) for a in expr.args))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def alpha_rename_pred_term(self, expr: PredTerm, active: RenameEnv | None = None) -> PredTerm:
        if active is None:
            active = RenameEnv()
        if isinstance(expr, PredTemplate):
            return self.alpha_rename_pred_tmpl(expr, active)
        elif isinstance(expr, (RefEquality, RefPrimPred, RefDefPred)):
            return expr
        elif isinstance(expr, PredLambda):
            new_active = active
            new_args: list[Var] = []
            for a in expr.args:
                new_a = self.rename_map_var.get(a, a)
                new_active = new_active.bind_var(a, new_a)
                new_args.append(new_a)
            return PredLambda(tuple(new_args), self.alpha_rename_formula(expr.body, new_active))
        elif isinstance(expr, StructMemberPred):
            new_parent = self.alpha_rename_var_term(expr.parent, active)
            if not isinstance(new_parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise LogicError(f"Unexpected type: {type(new_parent)}")
            return StructMemberPred(new_parent, expr.struct_pred)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def alpha_rename_fun_term(self, expr: FunTerm, active: RenameEnv | None = None) -> FunTerm:
        if active is None:
            active = RenameEnv()
        if isinstance(expr, FunTemplate):
            return self.alpha_rename_fun_tmpl(expr, active)
        elif isinstance(expr, (RefDefFun, RefDefFunTerm, RefDefFunStruct)):
            return expr
        elif isinstance(expr, FunLambda):
            new_active = active
            new_args: list[Var] = []
            for a in expr.args:
                new_a = self.rename_map_var.get(a, a)
                new_active = new_active.bind_var(a, new_a)
                new_args.append(new_a)
            return FunLambda(tuple(new_args), self.alpha_rename_var_term(expr.body, new_active))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def alpha_rename_term(self, expr: Term, active: RenameEnv | None = None) -> Term:
        if isinstance(expr, VarTerm):
            return self.alpha_rename_var_term(expr, active)
        elif isinstance(expr, PredTerm):
            return self.alpha_rename_pred_term(expr, active)
        elif isinstance(expr, FunTerm):
            return self.alpha_rename_fun_term(expr, active)
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

    def alpha_rename_formula(self, expr: Formula, active: RenameEnv | None = None) -> Formula:
        if active is None:
            active = RenameEnv()
        if isinstance(expr, AtomicFormula):
            return AtomicFormula(self.alpha_rename_pred_term(expr.pred, active), tuple(self.alpha_rename_term(a, active) for a in expr.args))
        elif isinstance(expr, Not):
            return Not(self.alpha_rename_formula(expr.body, active))
        elif isinstance(expr, (And, Or, Implies, Iff)):
            return type(expr)(self.alpha_rename_formula(expr.left, active), self.alpha_rename_formula(expr.right, active))
        elif isinstance(expr, Forall):
            if isinstance(expr.var, Var):
                new_v = self.rename_map_var.get(expr.var, expr.var)
                return Forall(new_v, self.alpha_rename_formula(expr.body, active.bind_var(expr.var, new_v)))
            elif isinstance(expr.var, StructVar):
                base = self.rename_map_struct_var.get(expr.var, expr.var)
                new_type_args = tuple(self.alpha_rename_var_term(arg, active) for arg in base.type_args)
                new_sv = StructVar(base.name, base.ref_struct, new_type_args)
                return Forall(new_sv, self.alpha_rename_formula(expr.body, active.bind_struct_var(expr.var, new_sv)))
            elif isinstance(expr.var, PredTemplate):
                new_pt = self.rename_map_pred_tmpl.get(expr.var, expr.var)
                return Forall(new_pt, self.alpha_rename_formula(expr.body, active.bind_pred_tmpl(expr.var, new_pt)))
            elif isinstance(expr.var, FunTemplate):
                new_ft = self.rename_map_fun_tmpl.get(expr.var, expr.var)
                return Forall(new_ft, self.alpha_rename_formula(expr.body, active.bind_fun_tmpl(expr.var, new_ft)))
            else:
                raise LogicError(f"Unexpected type: {type(expr.var)}")
        elif isinstance(expr, (Exists, ExistsUniq)):
            new_v = self.rename_map_var.get(expr.var, expr.var)
            return type(expr)(new_v, self.alpha_rename_formula(expr.body, active.bind_var(expr.var, new_v)))
        else:
            raise LogicError(f"Unexpected type: {type(expr)}")

def alpha_safe(expr: Formula | Term, mapping: Mapping[Term, Term]) -> AlphaRename:
    items_to_substitute: set[Var | StructVar | PredTemplate | FunTemplate] = set()
    for term in mapping.values():
        fv, bv, fpt, bpt, fft, bft = collect_vars(term)
        items_to_substitute.update(fv | bv | fpt | bpt | fft | bft)
    used_free_vars, used_bound_vars, used_free_pred_tmpls, used_bound_pred_tmpls, used_free_fun_tmpls, used_bound_fun_tmpls = collect_vars(expr)
    items_to_substitute.update(used_free_vars | used_free_pred_tmpls | used_free_fun_tmpls)
    rename_map_var: dict[Var, Var] = {}
    rename_map_struct_var: dict[StructVar, StructVar] = {}
    rename_map_pred_tmpl: dict[PredTemplate, PredTemplate] = {}
    rename_map_fun_tmpl: dict[FunTemplate, FunTemplate] = {}
    for target in used_bound_vars | used_bound_pred_tmpls | used_bound_fun_tmpls:
        if isinstance(target, Var):
            new_v = fresh_var(target, items_to_substitute)
            if new_v != target:
                rename_map_var[target] = new_v
            items_to_substitute.add(new_v)
        elif isinstance(target, StructVar):
            new_v = fresh_struct_var(target, items_to_substitute)
            if new_v != target:
                rename_map_struct_var[target] = new_v
            items_to_substitute.add(new_v)
        elif isinstance(target, PredTemplate):
            new_pt = fresh_pred_tmpl(target, items_to_substitute)
            if new_pt != target:
                rename_map_pred_tmpl[target] = new_pt
            items_to_substitute.add(new_pt)
        elif isinstance(target, FunTemplate):
            new_ft = fresh_fun_tmpl(target, items_to_substitute)
            if new_ft != target:
                rename_map_fun_tmpl[target] = new_ft
            items_to_substitute.add(new_ft)
        else:
            raise LogicError(f"Unexpected type: {type(target)}")
    return AlphaRename(rename_map_var, rename_map_struct_var, rename_map_pred_tmpl, rename_map_fun_tmpl)

def alpha_safe_var_term(expr: VarTerm, mapping: dict[Term, Term]) -> VarTerm:
    return alpha_safe(expr, mapping).alpha_rename_var_term(expr)

def alpha_safe_term(expr: Term, mapping: dict[Term, Term]) -> Term:
    return alpha_safe(expr, mapping).alpha_rename_term(expr)

def alpha_safe_formula(expr: Formula, mapping: Mapping[Term, Term]) -> Formula:
    return alpha_safe(expr, mapping).alpha_rename_formula(expr)

def mapping_adapter(mapping: Mapping[Term, Term]) -> tuple[dict[VarTerm, VarTerm], dict[PredTerm, PredTerm], dict[FunTerm, FunTerm]]:
    new_mapping_var: dict[VarTerm, VarTerm] = {}
    new_mapping_pred: dict[PredTerm, PredTerm] = {}
    new_mapping_fun: dict[FunTerm, FunTerm] = {}
    for k, v in mapping.items():
        if isinstance(k, VarTerm):
            if not isinstance(v, VarTerm):
                raise LogicError(f"Unexpected type: {type(v)}")
            new_mapping_var[k] = v
        elif isinstance(k, PredTerm):
            if not isinstance(v, PredTerm):
                raise LogicError(f"Unexpected type: {type(v)}")
            new_mapping_pred[k] = v
        elif isinstance(k, FunTerm):
            if not isinstance(v, FunTerm):
                raise LogicError(f"Unexpected type: {type(v)}")
            new_mapping_fun[k] = v
        else:
            raise LogicError(f"Unexpected type: {type(k)}")
    return new_mapping_var, new_mapping_pred, new_mapping_fun
