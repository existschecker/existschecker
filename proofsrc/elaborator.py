from lsprotocol import types as lsp
from pygls import uris
from immutables import Map
from ast_types import LexedUnit, Term, Declaration, PrimPred, Axiom, Theorem, DefPred, DefCon, DefConTerm, DefConStruct, DefFun, DefFunTerm, DefFunStruct, Equality, InvalidDeclaration, Formula, AtomicFormula, Not, And, Or, Implies, Iff, Forall, Exists, ExistsUniq, PredTemplate, Var, FunTemplate, RefEquality, Compound, RefPrimPred, RefDefPred, RefDefCon, RefDefConTerm, RefDefConStruct, RefDefFun, RefDefFunTerm, RefDefFunStruct, StructFunApp, VarTerm, PredTerm, FunTerm, Control, Any, Assume, Divide, Some, Construct, Deny, Case, Contradict, Explode, Apply, Lift, Characterize, Invoke, Expand, Fold, Pad, Split, Connect, Substitute, Show, Assert, InvalidControl, RefAxiom, RefTheorem, RefDefConExist, RefDefConUniq, RefDefFunExist, RefDefFunUniq, RefFact, PredLambda, FunLambda, Bottom, Include, InvalidInclude, DeclarationContextNameSpace, RefStruct, Struct, RefStructCondition, RefStructMemberCondition, StructVar, RefStructField, StructMemberField, RefStructPred, StructPred, ElaboratedUnit, StructCon, RefStructCon, ContextError, StructMemberPred, StructMemberCon, RefStructMemberConExist, RefStructMemberConUniq, StructSelf
from resolved_ast_types import ResolvedTerm, ResolvedFormula, ResolvedVarTerm, ResolvedVar, ResolvedRefDefCon, ResolvedRefDefConTerm, ResolvedRefDefConStruct, ResolvedFunTerm, ResolvedRefDefFun, ResolvedRefDefFunTerm, ResolvedRefDefFunStruct, ResolvedStructFunApp, ResolvedFunTemplate, ResolvedFunLambda, ResolvedCompound, ResolvedPredTerm, ResolvedRefEquality, ResolvedRefPrimPred, ResolvedRefDefPred, ResolvedPredTemplate, ResolvedPredLambda, ResolvedAtomicFormula, ResolvedNot, ResolvedAnd, ResolvedOr, ResolvedImplies, ResolvedIff, ResolvedForall, ResolvedExists, ResolvedExistsUniq, ResolvedBottom, ResolvedRefFact, ResolvedRefAxiom, ResolvedRefTheorem, ResolvedRefDefConExist, ResolvedRefDefConUniq, ResolvedRefDefFunExist, ResolvedRefDefFunUniq, ResolvedControl, ResolvedInvalidControl, ResolvedAssume, ResolvedAny, ResolvedCase, ResolvedDivide, ResolvedSome, ResolvedConstruct, ResolvedDeny, ResolvedContradict, ResolvedExplode, ResolvedApply, ResolvedLift, ResolvedCharacterize, ResolvedInvoke, ResolvedExpand, ResolvedFold, ResolvedPad, ResolvedSplit, ResolvedConnect, ResolvedSubstitute, ResolvedShow, ResolvedAssert, ResolvedDeclaration, ResolvedInvalidDeclaration, ResolvedPrimPred, ResolvedAxiom, ResolvedTheorem, ResolvedDefPred, ResolvedDefCon, ResolvedDefConTerm, ResolvedDefConStruct, ResolvedDefFun, ResolvedDefFunTerm, ResolvedDefFunStruct, ResolvedEquality, ResolvedInclude, ResolvedInvalidInclude, ResolvedRefStruct, ResolvedStructVar, ResolvedStructMemberField, ResolvedRefStructCondition, ResolvedRefStructMemberCondition, ResolvedStruct, ResolvedStructPred, ResolvedStructMemberPred, ResolvedRefStructPred, ResolvedUnit, ResolvedStructCon, ResolvedRefStructCon, ResolvedStructMemberCon, ResolvedRefStructMemberConExist, ResolvedRefStructMemberConUniq, ResolvedStructSelf
from lexer import Token
from logic_utils import LogicError
from decl_logic import DeclLogicError

class ElaborateError(Exception):
    def __init__(self, node: ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact, msg: str) -> None:
        self.node = node
        self.msg = msg

class Elaborator:
    def __init__(self, lexed_unit: LexedUnit, resolved_unit: ResolvedUnit, decl: DeclarationContextNameSpace) -> None:
        self.lexed_unit = lexed_unit
        self.resolved_unit = resolved_unit
        self.decl = decl

    def add_lsp_error(self, token: Token, message: str) -> None:
        uri = uris.from_fs_path(token.file)
        if uri is None:
            return
        diag = lsp.Diagnostic(
            range=lsp.Range(
                start=lsp.Position(line=token.line - 1, character=token.column - 1),
                end=lsp.Position(line=token.end_line - 1, character=token.end_column - 1)
            ),
            message=message,
            source="Elaborator",
            severity=lsp.DiagnosticSeverity.Error
        )
        self.diagnostics.append(diag)

    def get_node_token(self, node: ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact) -> Token:
        return self.resolved_unit.resolved_node_to_token[id(node)][0]

    def add_node_to_token(self, node: Declaration | Control | Formula | Term | RefFact | RefStruct | RefStructCondition | StructVar | RefStructPred | RefStructCon, resolved: ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact | ResolvedRefStruct | ResolvedRefStructCondition | ResolvedRefStructPred | ResolvedRefStructCon) -> None:
        if id(resolved) in self.resolved_unit.resolved_node_to_token:
            self.node_to_token[id(node)] = self.resolved_unit.resolved_node_to_token[id(resolved)]
            self.nodes.append(node)

    def build_token_to_node(self) -> tuple[dict[Token, Declaration | Control | Formula | Term | RefFact | RefStruct | RefStructCondition | StructVar | RefStructPred | RefStructCon], dict[Token, Control]]:
        token_to_node: dict[Token, Declaration | Control | Formula | Term | RefFact | RefStruct | RefStructCondition | StructVar | RefStructPred | RefStructCon] = {}
        token_to_control: dict[Token, Control] = {}
        for node in reversed(self.nodes):
            start_token, end_token = self.node_to_token[id(node)]
            start = self.lexed_unit.token_to_index[start_token]
            end = self.lexed_unit.token_to_index[end_token]
            for index in range(start, end + 1):
                token_to_node[self.lexed_unit.tokens[index]] = node
        for node in reversed(self.nodes):
            if isinstance(node, Control):
                start_token, end_token = self.node_to_token[id(node)]
                start = self.lexed_unit.token_to_index[start_token]
                end = self.lexed_unit.token_to_index[end_token]
                for index in range(start, end + 1):
                    token_to_control[self.lexed_unit.tokens[index]] = node
        return token_to_node, token_to_control

    def elaborate_unit(self) -> ElaboratedUnit:
        self.node_to_token: dict[int, tuple[Token, Token]] = {}
        self.nodes: list[Declaration | Control | Formula | Term | RefFact | RefStruct | RefStructCondition | StructVar | RefStructPred | RefStructCon] = []
        self.diagnostics: list[lsp.Diagnostic] = []
        if isinstance(self.resolved_unit.resolved_ast, ResolvedInclude):
            ast = self.elaborate_include(self.resolved_unit.resolved_ast)
        else:
            ast = self.elaborate_declaration(self.resolved_unit.resolved_ast)
        token_to_node, token_to_control = self.build_token_to_node()
        return ElaboratedUnit(ast, Map(self.node_to_token), tuple(self.nodes), Map(token_to_node), Map(token_to_control), tuple(self.diagnostics))

    def elaborate_include(self, node: ResolvedInclude) -> Include:
        if isinstance(node, ResolvedInvalidInclude):
            return InvalidInclude(node.file, node.token)
        else:
            return Include(node.file, node.token)

    def elaborate_declaration(self, node: ResolvedDeclaration) -> Declaration:
        try:
            if isinstance(node, ResolvedPrimPred):
                return self.elaborate_primpred(node)
            elif isinstance(node, ResolvedAxiom):
                return self.elaborate_axiom(node)
            elif isinstance(node, ResolvedTheorem):
                return self.elaborate_theorem(node)
            elif isinstance(node, ResolvedDefPred):
                return self.elaborate_defpred(node)
            elif isinstance(node, ResolvedDefCon):
                return self.elaborate_defcon(node)
            elif isinstance(node, ResolvedDefConTerm):
                return self.elaborate_defconterm(node)
            elif isinstance(node, ResolvedDefConStruct):
                return self.elaborate_defconstruct(node)
            elif isinstance(node, ResolvedDefFun):
                return self.elaborate_deffun(node)
            elif isinstance(node, ResolvedDefFunTerm):
                return self.elaborate_deffunterm(node)
            elif isinstance(node, ResolvedDefFunStruct):
                return self.elaborate_deffunstruct(node)
            elif isinstance(node, ResolvedEquality):
                return self.elaborate_equality(node)
            elif isinstance(node, ResolvedStruct):
                return self.elaborate_struct(node)
            elif isinstance(node, ResolvedStructPred):
                return self.elaborate_struct_predicate(node)
            elif isinstance(node, ResolvedStructCon):
                return self.elaborate_struct_constant(node)
            elif isinstance(node, ResolvedInvalidDeclaration):
                return self.elaborate_invalid_declaration(node)
            else:
                msg = f"Unsupported node {node}"
                raise ElaborateError(node, msg)
        except ElaborateError as e:
            self.add_lsp_error(self.get_node_token(e.node), e.msg)
            elaborated = InvalidDeclaration(node.name)
            self.add_node_to_token(elaborated, node)
            return elaborated
        except (DeclLogicError, ContextError, LogicError) as e:
            self.add_lsp_error(self.get_node_token(node), e.msg)
            elaborated = InvalidDeclaration(node.name)
            self.add_node_to_token(elaborated, node)
            return elaborated

    def elaborate_primpred(self, node: ResolvedPrimPred) -> PrimPred:
        ref = RefPrimPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        elaborated = PrimPred(node.name, ref, node.arity, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_axiom(self, node: ResolvedAxiom) -> Axiom:
        ref = RefAxiom(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Axiom(node.name, ref, conclusion)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_theorem(self, node: ResolvedTheorem) -> Theorem:
        ref = RefTheorem(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        conclusion = self.elaborate_formula(node.conclusion)
        proof = self.elaborate_block(node.proof)
        elaborated = Theorem(node.name, ref, conclusion, proof)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_defpred(self, node: ResolvedDefPred) -> DefPred:
        ref = RefDefPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        args = self.elaborate_vars_or_pred_tmpls_or_fun_tmpls(node.args)
        formula = self.elaborate_formula(node.formula)
        elaborated = DefPred(node.name, ref, args, formula, node.autoexpand, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_defcon(self, node: ResolvedDefCon) -> DefCon:
        ref = RefDefCon(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        ref_theorem = RefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        elaborated = DefCon(node.name, ref, ref_theorem, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_defconterm(self, node: ResolvedDefConTerm) -> DefConTerm:
        ref = RefDefConTerm(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        varterm = self.elaborate_var_term(node.varterm)
        elaborated = DefConTerm(node.name, ref, varterm, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_defconstruct(self, node: ResolvedDefConStruct) -> DefConStruct:
        ref_struct = RefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
        ref = RefDefConStruct(node.ref.name, ref_struct, type_args)
        self.add_node_to_token(ref, node.ref)
        args = tuple(self.elaborate_var_term(arg) for arg in node.args)
        proof = self.elaborate_block(node.proof)
        elaborated = DefConStruct(node.name, ref, ref_struct, type_args, args, proof)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_deffun(self, node: ResolvedDefFun) -> DefFun:
        ref = RefDefFun(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        ref_theorem = RefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        elaborated = DefFun(node.name, ref, ref_theorem, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_deffunterm(self, node: ResolvedDefFunTerm) -> DefFunTerm:
        ref = RefDefFunTerm(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        args = self.elaborate_vars_or_pred_tmpls_or_fun_tmpls(node.args)
        varterm = self.elaborate_var_term(node.varterm)
        elaborated = DefFunTerm(node.name, ref, args, varterm, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_deffunstruct(self, node: ResolvedDefFunStruct) -> DefFunStruct:
        ref = RefDefFunStruct(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        params = self.elaborate_vars_or_struct_vars(node.params)
        ref_struct = RefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
        args = tuple(self.elaborate_var_term(arg) for arg in node.args)
        proof = self.elaborate_block(node.proof)
        elaborated = DefFunStruct(node.name, ref, params, ref_struct, type_args, args, proof)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_equality(self, node: ResolvedEquality) -> Equality:
        ref = RefEquality(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        elaborated = Equality(node.name, ref, node.tex)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_struct(self, node: ResolvedStruct) -> Declaration:
        ref = RefStruct(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        params = self.elaborate_vars_or_struct_vars(node.params)
        fields = self.elaborate_vars_or_struct_vars(node.fields)
        conditions: dict[RefStructCondition, Formula] = {}
        for k, v in node.conditions.items():
            ref_condition = RefStructCondition(k.name)
            self.add_node_to_token(ref_condition, k)
            conditions[ref_condition] = self.elaborate_formula(v)
        elaboated = Struct(node.name, ref, fields, Map(conditions), params)
        self.add_node_to_token(elaboated, node)
        return elaboated

    def elaborate_struct_predicate(self, node: ResolvedStructPred) -> StructPred:
        ref_struct = RefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        ref = RefStructPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        args = self.elaborate_vars(node.args)
        formula = self.elaborate_formula(node.formula)
        elaborated = StructPred(node.name, ref_struct, ref, args, formula)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_struct_constant(self, node: ResolvedStructCon) -> StructCon:
        ref_struct = RefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        ref = RefStructCon(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        ref_theorem = RefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        elaborated = StructCon(node.name, ref_struct, ref, ref_theorem)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_vars_or_struct_vars(self, nodes: tuple[ResolvedVar | ResolvedStructVar, ...]) -> tuple[Var | StructVar, ...]:
        fields: list[Var | StructVar] = []
        for node in nodes:
            if isinstance(node, ResolvedVar):
                field = self.elaborate_var(node)
            else:
                field = self.elaborate_struct_var(node)
            fields.append(field)
        return tuple(fields)

    def elaborate_invalid_declaration(self, node: ResolvedInvalidDeclaration) -> InvalidDeclaration:
        elaborated = InvalidDeclaration(node.name)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_block(self, node: tuple[ResolvedControl, ...]) -> tuple[Control, ...]:
        controls: list[Control] = []
        for control in node:
            controls.extend(self.elaborate_control(control))
        return tuple(controls)

    def elaborate_control(self, node: ResolvedControl) -> tuple[Control, ...]:
        try:
            if isinstance(node, ResolvedAny):
                return self.elaborate_any(node)
            elif isinstance(node, ResolvedAssume):
                return self.elaborate_assume(node)
            elif isinstance(node, ResolvedDivide):
                return self.elaborate_divide(node)
            elif isinstance(node, ResolvedSome):
                return self.elaborate_some(node)
            elif isinstance(node, ResolvedConstruct):
                return self.elaborate_construct(node)
            elif isinstance(node, ResolvedDeny):
                return self.elaborate_deny(node)
            elif isinstance(node, ResolvedContradict):
                return self.elaborate_contradict(node)
            elif isinstance(node, ResolvedExplode):
                return self.elaborate_explode(node)
            elif isinstance(node, ResolvedApply):
                return self.elaborate_apply(node)
            elif isinstance(node, ResolvedLift):
                return self.elaborate_lift(node)
            elif isinstance(node, ResolvedCharacterize):
                return self.elaborate_characterize(node)
            elif isinstance(node, ResolvedInvoke):
                return self.elaborate_invoke(node)
            elif isinstance(node, ResolvedExpand):
                return self.elaborate_expand(node)
            elif isinstance(node, ResolvedFold):
                return self.elaborate_fold(node)
            elif isinstance(node, ResolvedPad):
                return self.elaborate_pad(node)
            elif isinstance(node, ResolvedSplit):
                return self.elaborate_split(node)
            elif isinstance(node, ResolvedConnect):
                return self.elaborate_connect(node)
            elif isinstance(node, ResolvedSubstitute):
                return self.elaborate_substitute(node)
            elif isinstance(node, ResolvedShow):
                return self.elaborate_show(node)
            elif isinstance(node, ResolvedAssert):
                return self.elaborate_assert(node)
            elif isinstance(node, ResolvedInvalidControl):
                return self.elaborate_invalid_control(node)
            else:
                msg = f"Unsupported node {node}"
                raise ElaborateError(node, msg)
        except ElaborateError as e:
            self.add_lsp_error(self.get_node_token(e.node), e.msg)
            invalid = InvalidControl()
            self.add_node_to_token(invalid, node)
            return (invalid,)
        except (DeclLogicError, ContextError, LogicError) as e:
            self.add_lsp_error(self.get_node_token(node), e.msg)
            invalid = InvalidControl()
            self.add_node_to_token(invalid, node)
            return (invalid,)

    def elaborate_any(self, node: ResolvedAny) -> tuple[Control, ...]:
        items: list[Var | StructVar | PredTemplate | FunTemplate] = []
        for item in node.items:
            if isinstance(item, ResolvedVar):
                items.append(self.elaborate_var(item))
            elif isinstance(item, ResolvedStructVar):
                items.append(self.elaborate_struct_var(item))
            elif isinstance(item, ResolvedPredTemplate):
                items.append(self.elaborate_pred_tmpl(item))
            elif isinstance(item, ResolvedFunTemplate):
                items.append(self.elaborate_fun_tmpl(item))
            else:
                raise ElaborateError(node, f"Unexpected type {type(item)}")
        body = self.elaborate_block(node.body)
        control = Any(tuple(items), body)
        self.add_node_to_token(control, node)
        return (control,)

    def elaborate_assume(self, node: ResolvedAssume) -> tuple[Control, ...]:
        premise = self.elaborate_formula(node.premise)
        body = self.elaborate_block(node.body)
        elaborated = Assume(premise, body)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_divide(self, node: ResolvedDivide) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        if len(node.cases) < 2:
            msg = "At least two cases are required"
            raise ElaborateError(node, msg)
        cases = tuple(self.elaborate_case(case) for case in node.cases)
        elaborated = Divide(fact, cases)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_case(self, node: ResolvedCase) -> Case:
        premise = self.elaborate_formula(node.premise)
        body = self.elaborate_block(node.body)
        elaborated = Case(premise, body)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_some(self, node: ResolvedSome) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        items = self.elaborate_vars_or_none(node.items)
        body = self.elaborate_block(node.body)
        elaborated = Some(items, fact, body)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_construct(self, node: ResolvedConstruct) -> tuple[Control, ...]:
        item = self.elaborate_struct_var(node.item)
        args = tuple(self.elaborate_var_term(arg) for arg in node.args)
        body = self.elaborate_block(node.body)
        elaborated = Construct(item, args, body)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_deny(self, node: ResolvedDeny) -> tuple[Control, ...]:
        premise = self.elaborate_formula(node.premise)
        body = self.elaborate_block(node.body)
        elaborated = Deny(premise, body)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_contradict(self, node: ResolvedContradict) -> tuple[Control, ...]:
        contradiction = self.elaborate_formula(node.contradiction)
        elaborated = Contradict(contradiction)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_explode(self, node: ResolvedExplode) -> tuple[Control, ...]:
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Explode(conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_apply(self, node: ResolvedApply) -> tuple[Control, ...]:
        reference_or_formula = self.elaborate_reference_or_formula(node.fact)
        terms_or_none = [None if term is None else self.elaborate_term(term) for term in node.terms]
        apply = Apply(node.invoke, reference_or_formula, tuple(terms_or_none))
        self.add_node_to_token(apply, node)
        return (apply,)

    def elaborate_lift(self, node: ResolvedLift) -> tuple[Control, ...]:
        varterms: list[VarTerm | None] = []
        for term in node.varterms:
            if isinstance(term, ResolvedVarTerm):
                elaborated_term = self.elaborate_var_term(term)
                varterms.append(elaborated_term)
            elif term is None:
                varterms.append(term)
            else:
                raise ElaborateError(node, "Unexpected type")
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Lift(tuple(varterms), conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_characterize(self, node: ResolvedCharacterize) -> tuple[Control, ...]:
        varterm = self.elaborate_var_term(node.varterm)
        conclusion = self.elaborate_formula(node.conclusion)
        if not isinstance(conclusion, ExistsUniq):
            raise ElaborateError(node, "Unexpected type")
        elaborated = Characterize(varterm, conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_invoke(self, node: ResolvedInvoke) -> tuple[Control, ...]:
        fact = self.elaborate_formula(node.fact)
        if node.direction == "none":
            if not isinstance(fact, Implies):
                msg = f"Unexpected type {type(fact)}"
                raise ElaborateError(node, msg)
        else:
            if not isinstance(fact, Iff):
                msg = f"Unexpected type {type(fact)}"
                raise ElaborateError(node, msg)
        elaborated = Invoke(node.direction, fact)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_expand(self, node: ResolvedExpand) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        refs, indexes = self.elaborate_refs_indexes(node)
        elaborated = Expand(fact, refs, indexes)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_fold(self, node: ResolvedFold) -> tuple[Control, ...]:
        refs, indexes = self.elaborate_refs_indexes(node)
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Fold(refs, indexes, conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_refs_indexes(self, node: ResolvedExpand | ResolvedFold) -> tuple[tuple[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, ...], Map[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, tuple[int, ...]]]:
        elaborated_refs: list[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred] = []
        indexes: dict[RefDefConTerm | RefDefConStruct | RefDefFunTerm | RefDefFunStruct | RefDefPred, tuple[int, ...]] = {}
        for ref in node.refs:
            if self.decl.has_ast(DefConTerm, ref.name):
                elaborated_ref = RefDefConTerm(ref.name)
                self.add_node_to_token(elaborated_ref, ref)
                elaborated_refs.append(elaborated_ref)
                if ref in node.indexes:
                    indexes[elaborated_ref] = tuple(node.indexes[ref])
            elif self.decl.has_ast(DefConStruct, ref.name):
                def_con_struct = self.decl.get_ast(DefConStruct, ref.name)
                elaborated_ref = RefDefConStruct(ref.name, def_con_struct.ref_struct, def_con_struct.type_args)
                self.add_node_to_token(elaborated_ref, ref)
                elaborated_refs.append(elaborated_ref)
                if ref in node.indexes:
                    indexes[elaborated_ref] = tuple(node.indexes[ref])
            elif self.decl.has_ast(DefFunTerm, ref.name):
                elaborated_ref = RefDefFunTerm(ref.name)
                self.add_node_to_token(elaborated_ref, ref)
                elaborated_refs.append(elaborated_ref)
                if ref in node.indexes:
                    indexes[elaborated_ref] = tuple(node.indexes[ref])
            elif self.decl.has_ast(DefFunStruct, ref.name):
                elaborated_ref = RefDefFunStruct(ref.name)
                self.add_node_to_token(elaborated_ref, ref)
                elaborated_refs.append(elaborated_ref)
                if ref in node.indexes:
                    indexes[elaborated_ref] = tuple(node.indexes[ref])
            elif self.decl.has_ast(DefPred, ref.name):
                elaborated_ref = RefDefPred(ref.name)
                self.add_node_to_token(elaborated_ref, ref)
                elaborated_refs.append(elaborated_ref)
                if ref in node.indexes:
                    indexes[elaborated_ref] = tuple(node.indexes[ref])
            else:
                msg = f"Unexpected name {ref.name}"
                raise ElaborateError(node, msg)
        for k, v in node.indexes.items():
            if self.decl.has_ast(DefConTerm, k.name):
                indexes[RefDefConTerm(k.name)] = tuple(v)
            elif self.decl.has_ast(DefConStruct, k.name):
                def_con_struct = self.decl.get_ast(DefConStruct, k.name)
                indexes[RefDefConStruct(k.name, def_con_struct.ref_struct, def_con_struct.type_args)] = tuple(v)
            elif self.decl.has_ast(DefFunTerm, k.name):
                indexes[RefDefFunTerm(k.name)] = tuple(v)
            elif self.decl.has_ast(DefFunStruct, k.name):
                indexes[RefDefFunStruct(k.name)] = tuple(v)
            elif self.decl.has_ast(DefPred, k.name):
                indexes[RefDefPred(k.name)] = tuple(v)
            else:
                msg = f"Unexpected name {k.name}"
                raise ElaborateError(node, msg)
        return tuple(elaborated_refs), Map(indexes)

    def elaborate_pad(self, node: ResolvedPad) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Pad(fact, conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_split(self, node: ResolvedSplit) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        elaborated = Split(node.index, fact)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_connect(self, node: ResolvedConnect) -> tuple[Control, ...]:
        conclusion = self.elaborate_formula(node.conclusion)
        elaborated = Connect(conclusion)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_substitute(self, node: ResolvedSubstitute) -> tuple[Control, ...]:
        fact = self.elaborate_reference_or_formula(node.fact)
        env: dict[Term, Term] = {}
        indexes: dict[Term, tuple[int, ...]] = {}
        for k, v in node.env.items():
            new_k = self.elaborate_term(k)
            self.add_node_to_token(new_k, k)
            new_v = self.elaborate_term(v)
            self.add_node_to_token(new_v, v)
            env[new_k] = new_v
            if k in node.indexes:
                indexes[new_k] = tuple(node.indexes[k])
        elaborated = Substitute(fact, Map(env), Map(indexes))
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_show(self, node: ResolvedShow) -> tuple[Control, ...]:
        conclusion = self.elaborate_bot_or_formula(node.conclusion)
        body = self.elaborate_block(node.body)
        elaborated = Show(conclusion, body)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_assert(self, node: ResolvedAssert) -> tuple[Control, ...]:
        reference = self.elaborate_reference_or_formula(node.reference)
        elaborated = Assert(reference)
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_invalid_control(self, node: ResolvedInvalidControl) -> tuple[Control, ...]:
        elaborated = InvalidControl()
        self.add_node_to_token(elaborated, node)
        return (elaborated,)

    def elaborate_bot_or_formula(self, node: ResolvedBottom | ResolvedFormula) -> Bottom | Formula:
        if isinstance(node, ResolvedBottom):
            return Bottom()
        else:
            return self.elaborate_formula(node)

    def elaborate_reference_or_formula(self, node: ResolvedRefFact | ResolvedFormula) -> RefFact | Formula:
        if isinstance(node, ResolvedRefFact):
            if isinstance(node, ResolvedRefAxiom):
                elaborated = RefAxiom(node.name)
            elif isinstance(node, ResolvedRefTheorem):
                elaborated = RefTheorem(node.name)
            elif isinstance(node, ResolvedRefDefConExist):
                elaborated = RefDefConExist(node.name, self.elaborate_refdefcon(node.parent))
            elif isinstance(node, ResolvedRefDefConUniq):
                elaborated = RefDefConUniq(node.name, self.elaborate_refdefcon(node.parent))
            elif isinstance(node, ResolvedRefDefFunExist):
                elaborated = RefDefFunExist(node.name, self.elaborate_refdeffun(node.parent))
            elif isinstance(node, ResolvedRefDefFunUniq):
                elaborated = RefDefFunUniq(node.name, self.elaborate_refdeffun(node.parent))
            elif isinstance(node, ResolvedRefStructMemberCondition):
                parent = self.elaborate_var_term(node.parent)
                if not isinstance(parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
                    raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
                ref_cond = RefStructCondition(node.struct_condition.name)
                self.add_node_to_token(ref_cond, node.struct_condition)
                full_name = f"{self.get_struct_access_name(node.parent)}.{node.struct_condition.name}"
                elaborated = RefStructMemberCondition(full_name, parent, ref_cond)
            elif isinstance(node, ResolvedRefStructMemberConExist):
                if isinstance(node.parent.parent, ResolvedStructSelf):
                    raise ElaborateError(node.parent, "Unexpected StructSelf")
                parent = self.elaborate_var_term(node.parent)
                if not isinstance(parent, StructMemberCon):
                    raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
                full_name = f"{self.get_struct_access_name(node.parent.parent)}.{node.parent.struct_con.name}.existence"
                elaborated = RefStructMemberConExist(full_name, parent)
            elif isinstance(node, ResolvedRefStructMemberConUniq):
                if isinstance(node.parent.parent, ResolvedStructSelf):
                    raise ElaborateError(node.parent, "Unexpected StructSelf")
                parent = self.elaborate_var_term(node.parent)
                if not isinstance(parent, StructMemberCon):
                    raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
                full_name = f"{self.get_struct_access_name(node.parent.parent)}.{node.parent.struct_con.name}.uniqueness"
                elaborated = RefStructMemberConUniq(full_name, parent)
            else:
                raise ElaborateError(node, f"Unexpected type {type(node)}")
            self.add_node_to_token(elaborated, node)
            return elaborated
        else:
            return self.elaborate_formula(node)

    def elaborate_formula(self, node: ResolvedFormula) -> Formula:
        if isinstance(node, ResolvedAtomicFormula):
            return self.elaborate_atomic_formula(node)
        elif isinstance(node, ResolvedNot):
            elaborated = Not(self.elaborate_formula(node.body))
        elif isinstance(node, ResolvedAnd):
            elaborated = And(self.elaborate_formula(node.left), self.elaborate_formula(node.right))
        elif isinstance(node, ResolvedOr):
            elaborated = Or(self.elaborate_formula(node.left), self.elaborate_formula(node.right))
        elif isinstance(node, ResolvedImplies):
            elaborated = Implies(self.elaborate_formula(node.left), self.elaborate_formula(node.right))
        elif isinstance(node, ResolvedIff):
            elaborated = Iff(self.elaborate_formula(node.left), self.elaborate_formula(node.right))
        elif isinstance(node, ResolvedForall):
            body = self.elaborate_formula(node.body)
            if isinstance(node.var, ResolvedVar):
                var = self.elaborate_var(node.var)
                elaborated = Forall(var, body)
            elif isinstance(node.var, ResolvedStructVar):
                var = self.elaborate_struct_var(node.var)
                elaborated = Forall(var, body)
            elif isinstance(node.var, ResolvedPredTemplate):
                var = self.elaborate_pred_tmpl(node.var)
                elaborated = Forall(var, body)
            elif isinstance(node.var, ResolvedFunTemplate):
                var = self.elaborate_fun_tmpl(node.var)
                elaborated = Forall(var, body)
            else:
                msg = f"Unexpected var type: {type(node.var)}"
                raise ElaborateError(node.var, msg)
        elif isinstance(node, ResolvedExists):
            var = self.elaborate_var(node.var)
            body = self.elaborate_formula(node.body)
            elaborated = Exists(var, body)
        elif isinstance(node, ResolvedExistsUniq):
            var = self.elaborate_var(node.var)
            body = self.elaborate_formula(node.body)
            elaborated = ExistsUniq(var, body)
        else:
            msg = f"Unexpected node type: {type(node)}"
            raise ElaborateError(node, msg)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_atomic_formula(self, node: ResolvedAtomicFormula) -> Formula:
        pred = self.elaborate_pred_term(node.pred)
        args = [self.elaborate_term(arg) for arg in node.args]
        elaborated = AtomicFormula(pred, tuple(args))
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_term(self, node: ResolvedTerm) -> Term:
        if isinstance(node, ResolvedVarTerm):
            return self.elaborate_var_term(node)
        elif isinstance(node, ResolvedPredTerm):
            return self.elaborate_pred_term(node)
        elif isinstance(node, ResolvedFunTerm):
            return self.elaborate_fun_term(node)
        else:
            raise ElaborateError(node, f"Unexpected type {type(node)}")

    def elaborate_var_term(self, node: ResolvedVarTerm) -> VarTerm:
        if isinstance(node, ResolvedVar):
            elaborated = Var(node.name)
        elif isinstance(node, ResolvedRefDefCon):
            elaborated = RefDefCon(node.name)
        elif isinstance(node, ResolvedRefDefConTerm):
            elaborated = RefDefConTerm(node.name)
        elif isinstance(node, ResolvedRefDefConStruct):
            ref_struct = RefStruct(node.ref_struct.name)
            type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
            elaborated = RefDefConStruct(node.name, ref_struct, type_args)
        elif isinstance(node, ResolvedStructFunApp):
            fun = RefDefFunStruct(node.fun.name)
            self.add_node_to_token(fun, node.fun)
            args = tuple(self.elaborate_var_term(arg) for arg in node.args)
            ref_struct = RefStruct(node.ref_struct.name)
            type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
            elaborated = StructFunApp(fun, args, ref_struct, type_args)
        elif isinstance(node, ResolvedCompound):
            fun = self.elaborate_fun_term(node.fun)
            args = [self.elaborate_term(arg) for arg in node.args]
            elaborated = Compound(fun, tuple(args))
        elif isinstance(node, ResolvedStructVar):
            return self.elaborate_struct_var(node)
        elif isinstance(node, ResolvedStructMemberField):
            parent = self.elaborate_var_term(node.parent)
            if not isinstance(parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp)):
                raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
            ref_field = RefStructField(node.struct_field.name)
            ref_struct = None if node.ref_struct is None else RefStruct(node.ref_struct.name)
            type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
            elaborated = StructMemberField(parent, ref_field, ref_struct, type_args)
        elif isinstance(node, ResolvedStructSelf):
            return StructSelf(RefStruct(node.ref_struct.name))
        elif isinstance(node, ResolvedStructMemberCon):
            parent = self.elaborate_var_term(node.parent)
            if not isinstance(parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
            ref_con = RefStructCon(node.struct_con.name)
            self.add_node_to_token(ref_con, node.struct_con)
            elaborated = StructMemberCon(parent, ref_con)
        else:
            raise ElaborateError(node, f"Unexpected type {type(node)}")
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_struct_var(self, node: ResolvedStructVar) -> StructVar:
        ref_struct = RefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        type_args = tuple(self.elaborate_var_term(arg) for arg in node.type_args)
        elaborated = StructVar(node.name, ref_struct, type_args)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_refdefcon(self, node: ResolvedRefDefCon) -> RefDefCon:
        elaborated = RefDefCon(node.name)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def _get_resolved_term_name(self, node: ResolvedTerm) -> str:
        if isinstance(node, (ResolvedVar, ResolvedStructVar, ResolvedRefDefCon, ResolvedRefDefConTerm, ResolvedRefDefConStruct, ResolvedRefDefFun, ResolvedRefDefFunTerm, ResolvedRefDefFunStruct, ResolvedFunTemplate, ResolvedPredTemplate, ResolvedRefEquality, ResolvedRefPrimPred, ResolvedRefDefPred)):
            return node.name
        elif isinstance(node, ResolvedStructMemberField):
            return f"{self.get_struct_access_name(node.parent)}.{node.struct_field.name}"
        elif isinstance(node, ResolvedStructMemberCon):
            if isinstance(node.parent, ResolvedStructSelf):
                return node.struct_con.name
            return f"{self.get_struct_access_name(node.parent)}.{node.struct_con.name}"
        elif isinstance(node, ResolvedStructFunApp):
            args_str = ", ".join(self._get_resolved_term_name(a) for a in node.args)
            return f"{node.fun.name}({args_str})"
        elif isinstance(node, ResolvedCompound):
            args_str = ", ".join(self._get_resolved_term_name(a) for a in node.args)
            return f"{self._get_resolved_term_name(node.fun)}({args_str})"
        else:
            return str(node)

    def get_struct_access_name(self, node: ResolvedStructVar | ResolvedStructMemberField | ResolvedRefDefConStruct | ResolvedStructFunApp) -> str:
        if isinstance(node, (ResolvedStructVar, ResolvedRefDefConStruct)):
            return node.name
        elif isinstance(node, ResolvedStructFunApp):
            args_str = ", ".join(self._get_resolved_term_name(a) for a in node.args)
            return f"{node.fun.name}({args_str})"
        elif isinstance(node, ResolvedStructMemberField):
            parent_name = self.get_struct_access_name(node.parent)
            return f"{parent_name}.{node.struct_field.name}"
        else:
            raise ElaborateError(node, f"Unexpected type {type(node)}")

    def elaborate_pred_term(self, node: ResolvedPredTerm) -> PredTerm:
        if isinstance(node, ResolvedRefEquality):
            elaborated = RefEquality(node.name)
        elif isinstance(node, ResolvedRefPrimPred):
            elaborated = RefPrimPred(node.name)
        elif isinstance(node, ResolvedRefDefPred):
            elaborated = RefDefPred(node.name)
        elif isinstance(node, ResolvedPredTemplate):
            elaborated = PredTemplate(node.name, node.arity)
        elif isinstance(node, ResolvedPredLambda):
            args = self.elaborate_vars(node.args)
            body = self.elaborate_formula(node.body)
            elaborated = PredLambda(args, body)
        elif isinstance(node, ResolvedStructMemberPred):
            parent = self.elaborate_var_term(node.parent)
            if not isinstance(parent, (StructVar, StructMemberField, RefDefConStruct, StructFunApp, StructSelf)):
                raise ElaborateError(node.parent, f"Unexpected type {type(parent)}")
            ref_pred = RefStructPred(node.struct_pred.name)
            self.add_node_to_token(ref_pred, node.struct_pred)
            elaborated = StructMemberPred(parent, ref_pred)
        else:
            raise ElaborateError(node, f"Unexpected node type {type(node)}")
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_fun_term(self, node: ResolvedFunTerm) -> FunTerm:
        if isinstance(node, ResolvedRefDefFun):
            elaborated = RefDefFun(node.name)
        elif isinstance(node, ResolvedRefDefFunTerm):
            elaborated = RefDefFunTerm(node.name)
        elif isinstance(node, ResolvedRefDefFunStruct):
            elaborated = RefDefFunStruct(node.name)
        elif isinstance(node, ResolvedFunTemplate):
            elaborated = FunTemplate(node.name, node.arity)
        elif isinstance(node, ResolvedFunLambda):
            args = self.elaborate_vars(node.args)
            body = self.elaborate_var_term(node.body)
            elaborated = FunLambda(args, body)
        else:
            raise ElaborateError(node, f"Unexpected node type {type(node)}")
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_refdeffun(self, node: ResolvedRefDefFun) -> RefDefFun:
        elaborated = RefDefFun(node.name)
        self.add_node_to_token(elaborated, node)
        return elaborated

    def elaborate_vars_or_pred_tmpls_or_fun_tmpls(self, node: tuple[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate, ...]) -> tuple[Var | PredTemplate | FunTemplate, ...]:
        items: list[Var | PredTemplate | FunTemplate] = []
        for item in node:
            if isinstance(item, ResolvedVar):
                var = self.elaborate_var(item)
                items.append(var)
            elif isinstance(item, ResolvedPredTemplate):
                pred_tmpl = self.elaborate_pred_tmpl(item)
                items.append(pred_tmpl)
            elif isinstance(item, ResolvedFunTemplate):
                fun_tmpl = self.elaborate_fun_tmpl(item)
                items.append(fun_tmpl)
            else:
                raise ElaborateError(item, f"Unexpected type {type(item)}")
        return tuple(items)

    def elaborate_vars_or_none(self, node: tuple[ResolvedVar | None, ...]) -> tuple[Var | None, ...]:
        vars_or_none: list[Var | None] = []
        for item in node:
            if isinstance(item, ResolvedVar):
                vars_or_none.append(self.elaborate_var(item))
            else:
                vars_or_none.append(None)
        return tuple(vars_or_none)

    def elaborate_vars(self, node: tuple[ResolvedVar, ...]) -> tuple[Var, ...]:
        return tuple(self.elaborate_var(item) for item in node)

    def elaborate_var(self, node: ResolvedVar) -> Var:
        var = Var(node.name)
        self.add_node_to_token(var, node)
        return var

    def elaborate_pred_tmpl(self, node: ResolvedPredTemplate) -> PredTemplate:
        pred_tmpl = PredTemplate(node.name, node.arity)
        self.add_node_to_token(pred_tmpl, node)
        return pred_tmpl

    def elaborate_fun_tmpl(self, node: ResolvedFunTemplate) -> FunTemplate:
        fun_tmpl = FunTemplate(node.name, node.arity)
        self.add_node_to_token(fun_tmpl, node)
        return fun_tmpl
