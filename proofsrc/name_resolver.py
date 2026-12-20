from lsprotocol import types as lsp
from pygls import uris
from typing import Sequence
from immutables import Map
from ast_types import DeclarationContextNameSpace, LexedUnit, ContextError
from resolved_ast_types import ResolvedTerm, ResolvedFormula, ResolvedVarTerm, ResolvedVar, ResolvedRefDefCon, ResolvedRefDefConTerm, ResolvedRefDefConStruct, ResolvedFunTerm, ResolvedRefDefFun, ResolvedRefDefFunTerm, ResolvedRefDefFunStruct, ResolvedStructFunApp, ResolvedFunTemplate, ResolvedFunLambda, ResolvedCompound, ResolvedPredTerm, ResolvedRefEquality, ResolvedRefPrimPred, ResolvedRefDefPred, ResolvedPredTemplate, ResolvedPredLambda, ResolvedAtomicFormula, ResolvedNot, ResolvedAnd, ResolvedOr, ResolvedImplies, ResolvedIff, ResolvedForall, ResolvedExists, ResolvedExistsUniq, ResolvedBottom, ResolvedRefFact, ResolvedRefAxiom, ResolvedRefTheorem, ResolvedRefDefConExist, ResolvedRefDefConUniq, ResolvedRefDefFunExist, ResolvedRefDefFunUniq, ResolvedControl, ResolvedInvalidControl, ResolvedAssume, ResolvedAny, ResolvedCase, ResolvedDivide, ResolvedSome, ResolvedConstruct, ResolvedDeny, ResolvedContradict, ResolvedExplode, ResolvedApply, ResolvedLift, ResolvedCharacterize, ResolvedInvoke, ResolvedExpand, ResolvedFold, ResolvedPad, ResolvedSplit, ResolvedConnect, ResolvedSubstitute, ResolvedShow, ResolvedAssert, ResolvedDeclaration, ResolvedInvalidDeclaration, ResolvedPrimPred, ResolvedAxiom, ResolvedTheorem, ResolvedDefPred, ResolvedDefCon, ResolvedDefConTerm, ResolvedDefConStruct, ResolvedDefFun, ResolvedDefFunTerm, ResolvedDefFunStruct, ResolvedEquality, ResolvedInclude, ResolvedInvalidInclude, ResolvedRefStruct, ResolvedStructVar, ResolvedRefStructField, ResolvedStructMemberField, ResolvedRefStructCondition, ResolvedRefStructMemberCondition, ResolvedStruct, ResolvedFormulaContext, ResolvedControlContext, ResolvedContext, ResolvedStructPred, ResolvedRefStructPred, ResolvedStructMemberPred, ResolvedUnit, ResolvedStructCon, ResolvedRefStructCon, ResolvedStructMemberCon, ResolvedRefStructMemberConExist, ResolvedRefStructMemberConUniq, ResolvedStructSelf
from parsed_ast_types import ParsedExpr, ParsedIdent, ParsedIdentArgs, ParsedFunTemplate, ParsedFunLambda, ParsedPredTemplate, ParsedPredLambda, ParsedNot, ParsedAnd, ParsedOr, ParsedImplies, ParsedIff, ParsedForall, ParsedExists, ParsedExistsUniq, ParsedBottom, ParsedControl, ParsedInvalidControl, ParsedAny, ParsedAssume, ParsedDivide, ParsedSome, ParsedConstruct, ParsedDeny, ParsedContradict, ParsedCase, ParsedExplode, ParsedApply, ParsedLift, ParsedCharacterize, ParsedInvoke, ParsedExpand, ParsedFold, ParsedPad, ParsedSplit, ParsedConnect, ParsedSubstitute, ParsedShow, ParsedAssert, ParsedDeclaration, ParsedInvalidDeclaration, ParsedPrimPred, ParsedAxiom, ParsedTheorem, ParsedDefPred, ParsedDefCon, ParsedDefConTerm, ParsedDefConStruct, ParsedDefFun, ParsedDefFunTerm, ParsedDefFunStruct, ParsedEquality, ParsedInclude, ParsedInvalidInclude, ParsedUnit, ParsedStruct, ParsedTypedIdent, ParsedAccess, ParsedStructPred, ParsedCall, ParsedStructCon, ParsedExistence, ParsedUniqueness
from lexer import Token

class ResolveError(Exception):
    def __init__(self, node: ParsedDeclaration | ParsedControl | ParsedExpr, msg: str) -> None:
        self.node = node
        self.msg = msg

def strip_forall_vars(e: ResolvedFormula, node: ParsedIdent) -> tuple[list[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate], ResolvedFormula]:
    vars_: list[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate] = []
    body = e
    while isinstance(body, ResolvedForall):
        if isinstance(body.var, ResolvedStructVar):
            raise ResolveError(node, f"Unexpected type {type(body.var)}")
        vars_.append(body.var)
        body = body.body
    return vars_, body

class NameResolver:
    def __init__(self, lexed_unit: LexedUnit, parsed_unit: ParsedUnit, decl: DeclarationContextNameSpace) -> None:
        self.lexed_unit = lexed_unit
        self.parsed_unit = parsed_unit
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
            source="Resolver",
            severity=lsp.DiagnosticSeverity.Error
        )
        self.diagnostics.append(diag)

    def get_node_token(self, node: ParsedDeclaration | ParsedControl | ParsedExpr) -> Token:
        return self.parsed_unit.node_to_token[id(node)][0]

    def add_node_to_token(self, node: ResolvedInclude | ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact | ResolvedRefStruct | ResolvedRefStructField | ResolvedRefStructCondition | ResolvedStructVar | ResolvedRefStructPred | ResolvedRefStructCon, parsed: ParsedDeclaration | ParsedControl | ParsedExpr) -> None:
        self.resolved_node_to_token[id(node)] = self.parsed_unit.node_to_token[id(parsed)]
        self.resolved_nodes.append(node)
        if isinstance(node, (ResolvedRefFact, ResolvedRefEquality, ResolvedRefPrimPred, ResolvedRefDefPred, ResolvedRefDefCon, ResolvedRefDefConTerm, ResolvedRefDefConStruct, ResolvedRefDefFun, ResolvedRefDefFunTerm, ResolvedRefDefFunStruct, ResolvedRefStruct, ResolvedRefStructField, ResolvedRefStructCondition)):
            self.add_decl_ref(node.name, self.resolved_node_to_token[id(node)][0])

    def add_decl_ref(self, name: str, token: Token) -> None:
        if name not in self.resolved_decl_refs:
            self.resolved_decl_refs[name] = []
        self.resolved_decl_refs[name].append(token)

    def add_ctrl_defs_refs(self, def_node: ResolvedTerm | ResolvedStructVar | ResolvedRefStructCondition | ResolvedStructPred | ResolvedRefStructPred | ResolvedRefStructCon, ref_node: ResolvedTerm | ResolvedStructVar | ResolvedRefStructField | ResolvedRefStructCondition | ResolvedRefStructPred | ResolvedRefStructCon, unit_name: str | None = None) -> None:
        if unit_name is None:
            if isinstance(self.parsed_unit.ast, ParsedDeclaration):
                unit_name = self.parsed_unit.ast.name
            else:
                unit_name = ""
        self.resolved_ctrl_defs[id(ref_node)] = (unit_name, id(def_node))
        if id(def_node) not in self.resolved_ctrl_refs:
            self.resolved_ctrl_refs[id(def_node)] = []
        self.resolved_ctrl_refs[id(def_node)].append(id(ref_node))

    def build_token_to_node(self) -> tuple[dict[Token, ResolvedInclude | ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact | ResolvedRefStruct | ResolvedRefStructField | ResolvedRefStructCondition | ResolvedStructVar | ResolvedRefStructPred | ResolvedRefStructCon], dict[Token, ResolvedControl]]:
        resolved_token_to_node: dict[Token, ResolvedInclude | ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact | ResolvedRefStruct | ResolvedRefStructField | ResolvedRefStructCondition | ResolvedStructVar | ResolvedRefStructPred | ResolvedRefStructCon] = {}
        resolved_token_to_control: dict[Token, ResolvedControl] = {}
        for node in reversed(self.resolved_nodes):
            start_token, end_token = self.resolved_node_to_token[id(node)]
            start = self.lexed_unit.token_to_index[start_token]
            end = self.lexed_unit.token_to_index[end_token]
            for index in range(start, end + 1):
                resolved_token_to_node[self.lexed_unit.tokens[index]] = node
        for node in reversed(self.resolved_nodes):
            if isinstance(node, ResolvedControl):
                start_token, end_token = self.resolved_node_to_token[id(node)]
                start = self.lexed_unit.token_to_index[start_token]
                end = self.lexed_unit.token_to_index[end_token]
                for index in range(start, end + 1):
                    resolved_token_to_control[self.lexed_unit.tokens[index]] = node
        return resolved_token_to_node, resolved_token_to_control

    def resolve_unit(self) -> ResolvedUnit:
        self.resolved_node_to_token: dict[int, tuple[Token, Token]] = {}
        self.resolved_nodes: list[ResolvedInclude | ResolvedDeclaration | ResolvedControl | ResolvedFormula | ResolvedTerm | ResolvedRefFact | ResolvedRefStruct | ResolvedRefStructField | ResolvedRefStructCondition | ResolvedStructVar | ResolvedRefStructPred | ResolvedRefStructCon] = []
        self.resolved_decl_refs: dict[str, list[Token]] = {}
        self.resolved_ctrl_defs: dict[int, tuple[str, int]] = {}
        self.resolved_ctrl_refs: dict[int, list[int]] = {}
        self.diagnostics: list[lsp.Diagnostic] = []
        if isinstance(self.parsed_unit.ast, ParsedInclude):
            resolved_ast = self.resolve_include(self.parsed_unit.ast)
        else:
            resolved_ast = self.resolve_declaration(self.parsed_unit.ast)
        resolved_token_to_node, resolved_token_to_control = self.build_token_to_node()
        return ResolvedUnit(resolved_ast, Map(self.resolved_node_to_token), tuple(self.resolved_nodes), Map(resolved_token_to_node), Map(resolved_token_to_control), Map({k: tuple(v) for k, v in self.resolved_decl_refs.items()}), Map(self.resolved_ctrl_defs), Map({k: tuple(v) for k, v in self.resolved_ctrl_refs.items()}), tuple(self.diagnostics))

    def resolve_include(self, node: ParsedInclude) -> ResolvedInclude:
        if isinstance(node, ParsedInvalidInclude):
            return ResolvedInvalidInclude(node.file, node.token)
        else:
            return ResolvedInclude(node.file, node.token)

    def resolve_declaration(self, node: ParsedDeclaration) -> ResolvedDeclaration:
        try:
            if isinstance(node, ParsedPrimPred):
                return self.resolve_primpred(node)
            elif isinstance(node, ParsedAxiom):
                return self.resolve_axiom(node)
            elif isinstance(node, ParsedTheorem):
                return self.resolve_theorem(node)
            elif isinstance(node, ParsedDefPred):
                return self.resolve_defpred(node)
            elif isinstance(node, ParsedDefCon):
                return self.resolve_defcon(node)
            elif isinstance(node, ParsedDefConTerm):
                return self.resolve_defconterm(node)
            elif isinstance(node, ParsedDefConStruct):
                return self.resolve_defconstruct(node)
            elif isinstance(node, ParsedDefFun):
                return self.resolve_deffun(node)
            elif isinstance(node, ParsedDefFunTerm):
                return self.resolve_deffunterm(node)
            elif isinstance(node, ParsedDefFunStruct):
                return self.resolve_deffunstruct(node)
            elif isinstance(node, ParsedEquality):
                return self.resolve_equality(node)
            elif isinstance(node, ParsedStruct):
                return self.resolve_struct(node)
            elif isinstance(node, ParsedStructPred):
                return self.resolve_struct_predicate(node)
            elif isinstance(node, ParsedStructCon):
                return self.resolve_struct_constant(node)
            elif isinstance(node, ParsedInvalidDeclaration):
                return self.resolve_invalid_declaration(node)
            else:
                msg = f"Unsupported node {node}"
                raise ResolveError(node, msg)
        except ResolveError as e:
            self.add_lsp_error(self.get_node_token(e.node), e.msg)
            resolved = ResolvedInvalidDeclaration(node.name)
            self.add_node_to_token(resolved, node)
            return resolved
        except ContextError as e:
            self.add_lsp_error(self.get_node_token(node), e.msg)
            invalid = ResolvedInvalidDeclaration(node.name)
            self.add_node_to_token(invalid, node)
            return invalid

    def resolve_primpred(self, node: ParsedPrimPred) -> ResolvedPrimPred:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefPrimPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        tex = self.create_or_check_tex(node.tex, node.name, node.arity, node)
        resolved = ResolvedPrimPred(node.name, ref, node.arity, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_axiom(self, node: ParsedAxiom) -> ResolvedAxiom:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefAxiom(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        conclusion = self.resolve_formula(node.conclusion, ResolvedContext.init())
        resolved = ResolvedAxiom(node.name, ref, conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_theorem(self, node: ParsedTheorem) -> ResolvedTheorem:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefTheorem(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        conclusion = self.resolve_formula(node.conclusion, ResolvedContext.init())
        proof = self.resolve_block(node.proof, ResolvedContext.init())
        resolved = ResolvedTheorem(node.name, ref, conclusion, proof)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_defpred(self, node: ParsedDefPred) -> ResolvedDefPred:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefDefPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        context = ResolvedContext.init()
        args = self.resolve_vars_or_pred_tmpls_or_fun_tmpls(node.args, context.ctrl)
        local_ctx = context.add_ctrl(args)
        formula = self.resolve_formula(node.formula, local_ctx)
        tex = self.create_or_check_tex(node.tex, node.name, len(node.args), node)
        resolved = ResolvedDefPred(node.name, ref, args, formula, node.autoexpand, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_defcon(self, node: ParsedDefCon) -> ResolvedDefCon:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefDefCon(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        if not self.decl.has_resolved_ast(ResolvedTheorem, node.ref_theorem.name):
            raise ResolveError(node, f"{node.ref_theorem.name} is unknown")
        ref_theorem = ResolvedRefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        tex = self.create_or_check_tex(node.tex, node.name, 0, node)
        resolved = ResolvedDefCon(node.name, ref, ref_theorem, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_defconterm(self, node: ParsedDefConTerm) -> ResolvedDefConTerm:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefDefConTerm(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        context = ResolvedContext.init()
        varterm = self.resolve_term(node.varterm, context)
        if not isinstance(varterm, ResolvedVarTerm):
            raise ResolveError(node, "Unexpected type")
        tex = self.create_or_check_tex(node.tex, node.name, 0, node)
        resolved = ResolvedDefConTerm(node.name, ref, varterm, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_defconstruct(self, node: ParsedDefConStruct) -> ResolvedDefConStruct:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        if not self.decl.has_resolved_ast(ResolvedStruct, node.ref_struct.name):
            raise ResolveError(node.ref_struct, f"{node.ref_struct.name} is unknown")
        def_struct = self.decl.get_resolved_ast(ResolvedStruct, node.ref_struct.name)
        if len(node.type_args) != len(def_struct.params):
            raise ResolveError(node, f"{node.ref_struct.name} expects {len(def_struct.params)} type argument(s), got {len(node.type_args)}")
        context = ResolvedContext.init()
        resolved_type_args: list[ResolvedVarTerm] = []
        for param, arg in zip(def_struct.params, node.type_args):
            resolved_arg = self.resolve_term(arg, context)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for parameter {param.name}, got {type(resolved_arg)}")
            if isinstance(param, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}")
                if arg_ref_struct != param.ref_struct:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for parameter {param.name}")
            resolved_type_args.append(resolved_arg)
        if len(node.args) != len(def_struct.fields):
            raise ResolveError(node, f"{node.ref_struct.name} expects {len(def_struct.fields)} field argument(s), got {len(node.args)}")
        resolved_args: list[ResolvedVarTerm] = []
        for field, arg in zip(def_struct.fields, node.args):
            resolved_arg = self.resolve_term(arg, context)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for field {field.name}, got {type(resolved_arg)}")
            if isinstance(field, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}")
                if arg_ref_struct != field.ref_struct:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for field {field.name}")
            resolved_args.append(resolved_arg)
        ref_struct = ResolvedRefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        ref = ResolvedRefDefConStruct(node.ref.name, ref_struct, tuple(resolved_type_args))
        self.add_node_to_token(ref, node.ref)
        proof = self.resolve_block(node.proof, ResolvedContext.init())
        resolved = ResolvedDefConStruct(node.name, ref, ref_struct, tuple(resolved_type_args), tuple(resolved_args), proof)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_deffun(self, node: ParsedDefFun) -> ResolvedDefFun:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefDefFun(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        if not self.decl.has_resolved_ast(ResolvedTheorem, node.ref_theorem.name):
            raise ResolveError(node, f"{node.ref_theorem.name} is unknown")
        ref_theorem = ResolvedRefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        vars_, _ = strip_forall_vars(self.decl.get_resolved_ast(ResolvedTheorem, node.ref_theorem.name).conclusion, node.ref)
        tex = self.create_or_check_tex(node.tex, node.name, len(vars_), node)
        resolved = ResolvedDefFun(node.name, ref, ref_theorem, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_deffunterm(self, node: ParsedDefFunTerm) -> ResolvedDefFunTerm:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefDefFunTerm(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        context = ResolvedContext.init()
        args = self.resolve_vars_or_pred_tmpls_or_fun_tmpls(node.args, context.ctrl)
        local_ctx = context.add_ctrl(args)
        varterm = self.resolve_term(node.varterm, local_ctx)
        if not isinstance(varterm, ResolvedVarTerm):
            raise ResolveError(node, "Unexpected type")
        tex = self.create_or_check_tex(node.tex, node.name, len(args), node)
        resolved = ResolvedDefFunTerm(node.name, ref, args, varterm, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_deffunstruct(self, node: ParsedDefFunStruct) -> ResolvedDefFunStruct:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        if not self.decl.has_resolved_ast(ResolvedStruct, node.ref_struct.name):
            raise ResolveError(node.ref_struct, f"{node.ref_struct.name} is unknown")
        def_struct = self.decl.get_resolved_ast(ResolvedStruct, node.ref_struct.name)
        params: list[ResolvedVar | ResolvedStructVar] = []
        local_ctx = ResolvedContext.init()
        for p in node.params:
            if isinstance(p, ParsedIdent):
                var = self.resolve_var(p, local_ctx.ctrl)
                params.append(var)
                local_ctx = local_ctx.add_ctrl((var,))
            else:
                struct_var = self.resolve_struct_var(p, local_ctx, local_ctx.ctrl)
                params.append(struct_var)
                local_ctx = local_ctx.add_ctrl((struct_var,))
        if len(node.type_args) != len(def_struct.params):
            raise ResolveError(node, f"{node.ref_struct.name} expects {len(def_struct.params)} type argument(s), got {len(node.type_args)}")
        resolved_type_args: list[ResolvedVarTerm] = []
        for param, arg in zip(def_struct.params, node.type_args):
            resolved_arg = self.resolve_term(arg, local_ctx)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for parameter {param.name}, got {type(resolved_arg)}")
            if isinstance(param, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}")
                if arg_ref_struct != param.ref_struct:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for parameter {param.name}")
            resolved_type_args.append(resolved_arg)
        if len(node.args) != len(def_struct.fields):
            raise ResolveError(node, f"{node.ref_struct.name} expects {len(def_struct.fields)} field argument(s), got {len(node.args)}")
        resolved_args: list[ResolvedVarTerm] = []
        for field, arg in zip(def_struct.fields, node.args):
            resolved_arg = self.resolve_term(arg, local_ctx)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for field {field.name}, got {type(resolved_arg)}")
            if isinstance(field, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}")
                if arg_ref_struct != field.ref_struct:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for field {field.name}")
            resolved_args.append(resolved_arg)
        ref_struct = ResolvedRefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        ref = ResolvedRefDefFunStruct(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        proof = self.resolve_block(node.proof, local_ctx)
        resolved = ResolvedDefFunStruct(node.name, ref, tuple(params), ref_struct, tuple(resolved_type_args), tuple(resolved_args), proof)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_equality(self, node: ParsedEquality) -> ResolvedEquality:
        if self.decl.get_resolved_equality() is not None:
            raise ResolveError(node, "equality is already declared")
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefEquality(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        tex = self.create_or_check_tex(node.tex, node.name, 2, node)
        resolved = ResolvedEquality(node.name, ref, tex)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_struct(self, node: ParsedStruct) -> ResolvedStruct:
        if node.ref.name in self.decl.get_used_names():
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefStruct(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        params: list[ResolvedVar | ResolvedStructVar] = []
        local_ctx = ResolvedContext.init()
        for p in node.params:
            if isinstance(p, ParsedIdent):
                var = self.resolve_var(p, local_ctx.ctrl)
                params.append(var)
                local_ctx = local_ctx.add_ctrl((var,))
            else:
                struct_var = self.resolve_struct_var(p, local_ctx, local_ctx.ctrl)
                params.append(struct_var)
                local_ctx = local_ctx.add_ctrl((struct_var,))
        symbols: list[ResolvedVar | ResolvedStructVar] = []
        for v in node.vars:
            if isinstance(v, ParsedIdent):
                var = self.resolve_var(v, local_ctx.ctrl)
                symbols.append(var)
                local_ctx = local_ctx.add_ctrl((var,))
            else:
                struct_var = self.resolve_struct_var(v, local_ctx, local_ctx.ctrl)
                symbols.append(struct_var)
                local_ctx = local_ctx.add_ctrl((struct_var,))
        formulas: dict[ResolvedRefStructCondition, ResolvedFormula] = {}
        for k, v in node.formulas.items():
            ref_formula = ResolvedRefStructCondition(k.name)
            self.add_node_to_token(ref_formula, k)
            self.add_ctrl_defs_refs(ref_formula, ref_formula)
            formulas[ref_formula] = self.resolve_formula(v, local_ctx)
        resolved = ResolvedStruct(node.name, ref, tuple(symbols), Map(formulas), tuple(params))
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_struct_predicate(self, node: ParsedStructPred) -> ResolvedStructPred:
        if not self.decl.has_resolved_ast(ResolvedStruct, node.ref_struct.name):
            raise ResolveError(node.ref_struct, f"{node.ref_struct.name} is unknown")
        ref_struct = ResolvedRefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        struct = self.decl.get_resolved_ast(ResolvedStruct, node.ref_struct.name)
        param_names = [param.name for param in struct.params]
        field_names = [field.name for field in struct.fields]
        condition_names = [condition.name for condition in struct.conditions]
        predicate_names = [name[len(node.ref_struct.name) + 1:] for name in self.decl.get_used_names() if name.startswith(node.ref_struct.name + ".")]
        if node.ref.name in param_names + field_names + condition_names + predicate_names:
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefStructPred(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        self.add_ctrl_defs_refs(ref, ref)
        context = ResolvedContext.init()
        context = context.add_ref_struct(ref_struct)
        args = self.resolve_vars(node.args, context.ctrl)
        local_ctx = context.add_ctrl(args)
        formula = self.resolve_formula(node.formula, local_ctx)
        resolved = ResolvedStructPred(node.name, ref_struct, ref, args, formula)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_struct_constant(self, node: ParsedStructCon) -> ResolvedStructCon:
        if not self.decl.has_resolved_ast(ResolvedStruct, node.ref_struct.name):
            raise ResolveError(node.ref_struct, f"{node.ref_struct.name} is unknown")
        ref_struct = ResolvedRefStruct(node.ref_struct.name)
        self.add_node_to_token(ref_struct, node.ref_struct)
        struct = self.decl.get_resolved_ast(ResolvedStruct, node.ref_struct.name)
        param_names = [param.name for param in struct.params]
        field_names = [field.name for field in struct.fields]
        condition_names = [condition.name for condition in struct.conditions]
        predicate_names = [name[len(node.ref_struct.name) + 1:] for name in self.decl.get_used_names() if name.startswith(node.ref_struct.name + ".")]
        if node.ref.name in param_names + field_names + condition_names + predicate_names:
            raise ResolveError(node.ref, f"{node.ref.name} is already used")
        ref = ResolvedRefStructCon(node.ref.name)
        self.add_node_to_token(ref, node.ref)
        self.add_ctrl_defs_refs(ref, ref)
        if not self.decl.has_resolved_ast(ResolvedTheorem, node.ref_theorem.name):
            raise ResolveError(node, f"{node.ref_theorem.name} is unknown")
        ref_theorem = ResolvedRefTheorem(node.ref_theorem.name)
        self.add_node_to_token(ref_theorem, node.ref_theorem)
        resolved = ResolvedStructCon(node.name, ref_struct, ref, ref_theorem)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_invalid_declaration(self, node: ParsedInvalidDeclaration) -> ResolvedInvalidDeclaration:
        resolved = ResolvedInvalidDeclaration(node.name)
        self.add_node_to_token(resolved, node)
        return resolved

    def create_or_check_tex(self, tex: tuple[str, ...], name: str, arity: int, node: ParsedPrimPred | ParsedDefPred | ParsedDefCon | ParsedDefConTerm | ParsedDefFun | ParsedDefFunTerm | ParsedEquality) -> tuple[str, ...]:
        if len(tex) == 0:
            return self.create_tex(name, arity)
        elif len(tex) == arity + 1:
            return tuple(tex)
        else:
            raise ResolveError(node, f"arity of {name} is {arity}, but length of tex is {len(tex)}")

    def create_tex(self, name: str, arity: int) -> tuple[str, ...]:
        if arity == 0:
            tex = [f"\\mathrm{{{name}}}"]
        else:
            tex = [f"\\mathrm{{{name}}}("]
            tex.extend(["," for _ in range(arity - 1)])
            tex.append(")")
        return tuple(tex)

    def resolve_block(self, node: tuple[ParsedControl, ...], context: ResolvedContext) -> tuple[ResolvedControl, ...]:
        return tuple(self.resolve_control(control, context) for control in node)

    def resolve_control(self, node: ParsedControl, context: ResolvedContext) -> ResolvedControl:
        try:
            if isinstance(node, ParsedAny):
                return self.resolve_any(node, context)
            elif isinstance(node, ParsedAssume):
                return self.resolve_assume(node, context)
            elif isinstance(node, ParsedDivide):
                return self.resolve_divide(node, context)
            elif isinstance(node, ParsedSome):
                return self.resolve_some(node, context)
            elif isinstance(node, ParsedConstruct):
                return self.resolve_construct(node, context)
            elif isinstance(node, ParsedDeny):
                return self.resolve_deny(node, context)
            elif isinstance(node, ParsedCase):
                return self.resolve_case(node, context)
            elif isinstance(node, ParsedContradict):
                return self.resolve_contradict(node, context)
            elif isinstance(node, ParsedExplode):
                return self.resolve_explode(node, context)
            elif isinstance(node, ParsedApply):
                return self.resolve_apply(node, context)
            elif isinstance(node, ParsedLift):
                return self.resolve_lift(node, context)
            elif isinstance(node, ParsedCharacterize):
                return self.resolve_characterize(node, context)
            elif isinstance(node, ParsedInvoke):
                return self.resolve_invoke(node, context)
            elif isinstance(node, ParsedExpand):
                return self.resolve_expand(node, context)
            elif isinstance(node, ParsedFold):
                return self.resolve_fold(node, context)
            elif isinstance(node, ParsedPad):
                return self.resolve_pad(node, context)
            elif isinstance(node, ParsedSplit):
                return self.resolve_split(node, context)
            elif isinstance(node, ParsedConnect):
                return self.resolve_connect(node, context)
            elif isinstance(node, ParsedSubstitute):
                return self.resolve_substitute(node, context)
            elif isinstance(node, ParsedShow):
                return self.resolve_show(node, context)
            elif isinstance(node, ParsedAssert):
                return self.resolve_assert(node, context)
            elif isinstance(node, ParsedInvalidControl):
                return self.resolve_invalid_control(node, context)
            else:
                msg = f"Unsupported node {node}"
                raise ResolveError(node, msg)
        except ResolveError as e:
            self.add_lsp_error(self.get_node_token(e.node), e.msg)
            invalid = ResolvedInvalidControl()
            self.add_node_to_token(invalid, node)
            return invalid
        except ContextError as e:
            self.add_lsp_error(self.get_node_token(node), e.msg)
            invalid = ResolvedInvalidControl()
            self.add_node_to_token(invalid, node)
            return invalid

    def resolve_any(self, node: ParsedAny, context: ResolvedContext) -> ResolvedAny:
        items = self.resolve_vars_or_struct_vars_or_pred_tmpls_or_fun_tmpls(node.items, context)
        local_ctx = context.add_ctrl(items)
        body = self.resolve_block(node.body, local_ctx)
        resolved = ResolvedAny(items, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_assume(self, node: ParsedAssume, context: ResolvedContext) -> ResolvedAssume:
        premise = self.resolve_formula(node.premise, context)
        body = self.resolve_block(node.body, context)
        resolved = ResolvedAssume(premise, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_divide(self, node: ParsedDivide, context: ResolvedContext) -> ResolvedDivide:
        fact = self.resolve_reference_or_formula(node.fact, context)
        if len(node.cases) < 2:
            msg = "At least two cases are required"
            raise ResolveError(node, msg)
        cases = tuple(self.resolve_case(case, context) for case in node.cases)
        resolved = ResolvedDivide(fact, cases)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_case(self, node: ParsedCase, context: ResolvedContext) -> ResolvedCase:
        premise = self.resolve_formula(node.premise, context)
        body = self.resolve_block(node.body, context)
        resolved = ResolvedCase(premise, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_some(self, node: ParsedSome, context: ResolvedContext) -> ResolvedSome:
        fact = self.resolve_reference_or_formula(node.fact, context)
        items, local_vars = self.resolve_vars_or_none(node.items, context.ctrl)
        local_ctx = context.add_ctrl(local_vars)
        body = self.resolve_block(node.body, local_ctx)
        resolved = ResolvedSome(items, fact, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_construct(self, node: ParsedConstruct, context: ResolvedContext) -> ResolvedConstruct:
        item = self.resolve_struct_var(node.item, context, context.ctrl)
        def_struct = self.decl.get_resolved_ast(ResolvedStruct, item.ref_struct.name)
        if len(node.args) != len(def_struct.fields):
            raise ResolveError(node, f"{item.ref_struct.name} expects {len(def_struct.fields)} field argument(s), got {len(node.args)}")
        resolved_args: list[ResolvedVarTerm] = []
        for field, arg in zip(def_struct.fields, node.args):
            resolved_arg = self.resolve_term(arg, context)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for field {field.name}, got {type(resolved_arg)}")
            if isinstance(field, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}")
                if arg_ref_struct != field.ref_struct:
                    raise ResolveError(arg, f"Struct {field.ref_struct.name} is expected for field {field.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for field {field.name}")
            resolved_args.append(resolved_arg)
        local_ctx = context.add_ctrl((item,))
        body = self.resolve_block(node.body, local_ctx)
        resolved = ResolvedConstruct(item, tuple(resolved_args), body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_deny(self, node: ParsedDeny, context: ResolvedContext) -> ResolvedDeny:
        premise = self.resolve_formula(node.premise, context)
        body = self.resolve_block(node.body, context)
        resolved = ResolvedDeny(premise, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_contradict(self, node: ParsedContradict, context: ResolvedContext) -> ResolvedContradict:
        contradiction = self.resolve_formula(node.contradiction, context)
        resolved = ResolvedContradict(contradiction)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_explode(self, node: ParsedExplode, context: ResolvedContext) -> ResolvedExplode:
        conclusion = self.resolve_formula(node.conclusion, context)
        resolved = ResolvedExplode(conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_apply(self, node: ParsedApply, context: ResolvedContext) -> ResolvedApply:
        fact = self.resolve_reference_or_formula(node.fact, context)
        terms = tuple(self.resolve_term(term, context) if isinstance(term, ParsedExpr) else None for term in node.terms)
        resolved = ResolvedApply(node.invoke, fact, terms)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_lift(self, node: ParsedLift, context: ResolvedContext) -> ResolvedLift:
        varterms: list[ResolvedVarTerm | None] = []
        for term in node.varterms:
            if isinstance(term, ParsedExpr):
                resolved_term = self.resolve_term(term, context)
                if not isinstance(resolved_term, ResolvedVarTerm):
                    raise ResolveError(node, "Unexpected type")
                varterms.append(resolved_term)
            elif term is None:
                varterms.append(term)
            else:
                raise ResolveError(node, "Unexpected type")
        conclusion = self.resolve_formula(node.conclusion, context)
        resolved = ResolvedLift(tuple(varterms), conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_characterize(self, node: ParsedCharacterize, context: ResolvedContext) -> ResolvedCharacterize:
        if not isinstance(node.varterm, ParsedExpr):
            raise ResolveError(node, "Unexpected type")
        varterm = self.resolve_term(node.varterm, context)
        if not isinstance(varterm, ResolvedVarTerm):
            raise ResolveError(node, "Unexpected type")
        conclusion = self.resolve_formula(node.conclusion, context)
        if not isinstance(conclusion, ResolvedExistsUniq):
            raise ResolveError(node, "Unexpected type")
        resolved = ResolvedCharacterize(varterm, conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_invoke(self, node: ParsedInvoke, context: ResolvedContext) -> ResolvedInvoke:
        fact = self.resolve_formula(node.fact, context)
        if node.direction == "none":
            if not isinstance(fact, ResolvedImplies):
                msg = f"Unexpected type {type(fact)}"
                raise ResolveError(node, msg)
        else:
            if not isinstance(fact, ResolvedIff):
                msg = f"Unexpected type {type(fact)}"
                raise ResolveError(node, msg)
        resolved = ResolvedInvoke(node.direction, fact)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_expand(self, node: ParsedExpand, context: ResolvedContext) -> ResolvedExpand:
        fact = self.resolve_reference_or_formula(node.fact, context)
        refs, indexes = self.resolve_refs_indexes(node, context)
        resolved = ResolvedExpand(fact, refs, indexes)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_fold(self, node: ParsedFold, context: ResolvedContext) -> ResolvedFold:
        refs, indexes = self.resolve_refs_indexes(node, context)
        conclusion = self.resolve_formula(node.conclusion, context)
        resolved = ResolvedFold(refs, indexes, conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_refs_indexes(self, node: ParsedExpand | ParsedFold, context: ResolvedContext) -> tuple[tuple[ResolvedRefDefConTerm | ResolvedRefDefConStruct | ResolvedRefDefFunTerm | ResolvedRefDefFunStruct | ResolvedRefDefPred, ...], Map[ResolvedRefDefConTerm | ResolvedRefDefConStruct | ResolvedRefDefFunTerm | ResolvedRefDefFunStruct | ResolvedRefDefPred, tuple[int, ...]]]:
        resolved_refs: list[ResolvedRefDefConTerm | ResolvedRefDefConStruct | ResolvedRefDefFunTerm | ResolvedRefDefFunStruct | ResolvedRefDefPred] = []
        indexes: dict[ResolvedRefDefConTerm | ResolvedRefDefConStruct | ResolvedRefDefFunTerm | ResolvedRefDefFunStruct | ResolvedRefDefPred, tuple[int, ...]] = {}
        for ref in node.refs:
            if self.decl.has_resolved_ast(ResolvedDefConTerm, ref.name):
                resolved_ref = ResolvedRefDefConTerm(ref.name)
                self.add_node_to_token(resolved_ref, ref)
                resolved_refs.append(resolved_ref)
                if ref in node.indexes:
                    indexes[resolved_ref] = node.indexes[ref]
            elif self.decl.has_resolved_ast(ResolvedDefConStruct, ref.name):
                def_con_struct = self.decl.get_resolved_ast(ResolvedDefConStruct, ref.name)
                resolved_ref = ResolvedRefDefConStruct(ref.name, def_con_struct.ref_struct, def_con_struct.type_args)
                self.add_node_to_token(resolved_ref, ref)
                resolved_refs.append(resolved_ref)
                if ref in node.indexes:
                    indexes[resolved_ref] = node.indexes[ref]
            elif self.decl.has_resolved_ast(ResolvedDefFunTerm, ref.name):
                resolved_ref = ResolvedRefDefFunTerm(ref.name)
                self.add_node_to_token(resolved_ref, ref)
                resolved_refs.append(resolved_ref)
                if ref in node.indexes:
                    indexes[resolved_ref] = node.indexes[ref]
            elif self.decl.has_resolved_ast(ResolvedDefFunStruct, ref.name):
                resolved_ref = ResolvedRefDefFunStruct(ref.name)
                self.add_node_to_token(resolved_ref, ref)
                resolved_refs.append(resolved_ref)
                if ref in node.indexes:
                    indexes[resolved_ref] = node.indexes[ref]
            elif self.decl.has_resolved_ast(ResolvedDefPred, ref.name):
                resolved_ref = ResolvedRefDefPred(ref.name)
                self.add_node_to_token(resolved_ref, ref)
                resolved_refs.append(resolved_ref)
                if ref in node.indexes:
                    indexes[resolved_ref] = node.indexes[ref]
            else:
                msg = f"Unexpected name {ref.name}"
                raise ResolveError(node, msg)
        for k, v in node.indexes.items():
            if self.decl.has_resolved_ast(ResolvedDefConTerm, k.name):
                indexes[ResolvedRefDefConTerm(k.name)] = v
            elif self.decl.has_resolved_ast(ResolvedDefConStruct, k.name):
                def_con_struct = self.decl.get_resolved_ast(ResolvedDefConStruct, k.name)
                indexes[ResolvedRefDefConStruct(k.name, def_con_struct.ref_struct, def_con_struct.type_args)] = v
            elif self.decl.has_resolved_ast(ResolvedDefFunTerm, k.name):
                indexes[ResolvedRefDefFunTerm(k.name)] = v
            elif self.decl.has_resolved_ast(ResolvedDefFunStruct, k.name):
                indexes[ResolvedRefDefFunStruct(k.name)] = v
            elif self.decl.has_resolved_ast(ResolvedDefPred, k.name):
                indexes[ResolvedRefDefPred(k.name)] = v
            else:
                msg = f"Unexpected name {k.name}"
                raise ResolveError(node, msg)
        return tuple(resolved_refs), Map(indexes)

    def resolve_pad(self, node: ParsedPad, context: ResolvedContext) -> ResolvedPad:
        fact = self.resolve_reference_or_formula(node.fact, context)
        conclusion = self.resolve_formula(node.conclusion, context)
        resolved = ResolvedPad(fact, conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_split(self, node: ParsedSplit, context: ResolvedContext) -> ResolvedSplit:
        fact = self.resolve_reference_or_formula(node.fact, context)
        resolved = ResolvedSplit(node.index, fact)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_connect(self, node: ParsedConnect, context: ResolvedContext) -> ResolvedConnect:
        conclusion = self.resolve_formula(node.conclusion, context)
        resolved = ResolvedConnect(conclusion)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_substitute(self, node: ParsedSubstitute, context: ResolvedContext) -> ResolvedSubstitute:
        fact = self.resolve_reference_or_formula(node.fact, context)
        env: dict[ResolvedTerm, ResolvedTerm] = {}
        indexes: dict[ResolvedTerm, tuple[int, ...]] = {}
        for k, v in node.env.items():
            new_k = self.resolve_term(k, context)
            self.add_node_to_token(new_k, k)
            new_v = self.resolve_term(v, context)
            self.add_node_to_token(new_v, v)
            env[new_k] = new_v
            if k in node.indexes:
                indexes[new_k] = node.indexes[k]
        resolved = ResolvedSubstitute(fact, Map(env), Map(indexes))
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_show(self, node: ParsedShow, context: ResolvedContext) -> ResolvedShow:
        conclusion = self.resolve_bot_or_formula(node.conclusion, context)
        body = self.resolve_block(node.body, context)
        resolved = ResolvedShow(conclusion, body)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_assert(self, node: ParsedAssert, context: ResolvedContext) -> ResolvedAssert:
        reference = self.resolve_reference_or_formula(node.reference, context)
        resolved = ResolvedAssert(reference)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_invalid_control(self, node: ParsedInvalidControl, context: ResolvedContext) -> ResolvedInvalidControl:
        resolved = ResolvedInvalidControl()
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_bot_or_formula(self, node: ParsedBottom | ParsedExpr, context: ResolvedContext) -> ResolvedBottom | ResolvedFormula:
        if isinstance(node, ParsedBottom):
            return ResolvedBottom()
        else:
            return self.resolve_formula(node, context)

    def resolve_reference_or_formula(self, node: ParsedExpr, context: ResolvedContext) -> ResolvedRefFact | ResolvedFormula:
        if isinstance(node, (ParsedIdent, ParsedAccess)):
            return self.resolve_reference_or_atomic_zero_arity_formula(node, context)
        else:
            return self.resolve_formula(node, context)

    def resolve_formula(self, node: ParsedExpr, context: ResolvedContext) -> ResolvedFormula:
        if isinstance(node, (ParsedIdent, ParsedIdentArgs, ParsedCall)):
            return self.resolve_atomic_formula(node, context)
        elif isinstance(node, ParsedNot):
            resolved = ResolvedNot(self.resolve_formula(node.body, context))
        elif isinstance(node, ParsedAnd):
            resolved = ResolvedAnd(self.resolve_formula(node.left, context), self.resolve_formula(node.right, context))
        elif isinstance(node, ParsedOr):
            resolved = ResolvedOr(self.resolve_formula(node.left, context), self.resolve_formula(node.right, context))
        elif isinstance(node, ParsedImplies):
            resolved = ResolvedImplies(self.resolve_formula(node.left, context), self.resolve_formula(node.right, context))
        elif isinstance(node, ParsedIff):
            resolved = ResolvedIff(self.resolve_formula(node.left, context), self.resolve_formula(node.right, context))
        elif isinstance(node, ParsedForall):
            item = self.resolve_var_or_struct_var_or_pred_tmpl_or_fun_tmpl(node.var, context)
            local_ctx = context.add_form((item,))
            formula = self.resolve_formula(node.body, local_ctx)
            resolved = ResolvedForall(item, formula)
        elif isinstance(node, ParsedExists):
            var = self.resolve_var(node.var, context.form)
            local_ctx = context.add_form((var,))
            formula = self.resolve_formula(node.body, local_ctx)
            resolved = ResolvedExists(var, formula)
        elif isinstance(node, ParsedExistsUniq):
            var = self.resolve_var(node.var, context.form)
            local_ctx = context.add_form((var,))
            formula = self.resolve_formula(node.body, local_ctx)
            resolved = ResolvedExistsUniq(var, formula)
        else:
            msg = f"Unexpected node type: {type(node)}"
            raise ResolveError(node, msg)
        self.add_node_to_token(resolved, node)
        return resolved

    def resolve_reference_or_atomic_zero_arity_formula(self, node: ParsedIdent | ParsedAccess, context: ResolvedContext) -> ResolvedRefFact | ResolvedAtomicFormula:
        if isinstance(node, ParsedIdent):
            name = node.name
            if any(pred_tmpl.name == name for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
                formula = ResolvedAtomicFormula(pred, ())
                self.add_node_to_token(formula, node)
                return formula
            elif any(pred_tmpl.name == name for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
                formula = ResolvedAtomicFormula(pred, ())
                self.add_node_to_token(formula, node)
                return formula
            elif self.decl.has_resolved_ast(ResolvedAxiom, name):
                ref = ResolvedRefAxiom(name)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedTheorem, name):
                ref = ResolvedRefTheorem(name)
                self.add_node_to_token(ref, node)
                return ref
            else:
                msg = f"Unexpected name: {name}"
                raise ResolveError(node, msg)
        else:
            parent = self.resolve_term(node.parent, context)
            if isinstance(parent, ResolvedRefDefCon):
                if isinstance(node.child, ParsedExistence):
                    access = ResolvedRefDefConExist(f"{parent.name}.existence", parent)
                elif isinstance(node.child, ParsedUniqueness):
                    access = ResolvedRefDefConUniq(f"{parent.name}.uniqueness", parent)
                else:
                    raise ResolveError(node.child, f"existence or uniqueness is expected after constant {parent.name}")
            elif isinstance(parent, ResolvedRefDefFun):
                if isinstance(node.child, ParsedExistence):
                    access = ResolvedRefDefFunExist(f"{parent.name}.existence", parent)
                elif isinstance(node.child, ParsedUniqueness):
                    access = ResolvedRefDefFunUniq(f"{parent.name}.uniqueness", parent)
                else:
                    raise ResolveError(node.child, f"existence or uniqueness is expected after constant {parent.name}")
            elif isinstance(parent, ResolvedStructMemberCon):
                if isinstance(node.child, ParsedExistence):
                    access = ResolvedRefStructMemberConExist("", parent)
                elif isinstance(node.child, ParsedUniqueness):
                    access = ResolvedRefStructMemberConUniq("", parent)
                else:
                    raise ResolveError(node.child, f"existence or uniqueness is expected after struct constant {parent.struct_con.name}")
            elif isinstance(parent, (ResolvedStructVar, ResolvedStructMemberField, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                if isinstance(parent, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    ref_struct = parent.ref_struct
                else:
                    ref_struct = parent.ref_struct
                    if ref_struct is None:
                        raise ResolveError(node.parent, f"ref_struct of parent is unknown")
                def_struct = self.decl.get_resolved_ast(ResolvedStruct, ref_struct.name)
                if isinstance(node.child, (ParsedExistence, ParsedUniqueness)):
                    raise ResolveError(node.child, f"existence or unqiueness is not expected after {parent}")
                def_condition = None
                for condition in def_struct.conditions:
                    if condition.name == node.child.name:
                        def_condition = condition
                if def_condition is None:
                    raise ResolveError(node.child, f"{node.child.name} is not found")
                ref_condition = ResolvedRefStructCondition(node.child.name)
                self.add_node_to_token(ref_condition, node.child)
                self.add_ctrl_defs_refs(def_condition, ref_condition, ref_struct.name)
                access = ResolvedRefStructMemberCondition("", parent, ref_condition)
            else:
                raise ResolveError(node.parent, f"Unexpected type {type(node.parent)}")
            self.add_node_to_token(access, node)
            return access

    def resolve_atomic_formula(self, node: ParsedIdent | ParsedIdentArgs | ParsedCall, context: ResolvedContext) -> ResolvedAtomicFormula:
        if isinstance(node, ParsedIdent):
            name = node.name
            if any(pred_tmpl.name == name for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
            elif any(pred_tmpl.name == name for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
            else:
                msg = f"Unexpected name: {name}"
                raise ResolveError(node, msg)
            formula = ResolvedAtomicFormula(pred, ())
            self.add_node_to_token(formula, node)
            return formula
        elif isinstance(node, ParsedIdentArgs):
            name = node.name.name
            equality = self.decl.get_resolved_equality()
            struct = None if context.ref_struct is None else self.decl.get_resolved_ast(ResolvedStruct, context.ref_struct.name)
            if any(pred_tmpl.name == name for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node.name)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
                defargs = [ResolvedVar(f"x_{i}") for i in range(pred.arity)]
            elif any(pred_tmpl.name == name for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                pred = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(pred, node.name)
                self.add_ctrl_defs_refs(def_pred_tmpl, pred)
                defargs = [ResolvedVar(f"x_{i}") for i in range(pred.arity)]
            elif struct is not None and self.decl.has_resolved_ast(ResolvedStructPred, f"{struct.name}.{name}"):
                def_predicate = self.decl.get_resolved_ast(ResolvedStructPred, f"{struct.name}.{name}")
                ref_predicate = ResolvedRefStructPred(name)
                self.add_node_to_token(ref_predicate, node.name)
                self.add_ctrl_defs_refs(def_predicate.ref, ref_predicate, def_predicate.name)
                self_node = ResolvedStructSelf(ResolvedRefStruct(struct.name))
                pred = ResolvedStructMemberPred(self_node, ref_predicate)
                self.add_node_to_token(pred, node.name)
                defargs = def_predicate.args
            elif equality is not None and name == equality.ref.name:
                pred = ResolvedRefEquality(name)
                self.add_node_to_token(pred, node.name)
                defargs = [ResolvedVar(f"x_{i}") for i in range(2)]
            elif self.decl.has_resolved_ast(ResolvedPrimPred, name):
                pred = ResolvedRefPrimPred(name)
                self.add_node_to_token(pred, node.name)
                defargs = [ResolvedVar(f"x_{i}") for i in range(self.decl.get_resolved_ast(ResolvedPrimPred, name).arity)]
            elif self.decl.has_resolved_ast(ResolvedDefPred, name):
                pred = ResolvedRefDefPred(name)
                self.add_node_to_token(pred, node.name)
                defargs = self.decl.get_resolved_ast(ResolvedDefPred, name).args
            else:
                msg = f"Unexpected name: {name}"
                raise ResolveError(node.name, msg)
            subargs = [self.resolve_term(arg, context) for arg in node.args]
            self.match_args(defargs, subargs, node)
            formula = ResolvedAtomicFormula(pred, tuple(subargs))
            self.add_node_to_token(formula, node)
            return formula
        else:
            callee = self.resolve_term(node.callee, context)
            if not isinstance(callee, ResolvedStructMemberPred):
                raise ResolveError(node.callee, f"Unexpected type {type(callee)}")
            if isinstance(callee.parent, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                ref_struct = callee.parent.ref_struct
            elif isinstance(callee.parent, ResolvedStructMemberField):
                ref_struct = callee.parent.ref_struct
                if ref_struct is None:
                    raise ResolveError(node.callee, f"ref_struct of parent is unknown")
            else:
                raise ResolveError(node.callee, f"Unexpected type {type(callee.parent)}")
            def_args = self.decl.get_resolved_ast(ResolvedStructPred, f"{ref_struct.name}.{callee.struct_pred.name}").args
            subargs = tuple(self.resolve_term(arg, context) for arg in node.args)
            self.match_args(def_args, subargs, node)
            formula = ResolvedAtomicFormula(callee, subargs)
            self.add_node_to_token(formula, node)
            return formula

    def resolve_term(self, node: ParsedExpr, context: ResolvedContext) -> ResolvedTerm:
        if isinstance(node, ParsedIdent):
            name = node.name
            struct = None if context.ref_struct is None else self.decl.get_resolved_ast(ResolvedStruct, context.ref_struct.name)
            if any(var.name == name for var in context.form.items if isinstance(var, ResolvedVar)):
                def_var = next(var for var in context.form.items if isinstance(var, ResolvedVar) and var.name == name)
                ref_var = ResolvedVar(name)
                self.add_node_to_token(ref_var, node)
                self.add_ctrl_defs_refs(def_var, ref_var)
                return ref_var
            elif any(struct_var.name == name for struct_var in context.form.items if isinstance(struct_var, ResolvedStructVar)):
                def_var = next(struct_var for struct_var in context.form.items if isinstance(struct_var, ResolvedStructVar) and struct_var.name == name)
                ref_var = ResolvedStructVar(name, def_var.ref_struct, def_var.type_args)
                self.add_node_to_token(ref_var, node)
                self.add_ctrl_defs_refs(def_var, ref_var)
                return ref_var
            elif any(pred_tmpl.name == name for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next(pred_tmpl for pred_tmpl in context.form.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name)
                ref_pred_tmpl = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(ref_pred_tmpl, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, ref_pred_tmpl)
                return ref_pred_tmpl
            elif any(var.name == name for var in context.ctrl.items if isinstance(var, ResolvedVar)):
                def_var = next((var for var in context.ctrl.items if isinstance(var, ResolvedVar) and var.name == name))
                ref_var = ResolvedVar(name)
                self.add_node_to_token(ref_var, node)
                self.add_ctrl_defs_refs(def_var, ref_var)
                return ref_var
            elif any(struct_var.name == name for struct_var in context.ctrl.items if isinstance(struct_var, ResolvedStructVar)):
                def_var = next(struct_var for struct_var in context.ctrl.items if isinstance(struct_var, ResolvedStructVar) and struct_var.name == name)
                ref_var = ResolvedStructVar(name, def_var.ref_struct, def_var.type_args)
                self.add_node_to_token(ref_var, node)
                self.add_ctrl_defs_refs(def_var, ref_var)
                return ref_var
            elif any(pred_tmpl.name == name for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate)):
                def_pred_tmpl = next((pred_tmpl for pred_tmpl in context.ctrl.items if isinstance(pred_tmpl, ResolvedPredTemplate) and pred_tmpl.name == name))
                ref_pred_tmpl = ResolvedPredTemplate(name, def_pred_tmpl.arity)
                self.add_node_to_token(ref_pred_tmpl, node)
                self.add_ctrl_defs_refs(def_pred_tmpl, ref_pred_tmpl)
                return ref_pred_tmpl
            elif struct is not None and any(field.name == name for field in struct.fields):
                def_field = next(field for field in struct.fields if field.name == name)
                if isinstance(def_field, ResolvedVar):
                    ref_field = ResolvedVar(name)
                else:
                    ref_field = ResolvedStructVar(name, def_field.ref_struct, def_field.type_args)
                self.add_node_to_token(ref_field, node)
                self.add_ctrl_defs_refs(def_field, ref_field, struct.name)
                return ref_field
            elif struct is not None and any(param.name == name for param in struct.params):
                def_param = next(param for param in struct.params if param.name == name)
                if isinstance(def_param, ResolvedVar):
                    ref_param = ResolvedVar(name)
                else:
                    ref_param = ResolvedStructVar(name, def_param.ref_struct, def_param.type_args)
                self.add_node_to_token(ref_param, node)
                self.add_ctrl_defs_refs(def_param, ref_param, struct.name)
                return ref_param
            elif struct is not None and self.decl.has_resolved_ast(ResolvedStructCon, f"{struct.name}.{name}"):
                def_constant = self.decl.get_resolved_ast(ResolvedStructCon, f"{struct.name}.{name}")
                ref_constant = ResolvedRefStructCon(name)
                self.add_node_to_token(ref_constant, node)
                self.add_ctrl_defs_refs(def_constant.ref, ref_constant, def_constant.name)
                self_node = ResolvedStructSelf(ResolvedRefStruct(struct.name))
                access = ResolvedStructMemberCon(self_node, ref_constant)
                self.add_node_to_token(access, node)
                return access
            elif struct is not None and self.decl.has_resolved_ast(ResolvedStructPred, f"{struct.name}.{name}"):
                def_predicate = self.decl.get_resolved_ast(ResolvedStructPred, f"{struct.name}.{name}")
                ref_predicate = ResolvedRefStructPred(name)
                self.add_node_to_token(ref_predicate, node)
                self.add_ctrl_defs_refs(def_predicate.ref, ref_predicate, def_predicate.name)
                self_node = ResolvedStructSelf(ResolvedRefStruct(struct.name))
                access = ResolvedStructMemberPred(self_node, ref_predicate)
                self.add_node_to_token(access, node)
                return access
            elif self.decl.has_resolved_ast(ResolvedDefCon, name):
                ref = ResolvedRefDefCon(name)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedDefConTerm, name):
                ref = ResolvedRefDefConTerm(name)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedDefConStruct, name):
                def_con_struct = self.decl.get_resolved_ast(ResolvedDefConStruct, name)
                ref = ResolvedRefDefConStruct(name, def_con_struct.ref_struct, def_con_struct.type_args)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedDefFun, name):
                ref = ResolvedRefDefFun(name)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedPrimPred, name):
                ref = ResolvedRefPrimPred(name)
                self.add_node_to_token(ref, node)
                return ref
            elif self.decl.has_resolved_ast(ResolvedDefPred, name):
                ref = ResolvedRefDefPred(name)
                self.add_node_to_token(ref, node)
                return ref
            else:
                raise ResolveError(node, f"{name} is unknown")
        elif isinstance(node, ParsedIdentArgs):
            name = node.name.name
            if self.decl.has_resolved_ast(ResolvedDefFun, name) or self.decl.has_resolved_ast(ResolvedDefFunTerm, name) or any(fun_tmpl.name == name for fun_tmpl in context.form.items if isinstance(fun_tmpl, ResolvedFunTemplate)) or any(fun_tmpl.name == name for fun_tmpl in context.ctrl.items if isinstance(fun_tmpl, ResolvedFunTemplate)):
                if self.decl.has_resolved_ast(ResolvedDefFun, name):
                    fun = ResolvedRefDefFun(name)
                    self.add_node_to_token(fun, node.name)
                    defargs, _ = strip_forall_vars(self.decl.get_resolved_ast(ResolvedTheorem, self.decl.get_resolved_ast(ResolvedDefFun, name).ref_theorem.name).conclusion, node.name)
                elif self.decl.has_resolved_ast(ResolvedDefFunTerm, name):
                    fun = ResolvedRefDefFunTerm(name)
                    self.add_node_to_token(fun, node.name)
                    defargs = self.decl.get_resolved_ast(ResolvedDefFunTerm, name).args
                elif any(fun_tmpl.name == name for fun_tmpl in context.form.items if isinstance(fun_tmpl, ResolvedFunTemplate)):
                    def_fun_tmpl = next(fun_tmpl for fun_tmpl in context.form.items if isinstance(fun_tmpl, ResolvedFunTemplate) and fun_tmpl.name == name)
                    fun = ResolvedFunTemplate(name, def_fun_tmpl.arity)
                    self.add_node_to_token(fun, node.name)
                    self.add_ctrl_defs_refs(def_fun_tmpl, fun)
                    defargs = [ResolvedVar(f"x_{i}") for i in range(fun.arity)]
                else:
                    def_fun_tmpl = next(fun_tmpl for fun_tmpl in context.ctrl.items if isinstance(fun_tmpl, ResolvedFunTemplate) and fun_tmpl.name == name)
                    fun = ResolvedFunTemplate(name, def_fun_tmpl.arity)
                    self.add_node_to_token(fun, node.name)
                    self.add_ctrl_defs_refs(def_fun_tmpl, fun)
                    defargs = [ResolvedVar(f"x_{i}") for i in range(fun.arity)]
                subargs = tuple(self.resolve_term(arg, context) for arg in node.args)
                if len(subargs) == 0:
                    return fun
                else:
                    self.match_args(defargs, subargs, node)
                    term = ResolvedCompound(fun, subargs)
                    self.add_node_to_token(term, node.name)
                    return term
            elif self.decl.has_resolved_ast(ResolvedDefFunStruct, name):
                deffunstruct = self.decl.get_resolved_ast(ResolvedDefFunStruct, name)
                fun = ResolvedRefDefFunStruct(name)
                self.add_node_to_token(fun, node.name)
                if len(node.args) != len(deffunstruct.params):
                    raise ResolveError(node, f"{name} expects {len(deffunstruct.params)} argument(s), got {len(node.args)}")
                fun_subargs: list[ResolvedVarTerm] = []
                for param, arg in zip(deffunstruct.params, node.args):
                    resolved_arg = self.resolve_term(arg, context)
                    if not isinstance(resolved_arg, ResolvedVarTerm):
                        raise ResolveError(arg, f"ResolvedVarTerm is expected for parameter {param.name}, got {type(resolved_arg)}")
                    if isinstance(param, ResolvedStructVar):
                        if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                            arg_ref_struct = resolved_arg.ref_struct
                        elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                            arg_ref_struct = resolved_arg.ref_struct
                        else:
                            raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}")
                        if arg_ref_struct != param.ref_struct:
                            raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}, got {arg_ref_struct.name}")
                    else:
                        if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                            raise ResolveError(arg, f"Non-struct term is expected for parameter {param.name}")
                    fun_subargs.append(resolved_arg)
                mapping: dict[ResolvedVar | ResolvedStructVar, ResolvedVarTerm] = dict(zip(deffunstruct.params, fun_subargs))
                inst_type_args = tuple(self._substitute_resolved_var_term(t, mapping) for t in deffunstruct.type_args)
                term = ResolvedStructFunApp(fun, tuple(fun_subargs), deffunstruct.ref_struct, inst_type_args)
                self.add_node_to_token(term, node)
                return term
            elif self.decl.has_resolved_ast(ResolvedPrimPred, name):
                ref = ResolvedRefPrimPred(name)
                self.add_node_to_token(ref, node.name)
                return ref
            elif self.decl.has_resolved_ast(ResolvedDefPred, name):
                ref = ResolvedRefDefPred(name)
                self.add_node_to_token(ref, node.name)
                return ref
            else:
                msg = f"Term object is required, but {name} is unknown"
                raise ResolveError(node, msg)
        elif isinstance(node, ParsedPredLambda):
            args = self.resolve_vars(node.args, context.form)
            body = self.resolve_formula(node.body, context.add_form(args))
            resolved = ResolvedPredLambda(args, body)
            self.add_node_to_token(resolved, node)
            return resolved
        elif isinstance(node, ParsedFunLambda):
            args = self.resolve_vars(node.args, context.form)
            body = self.resolve_term(node.body, context.add_form(args))
            if not isinstance(body, ResolvedVarTerm):
                raise ResolveError(node, "Unexpected type")
            resolved = ResolvedFunLambda(args, body)
            self.add_node_to_token(resolved, node)
            return resolved
        elif isinstance(node, ParsedAccess):
            parent = self.resolve_term(node.parent, context)
            if isinstance(parent, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                ref_struct = parent.ref_struct
            elif isinstance(parent, ResolvedStructMemberField):
                ref_struct = parent.ref_struct
                if ref_struct is None:
                    raise ResolveError(node.parent, f"ref_struct of parent is unknown")
            else:
                raise ResolveError(node.parent, f"Unexpected type {type(node.parent)}")
            def_struct = self.decl.get_resolved_ast(ResolvedStruct, ref_struct.name)
            if isinstance(node.child, (ParsedExistence, ParsedUniqueness)):
                raise ResolveError(node.child, "existence or uniqueness is not a term")
            def_field = None
            for field in def_struct.fields:
                if field.name == node.child.name:
                    def_field = field
            if def_field is not None:
                mapping: dict[ResolvedVar | ResolvedStructVar, ResolvedVarTerm] = {}
                for param, arg in zip(def_struct.params, parent.type_args):
                    mapping[param] = arg
                next_type_args: tuple[ResolvedVarTerm, ...] = ()
                for field in def_struct.fields:
                    if isinstance(field, ResolvedVar):
                        field_type_args: tuple[ResolvedVarTerm, ...] = ()
                        field_ref_struct = None
                    else:
                        field_type_args = tuple(self._substitute_resolved_var_term(arg, mapping) for arg in field.type_args)
                        field_ref_struct = field.ref_struct
                    if field.name == node.child.name:
                        next_type_args = field_type_args
                        break
                    mapping[field] = ResolvedStructMemberField(parent, ResolvedRefStructField(field.name), field_ref_struct, field_type_args)
                next_ref_struct = None if isinstance(def_field, ResolvedVar) else def_field.ref_struct
                ref_field = ResolvedRefStructField(node.child.name)
                self.add_node_to_token(ref_field, node.child)
                self.add_ctrl_defs_refs(def_field, ref_field, ref_struct.name)
                access = ResolvedStructMemberField(parent, ref_field, next_ref_struct, next_type_args)
                self.add_node_to_token(access, node)
                return access
            struct_constant_name = f"{ref_struct.name}.{node.child.name}"
            if self.decl.has_resolved_ast(ResolvedStructCon, struct_constant_name):
                def_constant = self.decl.get_resolved_ast(ResolvedStructCon, struct_constant_name)
                ref_constant = ResolvedRefStructCon(node.child.name)
                self.add_node_to_token(ref_constant, node.child)
                self.add_ctrl_defs_refs(def_constant.ref, ref_constant, def_constant.name)
                access = ResolvedStructMemberCon(parent, ref_constant)
                self.add_node_to_token(access, node)
                return access
            struct_predicate_name = f"{ref_struct.name}.{node.child.name}"
            if self.decl.has_resolved_ast(ResolvedStructPred, struct_predicate_name):
                def_predicate = self.decl.get_resolved_ast(ResolvedStructPred, struct_predicate_name)
                ref_predicate = ResolvedRefStructPred(node.child.name)
                self.add_node_to_token(ref_predicate, node.child)
                self.add_ctrl_defs_refs(def_predicate.ref, ref_predicate, def_predicate.name)
                access = ResolvedStructMemberPred(parent, ref_predicate)
                self.add_node_to_token(access, node)
                return access
            raise ResolveError(node.child, f"{node.child.name} is not found in {ref_struct.name}")
        else:
            raise ResolveError(node, "Unexpected type")

    def _substitute_resolved_var_term(self, term: ResolvedVarTerm, mapping: dict[ResolvedVar | ResolvedStructVar, ResolvedVarTerm]) -> ResolvedVarTerm:
        if isinstance(term, ResolvedVar):
            return mapping.get(term, term)
        elif isinstance(term, ResolvedStructVar):
            if term in mapping:
                return mapping[term]
            new_type_args = tuple(self._substitute_resolved_var_term(arg, mapping) for arg in term.type_args)
            return ResolvedStructVar(term.name, term.ref_struct, new_type_args)
        elif isinstance(term, ResolvedStructFunApp):
            new_fun_args = tuple(self._substitute_resolved_var_term(arg, mapping) for arg in term.args)
            new_type_args = tuple(self._substitute_resolved_var_term(arg, mapping) for arg in term.type_args)
            return ResolvedStructFunApp(term.fun, new_fun_args, term.ref_struct, new_type_args)
        elif isinstance(term, ResolvedStructMemberField):
            new_parent = self._substitute_resolved_var_term(term.parent, mapping)
            if not isinstance(new_parent, (ResolvedStructVar, ResolvedStructMemberField, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                return term
            new_type_args = tuple(self._substitute_resolved_var_term(arg, mapping) for arg in term.type_args)
            return ResolvedStructMemberField(new_parent, term.struct_field, term.ref_struct, new_type_args)
        elif isinstance(term, ResolvedStructMemberCon):
            new_parent = self._substitute_resolved_var_term(term.parent, mapping)
            if not isinstance(new_parent, (ResolvedStructVar, ResolvedStructMemberField, ResolvedRefDefConStruct, ResolvedStructFunApp, ResolvedStructSelf)):
                return term
            return ResolvedStructMemberCon(new_parent, term.struct_con)
        elif isinstance(term, ResolvedCompound):
            new_args: list[ResolvedTerm] = []
            for arg in term.args:
                if isinstance(arg, ResolvedVarTerm):
                    new_args.append(self._substitute_resolved_var_term(arg, mapping))
                else:
                    new_args.append(arg)
            return ResolvedCompound(term.fun, tuple(new_args))
        else:
            return term

    def resolve_vars_or_struct_vars_or_pred_tmpls_or_fun_tmpls(self, node: tuple[ParsedIdent | ParsedTypedIdent | ParsedPredTemplate | ParsedFunTemplate, ...], context: ResolvedContext) -> tuple[ResolvedVar | ResolvedStructVar | ResolvedPredTemplate | ResolvedFunTemplate, ...]:
        items: list[ResolvedVar | ResolvedStructVar | ResolvedPredTemplate | ResolvedFunTemplate] = []
        local_ctx = context
        for item in node:
            item_name = item.name.name if isinstance(item, ParsedTypedIdent) else item.name
            if item_name in [used.name for used in items]:
                raise ResolveError(item, f"{item_name} is duplicated")
            if isinstance(item, ParsedIdent):
                var = self.resolve_var(item, local_ctx.ctrl)
                items.append(var)
                local_ctx = local_ctx.add_ctrl((var,))
            elif isinstance(item, ParsedTypedIdent):
                struct_var = self.resolve_struct_var(item, local_ctx, local_ctx.ctrl)
                items.append(struct_var)
                local_ctx = local_ctx.add_ctrl((struct_var,))
            elif isinstance(item, ParsedPredTemplate):
                pred_tmpl = self.resolve_pred_tmpl(item, local_ctx.ctrl)
                items.append(pred_tmpl)
                local_ctx = local_ctx.add_ctrl((pred_tmpl,))
            elif isinstance(item, ParsedFunTemplate):
                fun_tmpl = self.resolve_fun_tmpl(item, local_ctx.ctrl)
                items.append(fun_tmpl)
                local_ctx = local_ctx.add_ctrl((fun_tmpl,))
            else:
                raise ResolveError(item, f"Unexpected type {type(item)}")
        return tuple(items)

    def resolve_vars_or_pred_tmpls_or_fun_tmpls(self, node: tuple[ParsedIdent | ParsedPredTemplate | ParsedFunTemplate, ...], context: ResolvedControlContext | ResolvedFormulaContext) -> tuple[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate, ...]:
        items: list[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate] = []
        for item in node:
            if item.name in [used.name for used in items]:
                raise ResolveError(item, f"{item.name} is duplicated")
            if isinstance(item, (ParsedIdent, ParsedTypedIdent)):
                var = self.resolve_var(item, context)
                items.append(var)
            elif isinstance(item, ParsedPredTemplate):
                pred_tmpl = self.resolve_pred_tmpl(item, context)
                items.append(pred_tmpl)
            elif isinstance(item, ParsedFunTemplate):
                fun_tmpl = self.resolve_fun_tmpl(item, context)
                items.append(fun_tmpl)
            else:
                raise ResolveError(item, f"Unexpected type {type(item)}")
        return tuple(items)

    def resolve_var_or_struct_var_or_pred_tmpl_or_fun_tmpl(self, node: ParsedIdent | ParsedTypedIdent | ParsedPredTemplate | ParsedFunTemplate, context: ResolvedContext) -> ResolvedVar | ResolvedStructVar | ResolvedPredTemplate | ResolvedFunTemplate:
        if isinstance(node, ParsedIdent):
            return self.resolve_var(node, context.form)
        elif isinstance(node, ParsedTypedIdent):
            return self.resolve_struct_var(node, context, context.form)
        elif isinstance(node, ParsedPredTemplate):
            return self.resolve_pred_tmpl(node, context.form)
        elif isinstance(node, ParsedFunTemplate):
            return self.resolve_fun_tmpl(node, context.form)
        else:
            raise ResolveError(node, f"Unexpected type {type(node)}")

    def resolve_vars_or_none(self, node: tuple[ParsedIdent | None, ...], context: ResolvedControlContext | ResolvedFormulaContext) -> tuple[tuple[ResolvedVar | None, ...], tuple[ResolvedVar, ...]]:
        vars_or_none: list[ResolvedVar | None] = []
        vars: list[ResolvedVar] = []
        for item in node:
            if isinstance(item, ParsedIdent):
                if item.name in [used.name for used in vars]:
                    raise ResolveError(item, f"{item.name} is duplicated")
                var = self.resolve_var(item, context)
                vars_or_none.append(var)
                vars.append(var)
            else:
                vars_or_none.append(None)
        return tuple(vars_or_none), tuple(vars)

    def resolve_vars(self, node: tuple[ParsedIdent, ...], context: ResolvedControlContext | ResolvedFormulaContext) -> tuple[ResolvedVar, ...]:
        vars: list[ResolvedVar] = []
        for item in node:
            if item.name in [used.name for used in vars]:
                raise ResolveError(item, f"{item.name} is duplicated")
            vars.append(self.resolve_var(item, context))
        return tuple(vars)

    def resolve_var_or_struct_var(self, node: ParsedIdent | ParsedTypedIdent, context: ResolvedContext) -> ResolvedVar | ResolvedStructVar:
        if isinstance(node, ParsedIdent):
            return self.resolve_var(node, context.form)
        else:
            return self.resolve_struct_var(node, context, context.form)

    def resolve_struct_var(self, node: ParsedTypedIdent, context: ResolvedContext, scope: ResolvedControlContext | ResolvedFormulaContext) -> ResolvedStructVar:
        if node.name.name in [item.name for item in scope.items]:
            raise ResolveError(node.name, f"{node.name.name} is already used")
        if not self.decl.has_resolved_ast(ResolvedStruct, node.type.name):
            raise ResolveError(node.type, f"{node.type.name} is unknown")
        def_struct = self.decl.get_resolved_ast(ResolvedStruct, node.type.name)
        if len(node.args) != len(def_struct.params):
            raise ResolveError(node, f"{node.type.name} expects {len(def_struct.params)} type argument(s), got {len(node.args)}")
        type_args: list[ResolvedVarTerm] = []
        for param, arg in zip(def_struct.params, node.args):
            resolved_arg = self.resolve_term(arg, context)
            if not isinstance(resolved_arg, ResolvedVarTerm):
                raise ResolveError(arg, f"ResolvedVarTerm is expected for parameter {param.name}, got {type(resolved_arg)}")
            if isinstance(param, ResolvedStructVar):
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)):
                    arg_ref_struct = resolved_arg.ref_struct
                elif isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None:
                    arg_ref_struct = resolved_arg.ref_struct
                else:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}")
                if arg_ref_struct != param.ref_struct:
                    raise ResolveError(arg, f"Struct {param.ref_struct.name} is expected for parameter {param.name}, got {arg_ref_struct.name}")
            else:
                if isinstance(resolved_arg, (ResolvedStructVar, ResolvedRefDefConStruct, ResolvedStructFunApp)) or (isinstance(resolved_arg, ResolvedStructMemberField) and resolved_arg.ref_struct is not None):
                    raise ResolveError(arg, f"Non-struct term is expected for parameter {param.name}")
            type_args.append(resolved_arg)
        ref = ResolvedRefStruct(node.type.name)
        self.add_node_to_token(ref, node.type)
        resolved = ResolvedStructVar(node.name.name, ref, tuple(type_args))
        self.add_node_to_token(resolved, node)
        self.add_ctrl_defs_refs(resolved, resolved)
        return resolved

    def resolve_var(self, node: ParsedIdent, context: ResolvedControlContext | ResolvedFormulaContext) -> ResolvedVar:
        if node.name in [item.name for item in context.items]:
            raise ResolveError(node, f"{node.name} is already used")
        var = ResolvedVar(node.name)
        self.add_node_to_token(var, node)
        self.add_ctrl_defs_refs(var, var)
        return var

    def resolve_pred_tmpl(self, node: ParsedPredTemplate, context: ResolvedControlContext | ResolvedFormulaContext) -> ResolvedPredTemplate:
        if node.name in [item.name for item in context.items]:
            raise ResolveError(node, f"{node.name} is already used")
        pred_tmpl = ResolvedPredTemplate(node.name, node.arity)
        self.add_node_to_token(pred_tmpl, node)
        self.add_ctrl_defs_refs(pred_tmpl, pred_tmpl)
        return pred_tmpl

    def resolve_fun_tmpl(self, node: ParsedFunTemplate, context: ResolvedControlContext | ResolvedFormulaContext) -> ResolvedFunTemplate:
        if node.name in [item.name for item in context.items]:
            raise ResolveError(node, f"{node.name} is already used")
        fun_tmpl = ResolvedFunTemplate(node.name, node.arity)
        self.add_node_to_token(fun_tmpl, node)
        self.add_ctrl_defs_refs(fun_tmpl, fun_tmpl)
        return fun_tmpl

    def match_args(self, defargs: Sequence[ResolvedVar | ResolvedPredTemplate | ResolvedFunTemplate], subargs: Sequence[ResolvedTerm], node: ParsedIdentArgs | ParsedCall) -> None:
        if len(defargs) != len(subargs):
            msg = f"len(defargs): {len(defargs)}, len(subargs): {len(subargs)}"
            raise ResolveError(node, msg)
        for defarg, subarg in zip(defargs, subargs):
            if isinstance(defarg, ResolvedVar):
                if not isinstance(subarg, ResolvedVarTerm):
                    msg = f"ResolvedVarTerm must be substituted into {defarg.name}, but {type(subarg)} is substituted"
                    raise ResolveError(node, msg)
            elif isinstance(defarg, ResolvedPredTemplate):
                if not isinstance(subarg, ResolvedPredTerm):
                    msg = f"ResolvedPredTerm must be substituted into {defarg.name}, but {type(subarg)} is substituted"
                    raise ResolveError(node, msg)
            else:
                if not isinstance(subarg, ResolvedFunTerm):
                    msg = f"ResolvedFunTerm must be substituted into {defarg.name}, but {type(subarg)} is substituted"
                    raise ResolveError(node, msg)
