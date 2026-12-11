import argparse
import re
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple, Union

try:
    from a01_dpll import DPLLSolver
    from a02_bitblaster import BitBlaster
except ImportError:
    from collections import Counter

    sys.setrecursionlimit(100000)

    class DPLLSolver:
        def __init__(self):
            self.calls = 0

        def solve(self, clauses: List[List[int]], num_vars: int = 0) -> Optional[set]:
            self.calls = 0
            clean_clauses = []
            for c in clauses:
                s = set(c)
                if not s:
                    return None
                if any(-lit in s for lit in s):
                    continue
                clean_clauses.append(list(s))
            model = self._dpll(clean_clauses, set())
            if model is None:
                return None
            for v in range(1, num_vars + 1):
                if v not in model and -v not in model:
                    model.add(-v)
            return model

        def _simplify(self, clauses: List[List[int]], lit: int) -> Optional[List[List[int]]]:
            neg_lit = -lit
            new_clauses = []
            for clause in clauses:
                if lit in clause:
                    continue
                if neg_lit in clause:
                    reduced = [l for l in clause if l != neg_lit]
                    if not reduced:
                        return None
                    new_clauses.append(reduced)
                else:
                    new_clauses.append(clause)
            return new_clauses

        def _dpll(self, clauses: List[List[int]], assignment: set) -> Optional[set]:
            self.calls += 1
            assignment = set(assignment)
            while True:
                unit_lit = None
                for clause in clauses:
                    if len(clause) == 1:
                        unit_lit = clause[0]
                        break
                if unit_lit is None:
                    break
                assignment.add(unit_lit)
                clauses = self._simplify(clauses, unit_lit)
                if clauses is None:
                    return None
            if not clauses:
                return assignment
            min_len = min(len(c) for c in clauses)
            counts = Counter(lit for c in clauses if len(c) == min_len for lit in c)
            best_lit = counts.most_common(1)[0][0]
            res_true = self._simplify(clauses, best_lit)
            if res_true is not None:
                sol = self._dpll(res_true, assignment | {best_lit})
                if sol is not None:
                    return sol
            res_false = self._simplify(clauses, -best_lit)
            if res_false is not None:
                sol = self._dpll(res_false, assignment | {-best_lit})
                if sol is not None:
                    return sol
            return None

    class BitBlaster:
        def __init__(self, width: Optional[int] = None):
            self.default_width = width
            self.next_var = 1
            self.clauses: List[List[int]] = []
            self._true_var: Optional[int] = None
            self._false_var: Optional[int] = None

        def new_var(self) -> int:
            v = self.next_var
            self.next_var += 1
            return v

        def add_clause(self, clause: List[int]):
            self.clauses.append(clause)

        def assert_true(self, lit: int):
            self.add_clause([lit])

        def assert_false(self, lit: int):
            self.add_clause([-lit])

        def const_true(self) -> int:
            if self._true_var is None:
                self._true_var = self.new_var()
                self.add_clause([self._true_var])
            return self._true_var

        def const_false(self) -> int:
            if self._false_var is None:
                self._false_var = self.new_var()
                self.add_clause([-self._false_var])
            return self._false_var

        def not_gate(self, a: int) -> int:
            return -a

        def and_gate(self, a: int, b: int) -> int:
            if a == b:
                return a
            if a == -b:
                return self.const_false()
            c = self.new_var()
            self.add_clause([-c, a])
            self.add_clause([-c, b])
            self.add_clause([-a, -b, c])
            return c

        def or_gate(self, a: int, b: int) -> int:
            if a == b:
                return a
            if a == -b:
                return self.const_true()
            c = self.new_var()
            self.add_clause([-a, c])
            self.add_clause([-b, c])
            self.add_clause([-c, a, b])
            return c

        def xor_gate(self, a: int, b: int) -> int:
            if a == b:
                return self.const_false()
            if a == -b:
                return self.const_true()
            c = self.new_var()
            self.add_clause([-a, -b, -c])
            self.add_clause([a, b, -c])
            self.add_clause([a, -b, c])
            self.add_clause([-a, b, c])
            return c

        def eq_gate(self, a: int, b: int) -> int:
            return self.not_gate(self.xor_gate(a, b))

        def implies_gate(self, a: int, b: int) -> int:
            return self.or_gate(self.not_gate(a), b)

        def iff_gate(self, a: int, b: int) -> int:
            return self.eq_gate(a, b)

        def and_all(self, lits) -> int:
            lits = list(lits)
            if not lits:
                return self.const_true()
            res = lits[0]
            for l in lits[1:]:
                res = self.and_gate(res, l)
            return res

        def or_all(self, lits) -> int:
            lits = list(lits)
            if not lits:
                return self.const_false()
            res = lits[0]
            for l in lits[1:]:
                res = self.or_gate(res, l)
            return res

        def _resolve_width(self, width: Optional[int]) -> int:
            w = width if width is not None else self.default_width
            if w is None or w <= 0:
                raise ValueError("Largura do bit-vector deve ser positiva.")
            return w

        def new_bv(self, width: Optional[int] = None) -> List[int]:
            w = self._resolve_width(width)
            return [self.new_var() for _ in range(w)]

        def bv_const(self, val: int, width: Optional[int] = None) -> List[int]:
            w = self._resolve_width(width)
            return [self.const_true() if (val >> i) & 1 else self.const_false() for i in range(w)]

        def bv_not(self, x: List[int]) -> List[int]:
            return [self.not_gate(xi) for xi in x]

        def bv_ite(self, cond: int, bv_true: List[int], bv_false: List[int]) -> List[int]:
            assert len(bv_true) == len(bv_false)
            res = []
            not_c = self.not_gate(cond)
            for t_bit, f_bit in zip(bv_true, bv_false):
                p1 = self.and_gate(cond, t_bit)
                p2 = self.and_gate(not_c, f_bit)
                res.append(self.or_gate(p1, p2))
            return res

        def bv_add(self, x: List[int], y: List[int], cin: Optional[int] = None) -> List[int]:
            assert len(x) == len(y)
            carry = cin if cin is not None else self.const_false()
            res = []
            for xi, yi in zip(x, y):
                xor_xy = self.xor_gate(xi, yi)
                s = self.xor_gate(xor_xy, carry)
                c1 = self.and_gate(xi, yi)
                c2 = self.and_gate(carry, xor_xy)
                carry = self.or_gate(c1, c2)
                res.append(s)
            return res

        def bv_sub(self, x: List[int], y: List[int]) -> List[int]:
            assert len(x) == len(y)
            return self.bv_add(x, self.bv_not(y), cin=self.const_true())

        def bv_eq(self, x: List[int], y: List[int]) -> int:
            assert len(x) == len(y)
            return self.and_all([self.eq_gate(xi, yi) for xi, yi in zip(x, y)])

        def bv_neq(self, x: List[int], y: List[int]) -> int:
            return self.not_gate(self.bv_eq(x, y))

        def bv_ult(self, x: List[int], y: List[int]) -> int:
            assert len(x) == len(y)
            c = self.const_true()
            for xi, yi in zip(x, y):
                not_y = self.not_gate(yi)
                term1 = self.and_gate(xi, not_y)
                xor_term = self.xor_gate(xi, not_y)
                term2 = self.and_gate(c, xor_term)
                c = self.or_gate(term1, term2)
            return self.not_gate(c)

        def bv_ule(self, x: List[int], y: List[int]) -> int:
            return self.or_gate(self.bv_ult(x, y), self.bv_eq(x, y))

        def decode_bv(self, bv: List[int], model: set) -> int:
            val = 0
            for idx, lit in enumerate(bv):
                if lit in model:
                    val |= (1 << idx)
            return val


# =====================================================================
# EXCEÇÕES, TOKENIZER E AST (A03 - muBMC)
# =====================================================================

class ParseError(Exception):
    pass


class TypeCheckError(Exception):
    pass


class Tokenizer:
    TOKEN_SPEC = [
        ("COMMENT", r"//[^\n]*"),
        ("SKIP", r"[ \t\r\n]+"),
        ("OP", r":=|[();:=+\-<]"),
        ("NUMBER", r"\d+"),
        ("IDENT", r"[A-Za-z_][A-Za-z0-9_]*"),
        ("MISMATCH", r"."),
    ]

    def __init__(self, text: str):
        self.tokens: List[Tuple[str, str]] = []
        regex = "|".join(f"(?P<{name}>{pattern})" for name, pattern in self.TOKEN_SPEC)
        for mo in re.finditer(regex, text):
            kind = mo.lastgroup
            val = mo.group()
            if kind in ("SKIP", "COMMENT"):
                continue
            if kind == "MISMATCH":
                raise ParseError(f"Caractere inválido: {val!r}")
            self.tokens.append((kind, val))
        self.pos = 0

    def peek(self) -> Optional[Tuple[str, str]]:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def consume(self, expected_val: Optional[str] = None, expected_kind: Optional[str] = None) -> Tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ParseError(f"Fim inesperado do ficheiro (esperado {expected_val or expected_kind})")
        kind, val = tok
        if expected_val is not None and val != expected_val:
            raise ParseError(f"Esperado {expected_val!r}, encontrado {val!r}")
        if expected_kind is not None and kind != expected_kind:
            raise ParseError(f"Esperado {expected_kind}, encontrado {kind} ({val!r})")
        self.pos += 1
        return tok

    def match(self, val: str) -> bool:
        tok = self.peek()
        if tok is not None and tok[1] == val:
            self.pos += 1
            return True
        return False


@dataclass(frozen=True)
class VarExpr:
    name: str


@dataclass(frozen=True)
class ConstExpr:
    value: int


@dataclass(frozen=True)
class BinArithExpr:
    op: str
    left: "Expr"
    right: "Expr"


Expr = Union[VarExpr, ConstExpr, BinArithExpr]


@dataclass(frozen=True)
class CmpPred:
    op: str
    left: Expr
    right: Expr


@dataclass(frozen=True)
class NotPred:
    inner: "Pred"


@dataclass(frozen=True)
class AndPred:
    left: "Pred"
    right: "Pred"


@dataclass(frozen=True)
class AtPred:
    label: str


@dataclass(frozen=True)
class HaltedPred:
    pass


Pred = Union[CmpPred, NotPred, AndPred, AtPred, HaltedPred]


@dataclass(frozen=True)
class VarDecl:
    name: str
    width: int
    init_val: int


@dataclass(frozen=True)
class SkipStmt:
    label: Optional[str]


@dataclass(frozen=True)
class AssignStmt:
    label: Optional[str]
    target: str
    expr: Expr


@dataclass(frozen=True)
class NondetStmt:
    label: Optional[str]
    target: str


@dataclass(frozen=True)
class IfStmt:
    label: Optional[str]
    cond: Pred
    then_block: Tuple["Stmt", ...]
    else_block: Tuple["Stmt", ...]


@dataclass(frozen=True)
class WhileStmt:
    label: Optional[str]
    cond: Pred
    body: Tuple["Stmt", ...]


Stmt = Union[SkipStmt, AssignStmt, NondetStmt, IfStmt, WhileStmt]


@dataclass(frozen=True)
class WhileProgram:
    decls: Dict[str, VarDecl]
    body: Tuple[Stmt, ...]


@dataclass(frozen=True)
class LTLAtom:
    pred: Pred


@dataclass(frozen=True)
class LTLBool:
    val: bool


@dataclass(frozen=True)
class LTLNot:
    inner: "LTLFormula"


@dataclass(frozen=True)
class LTLAnd:
    left: "LTLFormula"
    right: "LTLFormula"


@dataclass(frozen=True)
class LTLOr:
    left: "LTLFormula"
    right: "LTLFormula"


@dataclass(frozen=True)
class LTLX:
    inner: "LTLFormula"


@dataclass(frozen=True)
class LTLF:
    inner: "LTLFormula"


@dataclass(frozen=True)
class LTLG:
    inner: "LTLFormula"


@dataclass(frozen=True)
class LTLU:
    left: "LTLFormula"
    right: "LTLFormula"


@dataclass(frozen=True)
class LTLR:
    left: "LTLFormula"
    right: "LTLFormula"


LTLFormula = Union[LTLAtom, LTLBool, LTLNot, LTLAnd, LTLOr, LTLX, LTLF, LTLG, LTLU, LTLR]


# =====================================================================
# PARSERS (.while e .prop)
# =====================================================================

WHILE_KEYWORDS = {"var", "begin", "end", "skip", "nondet", "if", "then", "else", "while", "do", "not", "and"}
PROP_KEYWORDS = {"check", "LTL", "at", "halted", "not", "and", "X", "F", "G", "U"}


def parse_expr(tz: Tokenizer, reserved: set) -> Expr:
    node = parse_atom_expr(tz, reserved)
    while tz.peek() is not None and tz.peek()[1] in ("+", "-"):
        _, op = tz.consume()
        right = parse_atom_expr(tz, reserved)
        node = BinArithExpr(op, node, right)
    return node


def parse_atom_expr(tz: Tokenizer, reserved: set) -> Expr:
    tok = tz.peek()
    if tok is None:
        raise ParseError("Expressão esperada.")
    kind, val = tok
    if val == "(":
        tz.consume("(")
        node = parse_expr(tz, reserved)
        tz.consume(")")
        return node
    if kind == "NUMBER":
        tz.consume()
        return ConstExpr(int(val))
    if kind == "IDENT" and val not in reserved:
        tz.consume()
        return VarExpr(val)
    raise ParseError(f"Token inválido na expressão: {val!r}")


def parse_state_pred(tz: Tokenizer, allow_temporal_atoms: bool) -> Pred:
    return parse_and_pred(tz, allow_temporal_atoms)


def parse_and_pred(tz: Tokenizer, allow_temporal_atoms: bool) -> Pred:
    node = parse_not_pred(tz, allow_temporal_atoms)
    while tz.match("and"):
        right = parse_not_pred(tz, allow_temporal_atoms)
        node = AndPred(node, right)
    return node


def parse_not_pred(tz: Tokenizer, allow_temporal_atoms: bool) -> Pred:
    if tz.match("not"):
        return NotPred(parse_not_pred(tz, allow_temporal_atoms))
    return parse_primary_pred(tz, allow_temporal_atoms)


def parse_primary_pred(tz: Tokenizer, allow_temporal_atoms: bool) -> Pred:
    tok = tz.peek()
    if tok is None:
        raise ParseError("Predicado esperado.")
    _, val = tok

    if val == "(":
        saved_pos = tz.pos
        try:
            tz.consume("(")
            pred = parse_state_pred(tz, allow_temporal_atoms)
            tz.consume(")")
            if tz.peek() is not None and tz.peek()[1] in ("=", "<", "+", "-"):
                raise ParseError("Backtrack para expressão aritmética")
            return pred
        except ParseError:
            tz.pos = saved_pos

    if allow_temporal_atoms and val == "halted":
        tz.consume("halted")
        return HaltedPred()

    if allow_temporal_atoms and val == "at":
        tz.consume("at")
        tz.consume("(")
        _, lbl = tz.consume(expected_kind="IDENT")
        tz.consume(")")
        return AtPred(lbl)

    reserved = PROP_KEYWORDS if allow_temporal_atoms else WHILE_KEYWORDS
    left = parse_expr(tz, reserved)
    tok_op = tz.peek()
    if tok_op is None or tok_op[1] not in ("=", "<"):
        raise ParseError(f"Esperado '=' ou '<' após expressão, encontrado {tok_op}")
    _, op = tz.consume()
    right = parse_expr(tz, reserved)
    return CmpPred(op, left, right)


def parse_while_program(source: str) -> WhileProgram:
    tz = Tokenizer(source)
    decls: Dict[str, VarDecl] = {}

    while tz.peek() is not None and tz.peek()[1] == "var":
        tz.consume("var")
        _, name = tz.consume(expected_kind="IDENT")
        if name in WHILE_KEYWORDS:
            raise ParseError(f"Identificador reservado: {name}")
        if name in decls:
            raise TypeCheckError(f"Variável duplicada: {name}")
        tz.consume(":")
        _, w_str = tz.consume(expected_kind="NUMBER")
        width = int(w_str)
        if width <= 0:
            raise TypeCheckError(f"Largura deve ser positiva: {width}")
        tz.consume("=")
        _, init_str = tz.consume(expected_kind="NUMBER")
        init_val = int(init_str)
        if init_val < 0 or init_val >= (1 << width):
            raise TypeCheckError(f"Valor inicial {init_val} não cabe em {width} bits.")
        tz.consume(";")
        decls[name] = VarDecl(name, width, init_val)

    tz.consume("begin")
    body = parse_block(tz, end_tokens={"end"})
    tz.consume("end")
    if tz.peek() is not None:
        raise ParseError(f"Tokens inesperados após 'end': {tz.peek()}")

    prog = WhileProgram(decls, tuple(body))
    typecheck_while(prog)
    return prog


def parse_block(tz: Tokenizer, end_tokens: set) -> List[Stmt]:
    stmts: List[Stmt] = []
    if tz.peek() is not None and tz.peek()[1] in end_tokens:
        return stmts

    stmts.append(parse_statement(tz))
    while tz.match(";"):
        if tz.peek() is not None and tz.peek()[1] in end_tokens:
            break
        stmts.append(parse_statement(tz))
    return stmts


def parse_statement(tz: Tokenizer) -> Stmt:
    label: Optional[str] = None
    if (
        tz.pos + 1 < len(tz.tokens)
        and tz.tokens[tz.pos][0] == "IDENT"
        and tz.tokens[tz.pos][1] not in WHILE_KEYWORDS
        and tz.tokens[tz.pos + 1][1] == ":"
    ):
        _, label = tz.consume(expected_kind="IDENT")
        tz.consume(":")

    tok = tz.peek()
    if tok is None:
        raise ParseError("Instrução esperada.")
    _, val = tok

    if val == "skip":
        tz.consume("skip")
        return SkipStmt(label)

    if val == "if":
        tz.consume("if")
        cond = parse_state_pred(tz, allow_temporal_atoms=False)
        tz.consume("then")
        then_b = parse_block(tz, end_tokens={"else"})
        tz.consume("else")
        else_b = parse_block(tz, end_tokens={"end"})
        tz.consume("end")
        return IfStmt(label, cond, tuple(then_b), tuple(else_b))

    if val == "while":
        tz.consume("while")
        cond = parse_state_pred(tz, allow_temporal_atoms=False)
        tz.consume("do")
        body = parse_block(tz, end_tokens={"end"})
        tz.consume("end")
        return WhileStmt(label, cond, tuple(body))

    _, target = tz.consume(expected_kind="IDENT")
    if target in WHILE_KEYWORDS:
        raise ParseError(f"Instrução inválida: {target}")
    tz.consume(":=")
    if tz.match("nondet"):
        tz.consume("(")
        tz.consume(")")
        return NondetStmt(label, target)

    expr = parse_expr(tz, WHILE_KEYWORDS)
    return AssignStmt(label, target, expr)


def parse_prop_file(source: str, prog: WhileProgram, label_map: Dict[str, int]) -> List[LTLFormula]:
    tz = Tokenizer(source)
    checks: List[LTLFormula] = []
    if tz.peek() is None:
        raise ParseError("Ficheiro .prop vazio.")

    while tz.peek() is not None:
        tz.consume("check")
        tz.consume("LTL")
        formula = parse_ltl_and(tz)
        tz.consume(";")
        typecheck_ltl(formula, prog, label_map)
        checks.append(formula)
    return checks


def parse_ltl_and(tz: Tokenizer) -> LTLFormula:
    node = parse_ltl_until(tz)
    while tz.match("and"):
        right = parse_ltl_until(tz)
        node = LTLAnd(node, right)
    return node


def parse_ltl_until(tz: Tokenizer) -> LTLFormula:
    node = parse_ltl_unary(tz)
    while tz.match("U"):
        right = parse_ltl_unary(tz)
        node = LTLU(node, right)
    return node


def parse_ltl_unary(tz: Tokenizer) -> LTLFormula:
    if tz.match("not"):
        return LTLNot(parse_ltl_unary(tz))
    if tz.match("X"):
        return LTLX(parse_ltl_unary(tz))
    if tz.match("F"):
        return LTLF(parse_ltl_unary(tz))
    if tz.match("G"):
        return LTLG(parse_ltl_unary(tz))
    return parse_ltl_primary(tz)


def parse_ltl_primary(tz: Tokenizer) -> LTLFormula:
    tok = tz.peek()
    if tok is None:
        raise ParseError("Fórmula LTL esperada.")

    if tok[1] == "(":
        saved_pos = tz.pos
        try:
            tz.consume("(")
            inner = parse_ltl_and(tz)
            tz.consume(")")
            if tz.peek() is not None and tz.peek()[1] in ("=", "<", "+", "-"):
                raise ParseError("Backtrack para predicado atómico")
            return inner
        except ParseError:
            tz.pos = saved_pos

    pred = parse_primary_pred(tz, allow_temporal_atoms=True)
    return LTLAtom(pred)


# =====================================================================
# TYPE CHECKING
# =====================================================================

def check_expr_type(expr: Expr, decls: Dict[str, VarDecl]) -> Optional[int]:
    if isinstance(expr, VarExpr):
        if expr.name not in decls:
            raise TypeCheckError(f"Variável desconhecida: {expr.name}")
        return decls[expr.name].width
    if isinstance(expr, ConstExpr):
        if expr.value < 0:
            raise TypeCheckError(f"Constante negativa: {expr.value}")
        return None
    if isinstance(expr, BinArithExpr):
        lw = check_expr_type(expr.left, decls)
        rw = check_expr_type(expr.right, decls)
        if lw is not None and rw is not None and lw != rw:
            raise TypeCheckError(f"Larguras incompatíveis: {lw} vs {rw}")
        width = lw if lw is not None else rw
        if width is not None:
            check_const_fits(expr.left, width)
            check_const_fits(expr.right, width)
        return width
    raise TypeCheckError("Expressão inválida")


def check_const_fits(expr: Expr, width: int):
    if isinstance(expr, ConstExpr):
        if expr.value < 0 or expr.value >= (1 << width):
            raise TypeCheckError(f"Constante {expr.value} não cabe em {width} bits.")
    elif isinstance(expr, BinArithExpr):
        check_const_fits(expr.left, width)
        check_const_fits(expr.right, width)


def check_pred_type(pred: Pred, decls: Dict[str, VarDecl], label_map: Optional[Dict[str, int]]):
    if isinstance(pred, CmpPred):
        lw = check_expr_type(pred.left, decls)
        rw = check_expr_type(pred.right, decls)
        if lw is not None and rw is not None and lw != rw:
            raise TypeCheckError(f"Larguras incompatíveis na comparação: {lw} vs {rw}")
        width = lw if lw is not None else rw
        if width is not None:
            check_const_fits(pred.left, width)
            check_const_fits(pred.right, width)
    elif isinstance(pred, NotPred):
        check_pred_type(pred.inner, decls, label_map)
    elif isinstance(pred, AndPred):
        check_pred_type(pred.left, decls, label_map)
        check_pred_type(pred.right, decls, label_map)
    elif isinstance(pred, AtPred):
        if label_map is None or pred.label not in label_map:
            raise TypeCheckError(f"Label desconhecida: {pred.label}")
    elif isinstance(pred, HaltedPred):
        pass


def typecheck_while(prog: WhileProgram):
    seen_labels = set()

    def walk(stmts: Tuple[Stmt, ...]):
        for st in stmts:
            if st.label is not None:
                if st.label in seen_labels:
                    raise TypeCheckError(f"Label duplicada: {st.label}")
                seen_labels.add(st.label)

            if isinstance(st, SkipStmt):
                pass
            elif isinstance(st, NondetStmt):
                if st.target not in prog.decls:
                    raise TypeCheckError(f"Variável desconhecida: {st.target}")
            elif isinstance(st, AssignStmt):
                if st.target not in prog.decls:
                    raise TypeCheckError(f"Variável desconhecida: {st.target}")
                target_w = prog.decls[st.target].width
                ew = check_expr_type(st.expr, prog.decls)
                if ew is not None and ew != target_w:
                    raise TypeCheckError(f"Largura incompatível na atribuição a {st.target}")
                check_const_fits(st.expr, target_w)
            elif isinstance(st, IfStmt):
                check_pred_type(st.cond, prog.decls, None)
                walk(st.then_block)
                walk(st.else_block)
            elif isinstance(st, WhileStmt):
                check_pred_type(st.cond, prog.decls, None)
                walk(st.body)

    walk(prog.body)


def typecheck_ltl(f: LTLFormula, prog: WhileProgram, label_map: Dict[str, int]):
    if isinstance(f, LTLAtom):
        check_pred_type(f.pred, prog.decls, label_map)
    elif isinstance(f, (LTLNot, LTLX, LTLF, LTLG)):
        typecheck_ltl(f.inner, prog, label_map)
    elif isinstance(f, (LTLAnd, LTLOr, LTLU, LTLR)):
        typecheck_ltl(f.left, prog, label_map)
        typecheck_ltl(f.right, prog, label_map)


# =====================================================================
# GRAFO DE CONTROLO (CFG)
# =====================================================================

@dataclass
class CFGNode:
    pc: int
    kind: str
    target: Optional[str] = None
    expr: Optional[Expr] = None
    cond: Optional[Pred] = None
    next_pc: Optional[int] = None
    true_pc: Optional[int] = None
    false_pc: Optional[int] = None


def build_cfg(prog: WhileProgram) -> Tuple[List[CFGNode], int, Dict[str, int], Dict[int, str]]:
    nodes: List[CFGNode] = []
    label_to_pc: Dict[str, int] = {}
    pc_to_label: Dict[int, str] = {}
    pending_labels: List[str] = []

    def alloc_node(kind: str, **kwargs) -> int:
        pc = len(nodes)
        nodes.append(CFGNode(pc=pc, kind=kind, **kwargs))
        for lbl in pending_labels:
            label_to_pc[lbl] = pc
            if pc not in pc_to_label:
                pc_to_label[pc] = lbl
        pending_labels.clear()
        return pc

    HALT_SENTINEL = -999

    def compile_stmts(stmts: Tuple[Stmt, ...], fallthrough: int) -> int:
        if not stmts:
            return fallthrough

        stmt_entries: List[int] = []
        stmt_exits: List[List[Tuple[int, str]]] = []

        for st in stmts:
            if st.label is not None:
                pending_labels.append(st.label)

            exits: List[Tuple[int, str]] = []
            if isinstance(st, SkipStmt):
                pc = alloc_node("skip")
                entry = pc
                exits.append((pc, "next_pc"))

            elif isinstance(st, AssignStmt):
                pc = alloc_node("assign", target=st.target, expr=st.expr)
                entry = pc
                exits.append((pc, "next_pc"))

            elif isinstance(st, NondetStmt):
                pc = alloc_node("nondet", target=st.target)
                entry = pc
                exits.append((pc, "next_pc"))

            elif isinstance(st, IfStmt):
                cond_pc = alloc_node("branch", cond=st.cond)
                entry = cond_pc

                TEMP_EXIT = -1
                then_entry = compile_stmts(st.then_block, TEMP_EXIT)
                if then_entry == TEMP_EXIT:
                    exits.append((cond_pc, "true_pc"))
                else:
                    nodes[cond_pc].true_pc = then_entry
                    for n in nodes:
                        if n.next_pc == TEMP_EXIT:
                            n.next_pc = None
                            exits.append((n.pc, "next_pc"))
                        if n.true_pc == TEMP_EXIT:
                            n.true_pc = None
                            exits.append((n.pc, "true_pc"))
                        if n.false_pc == TEMP_EXIT:
                            n.false_pc = None
                            exits.append((n.pc, "false_pc"))

                else_entry = compile_stmts(st.else_block, TEMP_EXIT)
                if else_entry == TEMP_EXIT:
                    exits.append((cond_pc, "false_pc"))
                else:
                    nodes[cond_pc].false_pc = else_entry
                    for n in nodes:
                        if n.next_pc == TEMP_EXIT:
                            n.next_pc = None
                            exits.append((n.pc, "next_pc"))
                        if n.true_pc == TEMP_EXIT:
                            n.true_pc = None
                            exits.append((n.pc, "true_pc"))
                        if n.false_pc == TEMP_EXIT:
                            n.false_pc = None
                            exits.append((n.pc, "false_pc"))

            elif isinstance(st, WhileStmt):
                cond_pc = alloc_node("branch", cond=st.cond)
                entry = cond_pc
                exits.append((cond_pc, "false_pc"))
                body_entry = compile_stmts(st.body, cond_pc)
                nodes[cond_pc].true_pc = body_entry

            stmt_entries.append(entry)
            stmt_exits.append(exits)

        for i in range(len(stmts)):
            target_pc = stmt_entries[i + 1] if i + 1 < len(stmts) else fallthrough
            for node_pc, attr in stmt_exits[i]:
                setattr(nodes[node_pc], attr, target_pc)

        return stmt_entries[0]

    entry_pc = compile_stmts(prog.body, HALT_SENTINEL)
    halt_pc = alloc_node("halt")
    nodes[halt_pc].next_pc = halt_pc
    pc_to_label[halt_pc] = "HALT"

    if entry_pc == HALT_SENTINEL:
        entry_pc = halt_pc
    for n in nodes:
        if n.next_pc == HALT_SENTINEL:
            n.next_pc = halt_pc
        if n.true_pc == HALT_SENTINEL:
            n.true_pc = halt_pc
        if n.false_pc == HALT_SENTINEL:
            n.false_pc = halt_pc

    return nodes, entry_pc, label_to_pc, pc_to_label


# =====================================================================
# FORMA NORMAL POSITIVA (PNF) PARA LTL
# =====================================================================

def to_pnf(formula: LTLFormula, negated: bool = False) -> LTLFormula:
    if isinstance(formula, LTLNot):
        return to_pnf(formula.inner, not negated)

    if isinstance(formula, LTLBool):
        return LTLBool(not formula.val if negated else formula.val)

    if isinstance(formula, LTLAtom):
        return LTLNot(formula) if negated else formula

    if isinstance(formula, LTLAnd):
        if negated:
            return LTLOr(to_pnf(formula.left, True), to_pnf(formula.right, True))
        return LTLAnd(to_pnf(formula.left, False), to_pnf(formula.right, False))

    if isinstance(formula, LTLOr):
        if negated:
            return LTLAnd(to_pnf(formula.left, True), to_pnf(formula.right, True))
        return LTLOr(to_pnf(formula.left, False), to_pnf(formula.right, False))

    if isinstance(formula, LTLX):
        return LTLX(to_pnf(formula.inner, negated))

    if isinstance(formula, LTLF):
        if negated:
            return LTLR(LTLBool(False), to_pnf(formula.inner, True))
        return LTLU(LTLBool(True), to_pnf(formula.inner, False))

    if isinstance(formula, LTLG):
        if negated:
            return LTLU(LTLBool(True), to_pnf(formula.inner, True))
        return LTLR(LTLBool(False), to_pnf(formula.inner, False))

    if isinstance(formula, LTLU):
        if negated:
            return LTLR(to_pnf(formula.left, True), to_pnf(formula.right, True))
        return LTLU(to_pnf(formula.left, False), to_pnf(formula.right, False))

    if isinstance(formula, LTLR):
        if negated:
            return LTLU(to_pnf(formula.left, True), to_pnf(formula.right, True))
        return LTLR(to_pnf(formula.left, False), to_pnf(formula.right, False))

    raise ValueError(f"Operador LTL desconhecido: {formula}")


# =====================================================================
# CODIFICAÇÃO BMC + LATVALA ET AL. (SECÇÃO 3)
# =====================================================================

class BoundedModelChecker:
    def __init__(self, prog: WhileProgram, nodes: List[CFGNode], entry_pc: int, label_to_pc: Dict[str, int]):
        self.prog = prog
        self.nodes = nodes
        self.entry_pc = entry_pc
        self.label_to_pc = label_to_pc
        self.halt_pc = len(nodes) - 1
        self.num_pcs = len(nodes)
        self.pc_width = max(1, (self.num_pcs - 1).bit_length())

    def _infer_width(self, expr: Expr, default_w: int) -> int:
        if isinstance(expr, VarExpr):
            return self.prog.decls[expr.name].width
        if isinstance(expr, BinArithExpr):
            if isinstance(expr.left, VarExpr):
                return self.prog.decls[expr.left.name].width
            if isinstance(expr.right, VarExpr):
                return self.prog.decls[expr.right.name].width
            w_left = self._infer_width(expr.left, -1)
            if w_left != -1:
                return w_left
            return self._infer_width(expr.right, default_w)
        return default_w

    def encode_expr(self, bb: BitBlaster, expr: Expr, env: Dict[str, List[int]], width: int) -> List[int]:
        if isinstance(expr, VarExpr):
            return env[expr.name]
        if isinstance(expr, ConstExpr):
            return bb.bv_const(expr.value, width)
        if isinstance(expr, BinArithExpr):
            w = self._infer_width(expr, width)
            l_bv = self.encode_expr(bb, expr.left, env, w)
            r_bv = self.encode_expr(bb, expr.right, env, w)
            if expr.op == "+":
                return bb.bv_add(l_bv, r_bv)
            return bb.bv_sub(l_bv, r_bv)
        raise ValueError("Expressão inválida")

    def encode_pred(self, bb: BitBlaster, pred: Pred, pc_bv: List[int], env: Dict[str, List[int]]) -> int:
        if isinstance(pred, HaltedPred):
            return bb.bv_eq(pc_bv, bb.bv_const(self.halt_pc, self.pc_width))
        if isinstance(pred, AtPred):
            target_pc = self.label_to_pc[pred.label]
            return bb.bv_eq(pc_bv, bb.bv_const(target_pc, self.pc_width))
        if isinstance(pred, NotPred):
            return bb.not_gate(self.encode_pred(bb, pred.inner, pc_bv, env))
        if isinstance(pred, AndPred):
            l = self.encode_pred(bb, pred.left, pc_bv, env)
            r = self.encode_pred(bb, pred.right, pc_bv, env)
            return bb.and_gate(l, r)
        if isinstance(pred, CmpPred):
            w = self._infer_width(pred.left, self._infer_width(pred.right, 0))
            if w == 0:
                # Sem contexto tipado, usar a menor largura comum aos literais.
                def literal_width(expr):
                    if isinstance(expr, ConstExpr):
                        return max(1, expr.value.bit_length())
                    return max(literal_width(expr.left), literal_width(expr.right))

                w = max(literal_width(pred.left), literal_width(pred.right))
            l_bv = self.encode_expr(bb, pred.left, env, w)
            r_bv = self.encode_expr(bb, pred.right, env, w)
            if pred.op == "=":
                return bb.bv_eq(l_bv, r_bv)
            return bb.bv_ult(l_bv, r_bv)
        raise ValueError("Predicado inválido")

    def encode_valid_pc(self, bb: BitBlaster, pc_bv: List[int]) -> int:
        max_pc_bv = bb.bv_const(self.num_pcs - 1, self.pc_width)
        return bb.bv_ule(pc_bv, max_pc_bv)

    def encode_init(self, bb: BitBlaster, pc_0: List[int], env_0: Dict[str, List[int]]) -> int:
        conjs = [
            self.encode_valid_pc(bb, pc_0),
            bb.bv_eq(pc_0, bb.bv_const(self.entry_pc, self.pc_width)),
        ]
        for name, decl in self.prog.decls.items():
            conjs.append(bb.bv_eq(env_0[name], bb.bv_const(decl.init_val, decl.width)))
        return bb.and_all(conjs)

    def encode_transition(
        self,
        bb: BitBlaster,
        pc_t: List[int],
        env_t: Dict[str, List[int]],
        pc_next: List[int],
        env_next: Dict[str, List[int]],
    ) -> int:
        trans_rules = [self.encode_valid_pc(bb, pc_next)]

        for node in self.nodes:
            at_node = bb.bv_eq(pc_t, bb.bv_const(node.pc, self.pc_width))
            effects = []

            if node.kind in ("skip", "halt"):
                effects.append(bb.bv_eq(pc_next, bb.bv_const(node.next_pc, self.pc_width)))
                for v in self.prog.decls:
                    effects.append(bb.bv_eq(env_next[v], env_t[v]))

            elif node.kind == "assign":
                effects.append(bb.bv_eq(pc_next, bb.bv_const(node.next_pc, self.pc_width)))
                w = self.prog.decls[node.target].width
                rhs_bv = self.encode_expr(bb, node.expr, env_t, w)
                effects.append(bb.bv_eq(env_next[node.target], rhs_bv))
                for v in self.prog.decls:
                    if v != node.target:
                        effects.append(bb.bv_eq(env_next[v], env_t[v]))

            elif node.kind == "nondet":
                effects.append(bb.bv_eq(pc_next, bb.bv_const(node.next_pc, self.pc_width)))
                for v in self.prog.decls:
                    if v != node.target:
                        effects.append(bb.bv_eq(env_next[v], env_t[v]))

            elif node.kind == "branch":
                cond_lit = self.encode_pred(bb, node.cond, pc_t, env_t)
                t_pc_bv = bb.bv_const(node.true_pc, self.pc_width)
                f_pc_bv = bb.bv_const(node.false_pc, self.pc_width)
                chosen_pc = bb.bv_ite(cond_lit, t_pc_bv, f_pc_bv)
                effects.append(bb.bv_eq(pc_next, chosen_pc))
                for v in self.prog.decls:
                    effects.append(bb.bv_eq(env_next[v], env_t[v]))

            trans_rules.append(bb.implies_gate(at_node, bb.and_all(effects)))

        return bb.and_all(trans_rules)

    def encode_ltl_at_bound(
        self,
        bb: BitBlaster,
        neg_phi_pnf: LTLFormula,
        k: int,
        pcs: List[List[int]],
        envs: List[Dict[str, List[int]]],
    ) -> Tuple[int, List[int]]:
        l_vars: Dict[int, int] = {}
        c_vars: Dict[int, int] = {1: bb.const_false()}
        loop_conjs: List[int] = []

        for j in range(1, k + 1):
            l_j = bb.new_var()
            l_vars[j] = l_j

            state_eqs = [bb.bv_eq(pcs[j - 1], pcs[k])]
            for v in self.prog.decls:
                state_eqs.append(bb.bv_eq(envs[j - 1][v], envs[k][v]))
            loop_conjs.append(bb.implies_gate(l_j, bb.and_all(state_eqs)))
            loop_conjs.append(bb.implies_gate(c_vars[j], bb.not_gate(l_j)))

            c_next = bb.new_var()
            c_vars[j + 1] = c_next
            loop_conjs.append(bb.iff_gate(c_next, bb.or_gate(c_vars[j], l_j)))

        memo: Dict[Tuple[LTLFormula, int], int] = {}

        def eval_f(f: LTLFormula, i: int) -> int:
            key = (f, i)
            if key in memo:
                return memo[key]

            if isinstance(f, LTLBool):
                res = bb.const_true() if f.val else bb.const_false()

            elif isinstance(f, LTLAtom):
                res = self.encode_pred(bb, f.pred, pcs[i], envs[i])

            elif isinstance(f, LTLNot):
                assert isinstance(f.inner, LTLAtom)
                res = bb.not_gate(self.encode_pred(bb, f.inner.pred, pcs[i], envs[i]))

            elif isinstance(f, LTLAnd):
                res = bb.and_gate(eval_f(f.left, i), eval_f(f.right, i))

            elif isinstance(f, LTLOr):
                res = bb.or_gate(eval_f(f.left, i), eval_f(f.right, i))

            elif isinstance(f, LTLX):
                if i < k:
                    res = eval_f(f.inner, i + 1)
                else:
                    terms = [bb.and_gate(l_vars[j], eval_f(f.inner, j)) for j in range(1, k + 1)]
                    res = bb.or_all(terms)

            elif isinstance(f, LTLU):
                if i < k:
                    p_i = eval_f(f.left, i)
                    q_i = eval_f(f.right, i)
                    res = bb.or_gate(q_i, bb.and_gate(p_i, eval_f(f, i + 1)))
                else:
                    aux_u: Dict[int, int] = {k + 1: bb.const_false()}
                    for idx in range(k, 0, -1):
                        p_idx = eval_f(f.left, idx)
                        q_idx = eval_f(f.right, idx)
                        aux_u[idx] = bb.or_gate(q_idx, bb.and_gate(p_idx, aux_u[idx + 1]))

                    p_k = eval_f(f.left, k)
                    q_k = eval_f(f.right, k)
                    loop_disj = bb.or_all([bb.and_gate(l_vars[j], aux_u[j]) for j in range(1, k + 1)])
                    res = bb.or_gate(q_k, bb.and_gate(p_k, loop_disj))

            elif isinstance(f, LTLR):
                if i < k:
                    p_i = eval_f(f.left, i)
                    q_i = eval_f(f.right, i)
                    res = bb.and_gate(q_i, bb.or_gate(p_i, eval_f(f, i + 1)))
                else:
                    aux_r: Dict[int, int] = {k + 1: bb.const_true()}
                    for idx in range(k, 0, -1):
                        p_idx = eval_f(f.left, idx)
                        q_idx = eval_f(f.right, idx)
                        aux_r[idx] = bb.and_gate(q_idx, bb.or_gate(p_idx, aux_r[idx + 1]))

                    p_k = eval_f(f.left, k)
                    q_k = eval_f(f.right, k)
                    loop_disj = bb.or_all([bb.and_gate(l_vars[j], aux_r[j]) for j in range(1, k + 1)])
                    res = bb.and_gate(q_k, bb.or_gate(p_k, loop_disj))

            else:
                raise ValueError(f"Operador LTL não suportado: {f}")

            memo[key] = res
            return res

        root_ltl = eval_f(neg_phi_pnf, 0)
        full_ltl = bb.and_all(loop_conjs + [root_ltl])
        return full_ltl, [l_vars[j] for j in range(1, k + 1)]

    def check_property(
        self, formula: LTLFormula, max_bound: int
    ) -> Optional[Tuple[int, Optional[int], List[Tuple[int, Dict[str, int]]]]]:
        neg_pnf = to_pnf(formula, negated=True)
        solver = DPLLSolver()

        for k in range(1, max_bound + 1):
            bb = BitBlaster()
            pcs = [bb.new_bv(self.pc_width) for _ in range(k + 1)]
            envs = [
                {name: bb.new_bv(decl.width) for name, decl in self.prog.decls.items()}
                for _ in range(k + 1)
            ]

            formula_parts = [self.encode_init(bb, pcs[0], envs[0])]
            for t in range(k):
                formula_parts.append(self.encode_transition(bb, pcs[t], envs[t], pcs[t + 1], envs[t + 1]))

            ltl_lit, l_vars = self.encode_ltl_at_bound(bb, neg_pnf, k, pcs, envs)
            formula_parts.append(ltl_lit)

            bb.assert_true(bb.and_all(formula_parts))

            model = solver.solve(bb.clauses, bb.next_var - 1)
            if model is not None:
                trace = []
                for t in range(k + 1):
                    pc_val = bb.decode_bv(pcs[t], model)
                    var_vals = {name: bb.decode_bv(envs[t][name], model) for name in self.prog.decls}
                    trace.append((pc_val, var_vals))

                loop_entry: Optional[int] = None
                for idx, l_lit in enumerate(l_vars, start=1):
                    if l_lit in model:
                        loop_entry = idx
                        break

                return k, loop_entry, trace

        return None


# =====================================================================
# EXECUÇÃO CLI
# =====================================================================

def format_pc(pc_val: int, pc_to_label: Dict[int, str]) -> str:
    if pc_val in pc_to_label:
        return pc_to_label[pc_val]
    return f"0x{pc_val:02x}"


def main():
    parser = argparse.ArgumentParser(description="muBMC - Bounded Model Checker")
    parser.add_argument("program", help="Ficheiro .while")
    parser.add_argument("properties", help="Ficheiro .prop")
    parser.add_argument("--max-bound", type=int, required=True, help="Limite máximo de profundidade K")
    args = parser.parse_args()

    if args.max_bound < 1:
        sys.exit("Erro: --max-bound deve ser positivo.")

    with open(args.program, "r", encoding="utf-8") as f:
        prog_src = f.read()
    with open(args.properties, "r", encoding="utf-8") as f:
        prop_src = f.read()

    prog = parse_while_program(prog_src)
    nodes, entry_pc, label_to_pc, pc_to_label = build_cfg(prog)
    checks = parse_prop_file(prop_src, prog, label_to_pc)

    bmc = BoundedModelChecker(prog, nodes, entry_pc, label_to_pc)

    for formula in checks:
        result = bmc.check_property(formula, args.max_bound)
        if result is None:
            print(f"LTL NO COUNTEREXAMPLE UP TO {args.max_bound}")
        else:
            _, loop_entry, trace = result
            print("LTL COUNTEREXAMPLE")
            for t, (pc_val, var_vals) in enumerate(trace):
                pc_str = format_pc(pc_val, pc_to_label)
                vars_str = " ".join(f"{name}={val}" for name, val in var_vals.items())
                if vars_str:
                    print(f"t={t} pc={pc_str} {vars_str}", file=sys.stderr)
                else:
                    print(f"t={t} pc={pc_str}", file=sys.stderr)
            if loop_entry is not None:
                print(f"loop={loop_entry}", file=sys.stderr)


if __name__ == "__main__":
    main()
