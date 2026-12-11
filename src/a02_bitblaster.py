import re
import sys

try:
    from a01_dpll import DPLLSolver
except ImportError:
    from collections import Counter

    sys.setrecursionlimit(100000)

    class DPLLSolver:
        def __init__(self):
            self.calls = 0

        def solve(self, clauses, num_vars=0):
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

        def _simplify(self, clauses, lit):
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

        def _dpll(self, clauses, assignment):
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
    """Biblioteca de Bit-Blasting utilizada pelo A03 (muBMC) e testes de circuitos."""

    def __init__(self, width=None):
        self.default_width = width
        self.next_var = 1
        self.clauses = []
        self._true_var = None
        self._false_var = None

    def new_var(self):
        v = self.next_var
        self.next_var += 1
        return v

    def add_clause(self, clause):
        self.clauses.append(clause)

    def assert_true(self, lit):
        self.add_clause([lit])

    def assert_false(self, lit):
        self.add_clause([-lit])

    def const_true(self):
        if self._true_var is None:
            self._true_var = self.new_var()
            self.add_clause([self._true_var])
        return self._true_var

    def const_false(self):
        if self._false_var is None:
            self._false_var = self.new_var()
            self.add_clause([-self._false_var])
        return self._false_var

    def not_gate(self, a):
        return -a

    def and_gate(self, a, b):
        if a == b:
            return a
        if a == -b:
            return self.const_false()
        c = self.new_var()
        self.add_clause([-c, a])
        self.add_clause([-c, b])
        self.add_clause([-a, -b, c])
        return c

    def or_gate(self, a, b):
        if a == b:
            return a
        if a == -b:
            return self.const_true()
        c = self.new_var()
        self.add_clause([-a, c])
        self.add_clause([-b, c])
        self.add_clause([-c, a, b])
        return c

    def xor_gate(self, a, b):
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

    def eq_gate(self, a, b):
        return self.not_gate(self.xor_gate(a, b))

    def implies_gate(self, a, b):
        return self.or_gate(self.not_gate(a), b)

    def iff_gate(self, a, b):
        return self.eq_gate(a, b)

    def and_all(self, lits):
        lits = list(lits)
        if not lits:
            return self.const_true()
        res = lits[0]
        for l in lits[1:]:
            res = self.and_gate(res, l)
        return res

    def or_all(self, lits):
        lits = list(lits)
        if not lits:
            return self.const_false()
        res = lits[0]
        for l in lits[1:]:
            res = self.or_gate(res, l)
        return res

    def _resolve_width(self, width):
        w = width if width is not None else self.default_width
        if w is None or w <= 0:
            raise ValueError("Largura do bit-vector deve ser positiva.")
        return w

    def new_bv(self, width=None):
        w = self._resolve_width(width)
        return [self.new_var() for _ in range(w)]

    def bv_const(self, val, width=None):
        w = self._resolve_width(width)
        return [self.const_true() if (val >> i) & 1 else self.const_false() for i in range(w)]

    def bv_not(self, x):
        return [self.not_gate(xi) for xi in x]

    def bv_ite(self, cond, bv_true, bv_false):
        assert len(bv_true) == len(bv_false)
        res = []
        not_c = self.not_gate(cond)
        for t_bit, f_bit in zip(bv_true, bv_false):
            p1 = self.and_gate(cond, t_bit)
            p2 = self.and_gate(not_c, f_bit)
            res.append(self.or_gate(p1, p2))
        return res

    def bv_add(self, x, y, cin=None):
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

    def bv_sub(self, x, y):
        assert len(x) == len(y)
        return self.bv_add(x, self.bv_not(y), cin=self.const_true())

    def bv_eq(self, x, y):
        assert len(x) == len(y)
        return self.and_all([self.eq_gate(xi, yi) for xi, yi in zip(x, y)])

    def bv_neq(self, x, y):
        return self.not_gate(self.bv_eq(x, y))

    def bv_ult(self, x, y):
        assert len(x) == len(y)
        c = self.const_true()
        for xi, yi in zip(x, y):
            not_y = self.not_gate(yi)
            term1 = self.and_gate(xi, not_y)
            xor_term = self.xor_gate(xi, not_y)
            term2 = self.and_gate(c, xor_term)
            c = self.or_gate(term1, term2)
        return self.not_gate(c)

    def bv_ule(self, x, y):
        return self.or_gate(self.bv_ult(x, y), self.bv_eq(x, y))

    def decode_bv(self, bv, model):
        val = 0
        for idx, lit in enumerate(bv):
            if lit in model:
                val |= (1 << idx)
        return val


# =====================================================================
# Execução autónoma para o Codeboard/Yoda (A02) usando o DPLL do A01
# =====================================================================
def run_a02_cli():
    sys.setrecursionlimit(1000000)

    class Fail(Exception):
        pass

    lines = [l.strip() for l in sys.stdin.read().split("\n") if l.strip()]
    W = 8
    if lines and re.fullmatch(r"\d+", lines[0]):
        W = max(1, int(lines[0]))
        lines = lines[1:]

    clauses = [[1]]
    nv = [1]
    vecs = {}
    bools = {}
    order = []

    def new():
        nv[0] += 1
        return nv[0]

    def AND(a, b):
        if a == -1 or b == -1 or a == -b:
            return -1
        if a == 1:
            return b
        if b == 1 or a == b:
            return a
        o = new()
        clauses.extend([[-o, a], [-o, b], [o, -a, -b]])
        return o

    def OR(a, b):
        return -AND(-a, -b)

    def XOR(a, b):
        if a == 1:
            return -b
        if a == -1:
            return b
        if b == 1:
            return -a
        if b == -1:
            return a
        if a == b:
            return -1
        if a == -b:
            return 1
        o = new()
        clauses.extend([[-o, a, b], [-o, -a, -b], [o, -a, b], [o, a, -b]])
        return o

    def MUX(c, x, y):
        return OR(AND(c, x), AND(-c, y))

    def fit(a, n):
        return a + [-1] * (n - len(a))

    def pad2(a, b):
        n = max(len(a), len(b))
        return fit(a, n), fit(b, n)

    def bitw(f, a, b):
        a, b = pad2(a, b)
        return [f(x, y) for x, y in zip(a, b)]

    def add(a, b, c=-1):
        r = []
        for x, y in zip(a, b):
            t = XOR(x, y)
            r.append(XOR(t, c))
            c = OR(AND(x, y), AND(t, c))
        return r, c

    def eq(a, b):
        r = 1
        for x, y in zip(a, b):
            r = AND(r, -XOR(x, y))
        return r

    def ult(a, b):
        return -add(a, [-x for x in b], 1)[1]

    def nonzero(a):
        r = -1
        for x in a:
            r = OR(r, x)
        return r

    def mul(a, b):
        n = len(a)
        acc = [-1] * n
        for s in range(n):
            row = ([-1] * s + [AND(b[s], x) for x in a])[:n]
            acc = add(acc, row)[0]
        return acc

    def div(a, b):
        n = len(a)
        q = [new() for _ in range(n)]
        r = [new() for _ in range(n)]
        nz = nonzero(b)
        # O produto e o resto cabem em 2n bits. Preservar os bits altos
        # impede que um quociente incorreto satisfaça a igualdade por overflow.
        wide = 2 * n
        product = mul(fit(q, wide), fit(b, wide))
        total = add(product, fit(r, wide))[0]
        clauses.append([-nz, eq(total, fit(a, wide))])
        clauses.append([-nz, ult(r, b)])
        return q

    def shift(a, b, left):
        n = len(a)
        res = a
        for s, bit in enumerate(b):
            amt = 1 << s
            if amt >= n:
                sh = [-1] * n
            elif left:
                sh = [-1] * amt + res[: n - amt]
            else:
                sh = res[amt:] + [-1] * amt
            res = [MUX(bit, x, y) for x, y in zip(sh, res)]
        return res

    def const(n, w):
        return [1 if (n >> i) & 1 else -1 for i in range(w)]

    def vec(name):
        if name not in vecs:
            vecs[name] = [new() for _ in range(W)]
            order.append(("v", name))
        return vecs[name]

    def boolvar(name):
        if name not in bools:
            bools[name] = new()
            order.append(("b", name))
        return bools[name]

    MAP = {
        "&&": "∧", "/\\": "∧", "and": "∧",
        "||": "∨", "\\/": "∨", "or": "∨",
        "!": "¬", "not": "¬", "^": "⊕", "xor": "⊕",
        "*": "·", "@": "∘", "!=": "≠", "<=": "≤", ">=": "≥", "==": "=",
    }
    TOK = re.compile(
        r"0[xX][0-9a-fA-F]+|0[bB][01]+|\d+|[A-Za-z_]\w*|<<|>>|<=|>=|!=|==|/\\|\\/|&&|\|\||[∧∨¬⊕∘·≠≤≥]|[~&|^=<>()!+\-*/?:\[\],@]"
    )
    RELS = {"=", "≠", "<", ">", "≤", "≥"}
    CONT = RELS | {"[", "?", "+", "-", "·", "/", "<<", ">>", "&", "|", "⊕", "∘"}

    def rel(a, op, b):
        a, b = pad2(a, b)
        if op == "=":
            return eq(a, b)
        if op == "≠":
            return -eq(a, b)
        if op == "<":
            return ult(a, b)
        if op == ">":
            return ult(b, a)
        if op == "≤":
            return -ult(b, a)
        return -ult(a, b)

    def to_bool(v):
        return v[1] if v[0] == "b" else nonzero(v[1])

    def to_vec(v):
        return v[1] if v[0] == "t" else [v[1]]

    class P:
        def __init__(self, text):
            tokens = []
            pos = 0
            while pos < len(text):
                if text[pos].isspace():
                    pos += 1
                    continue
                match = TOK.match(text, pos)
                if match is None:
                    raise Fail(f"Caráter inválido na coluna {pos + 1}: {text[pos]!r}")
                tokens.append(match.group())
                pos = match.end()
            self.t = [
                MAP.get(x.lower(), MAP.get(x, x)) if (x.lower() in MAP or x in MAP) else x
                for x in tokens
            ]
            self.i = 0

        def peek(self):
            return self.t[self.i] if self.i < len(self.t) else None

        def nxt(self):
            x = self.peek()
            if x is None:
                raise Fail()
            self.i += 1
            return x

        def expect(self, x):
            if self.nxt() != x:
                raise Fail()

        def lvl(self, sub, ops, fn):
            a = sub()
            while self.peek() in ops:
                o = self.nxt()
                b = sub()
                a = fn(o, a, b)
            return a

        def formula(self):
            return self.lvl(self.f_and, {"∨"}, lambda o, a, b: OR(a, b))

        def f_and(self):
            return self.lvl(self.f_not, {"∧"}, lambda o, a, b: AND(a, b))

        def f_not(self):
            if self.peek() == "¬":
                self.nxt()
                return -self.f_not()
            return self.f_atom()

        def f_atom(self):
            if self.peek() == "(":
                save = self.i
                try:
                    self.i += 1
                    f = self.formula()
                    self.expect(")")
                    if self.peek() in CONT:
                        raise Fail()
                    return f
                except Fail:
                    self.i = save
            return to_bool(self.expr(True))

        def expr(self, allow_bool):
            t = self.peek()
            n = self.t[self.i + 1] if self.i + 1 < len(self.t) else None
            if (
                allow_bool
                and t is not None
                and re.fullmatch(r"[A-Za-z_]\w*", t)
                and t != "ext"
                and n in (None, ")", "∧", "∨", "?")
            ):
                self.i += 1
                v = ("b", boolvar(t))
            else:
                a = self.concat()
                if self.peek() in RELS:
                    op = self.nxt()
                    b = self.concat()
                    v = ("b", rel(a, op, b))
                else:
                    v = ("t", a)
            if self.peek() == "?":
                self.i += 1
                c = to_bool(v)
                x = to_vec(self.expr(False))
                self.expect(":")
                y = to_vec(self.expr(False))
                x, y = pad2(x, y)
                return ("t", [MUX(c, p, q) for p, q in zip(x, y)])
            return v

        def concat(self):
            return self.lvl(self.orr, {"∘"}, lambda o, a, b: b + a)

        def orr(self):
            return self.lvl(self.xorr, {"|"}, lambda o, a, b: bitw(OR, a, b))

        def xorr(self):
            return self.lvl(self.andd, {"⊕"}, lambda o, a, b: bitw(XOR, a, b))

        def andd(self):
            return self.lvl(self.shf, {"&"}, lambda o, a, b: bitw(AND, a, b))

        def shf(self):
            return self.lvl(self.addsub, {"<<", ">>"}, lambda o, a, b: shift(a, b, o == "<<"))

        def addsub(self):
            def f(o, a, b):
                a, b = pad2(a, b)
                if o == "+":
                    return add(a, b)[0]
                return add(a, [-x for x in b], 1)[0]

            return self.lvl(self.muldiv, {"+", "-"}, f)

        def muldiv(self):
            def f(o, a, b):
                a, b = pad2(a, b)
                return mul(a, b) if o == "·" else div(a, b)

            return self.lvl(self.unary, {"·", "/"}, f)

        def unary(self):
            if self.peek() == "~":
                self.nxt()
                return [-x for x in self.unary()]
            if self.peek() == "-":
                self.nxt()
                v = self.unary()
                return add([-x for x in v], [-1] * len(v), 1)[0]
            return self.primary()

        def primary(self):
            t = self.nxt()
            if t == "(":
                v = to_vec(self.expr(False))
                self.expect(")")
            elif t[0].isdigit():
                if t[:2].lower() == "0b":
                    v = const(int(t, 2), len(t) - 2)
                elif t[:2].lower() == "0x":
                    v = const(int(t, 16), 4 * (len(t) - 2))
                else:
                    n = int(t, 10)
                    v = const(n, max(W, n.bit_length()))
            elif t == "ext":
                self.expect("(")
                x = to_vec(self.expr(False))
                self.expect(")")
                v = fit(x, len(x) + W)
            elif re.fullmatch(r"[A-Za-z_]\w*", t):
                v = vec(t)
            else:
                raise Fail()
            while self.peek() == "[":
                self.nxt()
                hi = int(self.nxt(), 0)
                if self.peek() == ":":
                    self.nxt()
                    lo = int(self.nxt(), 0)
                    v = v[lo : hi + 1]
                else:
                    v = [v[hi]]
                self.expect("]")
            return v

    for line in lines:
        p = P(line)
        f = p.formula()
        if p.i != len(p.t):
            raise Fail()
        clauses.append([f])

    solver = DPLLSolver()
    model = solver.solve(clauses, nv[0])
    if model is None:
        print("UNSAT")
    else:
        print("SAT")
        out = []
        for k, n in order:
            if k == "b":
                out.append(n + " = " + ("1" if bools[n] in model else "0"))
            else:
                bits = "".join("1" if l in model else "0" for l in reversed(vecs[n]))
                out.append(n + " = " + bits)
        sys.stderr.write(", ".join(out) + "\n")


if __name__ == "__main__":
    run_a02_cli()
