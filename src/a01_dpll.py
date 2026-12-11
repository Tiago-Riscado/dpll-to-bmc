import ast
import sys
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

        # Propagação unitária iterativa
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

        # Heurística DLIS nas cláusulas mais curtas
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


def dpll(clauses, assignment=None):
    solver = DPLLSolver()
    if assignment:
        clauses = list(clauses) + [[lit] for lit in assignment]
    return solver.solve(clauses)


# Execução autónoma para o Codeboard/Yoda (A01)
if __name__ == "__main__":
    input_data = sys.stdin.read().strip()
    clauses = []

    if input_data:
        if input_data.startswith("["):
            try:
                parsed = ast.literal_eval(input_data)
            except (ValueError, SyntaxError):
                clauses = [ast.literal_eval(line) for line in input_data.splitlines() if line.strip()]
            else:
                clauses = [parsed] if parsed and isinstance(parsed[0], int) else parsed
        else:
            lines = [line.strip() for line in input_data.splitlines()
                     if line.strip() and not line.lstrip().startswith("c")]
            dimacs = any(line.startswith("p ") or "0" in line.split() for line in lines)
            pending = []
            for line in lines:
                if line.startswith("p "):
                    continue
                values = [int(token) for token in line.replace(",", " ").split()]
                if not dimacs:
                    clauses.append(values)
                    continue
                for value in values:
                    if value == 0:
                        clauses.append(pending)
                        pending = []
                    else:
                        pending.append(value)
            if pending:
                raise ValueError("Cláusula DIMACS sem terminador 0.")

        assignment = dpll(clauses, set())
        if assignment is None:
            print("UNSAT")
        else:
            print("SAT")
