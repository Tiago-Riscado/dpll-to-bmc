import os
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from a03_mubmc import (
    DPLLSolver,
    BitBlaster,
    parse_while_program,
    build_cfg,
    parse_prop_file,
    BoundedModelChecker,
    to_pnf,
)


# Mede o custo da verificação de uma propriedade até ao limite
def measure_property(bmc: BoundedModelChecker, formula, max_bound: int):
    neg_pnf = to_pnf(formula, negated=True)
    solver = DPLLSolver()

    total_vars = 0
    total_clauses = 0
    total_calls = 0
    final_k = max_bound
    status = f"UNSAT (<= {max_bound})"

    t0 = time.perf_counter()
    for k in range(1, max_bound + 1):
        bb = BitBlaster()
        pcs = [bb.new_bv(bmc.pc_width) for _ in range(k + 1)]
        envs = [
            {name: bb.new_bv(decl.width) for name, decl in bmc.prog.decls.items()}
            for _ in range(k + 1)
        ]

        parts = [bmc.encode_init(bb, pcs[0], envs[0])]
        for t in range(k):
            parts.append(bmc.encode_transition(bb, pcs[t], envs[t], pcs[t + 1], envs[t + 1]))

        ltl_lit, l_vars = bmc.encode_ltl_at_bound(bb, neg_pnf, k, pcs, envs)
        parts.append(ltl_lit)
        bb.assert_true(bb.and_all(parts))

        n_vars = bb.next_var - 1
        n_clauses = len(bb.clauses)
        model = solver.solve(bb.clauses, n_vars)

        total_vars = n_vars
        total_clauses = n_clauses
        total_calls += solver.calls

        if model is not None:
            final_k = k
            has_loop = any(l_lit in model for l_lit in l_vars)
            status = f"SAT (k={k}, {'loop' if has_loop else 'finito'})"
            break

    t1 = time.perf_counter()
    elapsed_ms = (t1 - t0) * 1000.0
    return status, final_k, total_vars, total_clauses, total_calls, elapsed_ms


# Executa os ensaios para cada combinação
def run_suite(while_file: str, prop_file: str, bounds: list[int]):
    with open(while_file, "r", encoding="utf-8") as f:
        prog_src = f.read()
    with open(prop_file, "r", encoding="utf-8") as f:
        prop_src = f.read()

    prog = parse_while_program(prog_src)
    nodes, entry_pc, label_to_pc, _ = build_cfg(prog)
    checks = parse_prop_file(prop_src, prog, label_to_pc)
    bmc = BoundedModelChecker(prog, nodes, entry_pc, label_to_pc)

    print(f"\n=== BENCHMARK: {os.path.basename(while_file)} + {os.path.basename(prop_file)} ===")
    print(f"{'Prop':<6} | {'Bound':<5} | {'Resultado':<22} | {'Vars':<6} | {'Cláusulas':<9} | {'Nós DPLL':<9} | {'Tempo (ms)':<10}")
    print("-" * 82)

    for idx, formula in enumerate(checks, start=1):
        for b in bounds:
            status, fk, n_vars, n_clauses, calls, ms = measure_property(bmc, formula, b)
            print(f"P{idx:<5} | {b:<5} | {status:<22} | {n_vars:<6} | {n_clauses:<9} | {calls:<9} | {ms:>9.2f}")


if __name__ == "__main__":
    # Escalabilidade no exemplo counter.while
    run_suite(str(ROOT / "examples" / "counter.while"), str(ROOT / "examples" / "counter.prop"), bounds=[3, 5, 7, 10])

    # Escalabilidade com nondet() e laços infinitos
    run_suite(str(ROOT / "examples" / "nondet_loop.while"), str(ROOT / "examples" / "nondet_loop.prop"), bounds=[2, 4, 6, 8])
