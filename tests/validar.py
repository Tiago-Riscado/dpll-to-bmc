import itertools
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
EXEMPLOS = ROOT / "examples"
sys.path.insert(0, str(SRC))

import a01_dpll as sat
import a02_bitblaster as bv
import a03_mubmc as mc


# Compara o DPLL com a tabela de verdade
def validar_cnf():
    clausulas = [[], [1], [-1], [2], [-2], [1, 2], [1, -2], [-1, 2], [-1, -2]]
    candidatos = list(itertools.product([1, -1], [2, -2]))
    for mascara in range(1 << len(clausulas)):
        cnf = [c for i, c in enumerate(clausulas) if mascara & (1 << i)]
        def satisfaz(modelo):
            return all(any(lit in modelo for lit in c) for c in cnf)
        modelo = sat.DPLLSolver().solve(cnf, 2)
        assert (modelo is not None) == any(map(satisfaz, candidatos))
        if modelo is not None:
            assert satisfaz(modelo)


# Testa as operações com vetores de 1 a 3 bits
def validar_bits():
    for largura in range(1, 4):
        modulo = 2 ** largura
        for a, b in itertools.product(range(modulo), repeat=2):
            bb = bv.BitBlaster(largura)
            x, y = bb.new_bv(), bb.new_bv()
            bb.assert_true(bb.bv_eq(x, bb.bv_const(a)))
            bb.assert_true(bb.bv_eq(y, bb.bv_const(b)))
            soma = bb.bv_add(x, y)
            diferenca = bb.bv_sub(x, y)
            igual, menor = bb.bv_eq(x, y), bb.bv_ult(x, y)
            solver = sat.DPLLSolver()
            modelo = solver.solve(bb.clauses, bb.next_var - 1)
            assert modelo is not None
            assert bb.decode_bv(soma, modelo) == (a + b) % modulo
            assert bb.decode_bv(diferenca, modelo) == (a - b) % modulo
            assert (igual in modelo) == (a == b)
            assert (menor in modelo) == (a < b)
            resultados = soma + diferenca + [igual, menor]
            alternativa = [-lit if lit in modelo else lit for lit in resultados]
            assert solver.solve(bb.clauses + [alternativa]) is None


# Verifica as propriedades LTL e devolve os contraexemplos encontrados
def verificar(fonte, props, limite):
    prog = mc.parse_while_program(fonte)
    nodes, entry, labels, names = mc.build_cfg(prog)
    bmc = mc.BoundedModelChecker(prog, nodes, entry, labels)
    for formula in mc.parse_prop_file(props, prog, labels):
        res = bmc.check_property(formula, limite)
        if res is None:
            yield None
        else:
            k, loop, trace = res
            yield k, loop, [(names.get(pc, pc), vals['x']) for pc, vals in trace]


# Compara os resultados dos exemplos com os valores esperados
def validar_programas():
    contador = [('loop', 0), ('increment', 0), ('loop', 1), ('increment', 1),
                ('loop', 2), ('increment', 2), ('loop', 3)]
    casos = [
        ('counter', 10, [None, None, (6, None, contador), None, None]),
        ('nondet_loop', 8, [(2, None, [('loop', 0), ('step', 0), ('loop', 3)]),
                            (2, 1, [('loop', 0), ('step', 0), ('loop', 0)]), None]),
        ('edges_case', 5, [None, None, (2, None, [('check_if', 7), ('inc', 7), ('HALT', 0)])])
    ]
    for nome, limite, esperado in casos:
        fonte = (EXEMPLOS / (nome + '.while')).read_text()
        props = (EXEMPLOS / (nome + '.prop')).read_text()
        assert list(verificar(fonte, props, limite)) == esperado
    fonte = 'var x:2 = 0; begin skip end'
    props = 'check LTL G (not (0 = 2)); check LTL (x = 0 and F halted);'
    assert list(verificar(fonte, props, 3)) == [None, None]


# Testa cada módulo em separado
def validar_isolamento():
    for nome in ['a01_dpll', 'a02_bitblaster', 'a03_mubmc']:
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(shutil.copy(SRC / (nome + '.py'), tmp))
            def correr(args=(), entrada=''):
                return subprocess.run([sys.executable, '-I', str(script), *args], input=entrada,
                                      cwd=tmp, capture_output=True, text=True, check=True).stdout.strip()
            # Importar o ficheiro por caminho impede o uso dos módulos irmãos.
            probe = ("import runpy, sys; modulo = runpy.run_path(sys.argv[1]); "
                     "assert modulo['DPLLSolver']().solve([[]]) is None")
            subprocess.run([sys.executable, '-I', '-c', probe, str(script)],
                           cwd=tmp, check=True)
            if nome == 'a01_dpll':
                for entrada, resultado in [('[]', 'SAT'), ('[[]]', 'UNSAT'),
                        ('p cnf 0 1\n0', 'UNSAT'), ('[[1],[-1]]', 'UNSAT')]:
                    assert correr(entrada=entrada) == resultado
            elif nome == 'a02_bitblaster':
                assert correr(entrada='3\nx = 7\nx + 1 = 0') == 'SAT'
                assert correr(entrada='3\nx = 7\nx + 1 = 1') == 'UNSAT'
                for largura in range(1, 4):
                    for a in range(2 ** largura):
                        for b in range(1, 2 ** largura):
                            quociente = a // b
                            entrada = f'{largura}\n{a} / {b}'
                            assert correr(entrada=f'{entrada} = {quociente}') == 'SAT'
                            assert correr(entrada=f'{entrada} != {quociente}') == 'UNSAT'
                invalida = subprocess.run([sys.executable, '-I', str(script)],
                    input='3\nx = 1#', cwd=tmp, capture_output=True, text=True)
                assert invalida.returncode and 'Caráter inválido' in invalida.stderr
            else:
                saida = correr([str(EXEMPLOS/'counter.while'), str(EXEMPLOS/'counter.prop'), '--max-bound', '7'])
                assert saida.splitlines() == ['LTL NO COUNTEREXAMPLE UP TO 7']*2 + [
                    'LTL COUNTEREXAMPLE'] + ['LTL NO COUNTEREXAMPLE UP TO 7']*2


if __name__ == '__main__':
    validar_cnf()
    validar_bits()
    validar_programas()
    validar_isolamento()
    print('OK: 512 CNF, 84 pares de operandos, 70 divisões com divisor positivo, 13 propriedades e 3 executáveis isolados.')
