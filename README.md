# μBMC — Do DPLL à verificação temporal de programas

Um *model checker* limitado (*bounded model checker*) para a linguagem μWhile, construído sobre um SAT *solver* DPLL e uma biblioteca de vetores de bits.

## Componentes

| Ficheiro | Trabalho | Descrição |
|---|---|---|
| `src/a01_dpll.py` | A01 | SAT *solver* DPLL (propagação unitária e ramificação) |
| `src/a02_bitblaster.py` | A02 | *Bit-blasting* de vetores de bits para CNF |
| `src/a03_mubmc.py` | A03 | Verificador limitado de propriedades LTL sobre programas μWhile |

O A03 importa o A01 e o A02 quando estão na mesma pasta e, caso contrário, usa as cópias internas, o que permite executar cada ficheiro isoladamente.

## Estrutura do repositório

```
.
├── README.md
├── src/                 # A01, A02 e A03
├── examples/            # programas .while e propriedades .prop
│   ├── counter.*        # contador determinista (5 propriedades)
│   ├── nondet_loop.*    # ciclo não determinista (3 propriedades)
│   └── edges_case.*     # caso de fronteira (3 propriedades)
├── tests/
│   └── validar.py       # validação automática
├── benchmarks/
│   ├── benchmark_a03.py # medições de custo
│   └── resultados.txt   # execução usada no relatório
└── docs/
    └── relatorio.tex    # relatório (LaTeX)
```

## Requisitos

- Python 3.9 ou superior (testado com Python 3.12).
- Sem dependências externas: usa apenas a biblioteca padrão.

## Como testar

Todos os comandos são executados a partir da raiz do repositório.

### 1. Validação automática

```bash
python tests/validar.py
```

Resultado esperado (uma única linha, sem erros):

```
OK: 512 CNF, 84 pares de operandos, 70 divisões com divisor positivo, 13 propriedades e 3 executáveis isolados.
```

O teste verifica:

- o DPLL contra uma tabela de verdade para as 512 combinações de nove cláusulas sobre duas variáveis;
- a soma, a subtração, a igualdade e a ordem sem sinal do A02 para os 84 pares de operandos de largura 1 a 3;
- as 70 divisões com divisor positivo;
- os veredictos, as profundidades e os traços de contraexemplo das propriedades dos três programas de `examples/`, mais dois casos de regressão;
- a execução isolada de cada um dos três ficheiros de `src/`.

### 2. Verificar um programa com propriedades LTL

```bash
python src/a03_mubmc.py examples/counter.while examples/counter.prop --max-bound 10
```

A saída padrão tem uma linha por propriedade; para cada contraexemplo, o traço é escrito no erro padrão. Resultado esperado:

```
LTL NO COUNTEREXAMPLE UP TO 10
LTL NO COUNTEREXAMPLE UP TO 10
LTL COUNTEREXAMPLE
LTL NO COUNTEREXAMPLE UP TO 10
LTL NO COUNTEREXAMPLE UP TO 10
```

A terceira propriedade, `(x < 3) U halted`, falha com um contraexemplo de profundidade 6. Os outros dois programas:

```bash
python src/a03_mubmc.py examples/nondet_loop.while examples/nondet_loop.prop --max-bound 8
python src/a03_mubmc.py examples/edges_case.while examples/edges_case.prop --max-bound 5
```

Resultados esperados, respetivamente:

```
LTL COUNTEREXAMPLE
LTL COUNTEREXAMPLE
LTL NO COUNTEREXAMPLE UP TO 8
```

```
LTL NO COUNTEREXAMPLE UP TO 5
LTL NO COUNTEREXAMPLE UP TO 5
LTL COUNTEREXAMPLE
```

### 3. Benchmark

```bash
python benchmarks/benchmark_a03.py
```

Imprime, para cada propriedade e limite, o resultado, o número de variáveis e de cláusulas da última CNF, as chamadas acumuladas ao DPLL e o tempo. Os resultados, as variáveis, as cláusulas e as chamadas coincidem com `benchmarks/resultados.txt`; os tempos dependem da máquina. Para guardar uma nova execução:

```bash
python benchmarks/benchmark_a03.py > benchmarks/resultados_novo.txt
```

### 4. Executar o A01 e o A02 isoladamente

**A01** lê uma CNF do `stdin`, em listas Python ou em DIMACS, e escreve `SAT` ou `UNSAT`:

```bash
echo '[[1,2],[-1],[-2]]' | python src/a01_dpll.py
printf 'p cnf 2 2\n1 2 0\n-1 0\n' | python src/a01_dpll.py
```

Resultado esperado: `UNSAT` e `SAT`, respetivamente.

**A02** lê do `stdin` a largura dos vetores na primeira linha e as restrições nas linhas seguintes:

```bash
printf '3\nx = 7\nx + 1 = 0\n' | python src/a02_bitblaster.py
```

Resultado esperado: `SAT`, seguido de um modelo. Em três bits, `7 + 1` é igual a `0` módulo 8.

## Formato de entrada do A03

Programa μWhile (`.while`):

```
var x:3 = 0;
begin
  loop: while x < 3 do
    increment: x := x + 1
  end
end
```

Ficheiro de propriedades (`.prop`), uma propriedade por linha:

```
check LTL G (x < 4);
check LTL (x < 3) U halted;
check LTL F at(increment);
```

- Operadores temporais: `G`, `F`, `X`, `U`.
- `halted` é verdadeiro no estado terminal.
- `at(etiqueta)` é verdadeiro quando o controlo está na instrução com essa etiqueta.
- `nondet()` escolhe um valor arbitrário da largura declarada.
- Um `UNSAT` em todas as profundidades até `--max-bound` exclui contraexemplos até esse limite, mas não prova a propriedade em geral.
