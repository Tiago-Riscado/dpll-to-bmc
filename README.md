# μBMC — Do DPLL à verificação temporal de programas

Um *model checker* limitado (*bounded model checker*) para a linguagem μWhile, construído sobre um SAT *solver* DPLL e uma biblioteca de vetores de bits.

## Componentes

| Ficheiro | Trabalho | Descrição |
|---|---|---|
| `src/a01_dpll.py` | A01 | SAT *solver* DPLL (propagação unitária e ramificação) |
| `src/a02_bitblaster.py` | A02 | *Bit-blasting* de vetores de bits para CNF |
| `src/a03_mubmc.py` | A03 | Verificador limitado de propriedades LTL sobre programas μWhile |

O A03 importa o A01 e o A02 quando estão na mesma pasta e, caso contrário, usa as cópias internas, o que permite executar cada ficheiro isoladamente.

A cada profundidade, o μBMC procura uma execução que satisfaça o estado inicial, as transições e a negação da propriedade. A implementação usa as portas booleanas do A02. A disjunção é codificada diretamente em CNF, a implicação usa a disjunção com o antecedente negado e a equivalência usa a negação do XOR. Estas operações implementam as mesmas tabelas de verdade que as expressões construídas apenas com negação e conjunção.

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
└── benchmarks/
    ├── benchmark_a03.py # medições de custo
    └── resultados.txt   # execução usada no relatório
```

O artigo `Relatorio_TP2.pdf` e a apresentação `Apresentacao.pdf` acompanham o arquivo `TP2.zip` na entrega.

## Requisitos

- Versão de referência: Python 3.12.16 (compatível com 3.9 ou superior).
- Sem dependências externas: usa apenas a biblioteca padrão.

## Como testar

Executa os comandos a partir da raiz do repositório, onde se encontra este README. Os exemplos com `printf` usam Bash. Se necessário, substitui `python` por `python3` ou, no Windows, por `py -3.12`.

O A01 e o A02 aguardam dados na entrada padrão até ao fim da entrada. Usa os comandos da secção 4 para fornecer os dados diretamente. A validação pode demorar alguns segundos e só apresenta a mensagem de sucesso no fim. Executa-a sem a opção `-O`, que desativa as asserções.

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

A terceira propriedade, `(x < 3) U halted`, falha com um contraexemplo de profundidade 6. Nesse passo, `x = 3` e o programa ainda está a testar a condição. Só no passo 7 chega a `HALT`. Por isso, na quarta propriedade, `X halted` já é verdadeiro no passo 6.

Para testar os outros dois programas, executa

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

O benchmark executa 32 combinações de propriedade e limite, 20 para `counter` e 12 para `nondet_loop`. O programa `edges_case` faz parte da validação automática.

Para cada combinação, o benchmark apresenta o resultado, o número de variáveis e de cláusulas da última CNF, as chamadas acumuladas ao DPLL e o tempo. Os resultados, as variáveis, as cláusulas e as chamadas coincidem com `benchmarks/resultados.txt`; os tempos dependem da máquina. Para guardar uma nova execução:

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

A saída padrão (`stdout`) contém `SAT`. O programa escreve o modelo `x = 111` no canal de erro padrão (`stderr`). A ordem de apresentação no terminal pode variar. Em três bits, `7 + 1` é igual a `0` módulo 8.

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

O ficheiro `examples/counter.prop` contém cinco propriedades. Cada declaração termina em `;`.

```
check LTL G (x < 4);
check LTL F halted;
check LTL (x < 3) U halted;
check LTL (x < 3) U (X halted);
check LTL F at(increment);
```

- Os operadores temporais são `G` (sempre), `F` (agora ou no futuro), `X` (no estado seguinte) e `U` (até, com ocorrência obrigatória do segundo operando).
- `halted` é verdadeiro no estado terminal.
- `at(etiqueta)` é verdadeiro quando o controlo está na instrução com essa etiqueta.
- `nondet()` escolhe um valor arbitrário da largura declarada.
- Um `UNSAT` em todas as profundidades até `--max-bound` exclui contraexemplos até esse limite, mas não prova a propriedade em geral.


## Resultados de referência

| Programa | Limite | Contraexemplos |
|---|---:|---|
| `counter` | 10 | C3 no passo 6, antes de HALT |
| `nondet_loop` | 8 | N1 no passo 2 e N2 no passo 2 com regresso ao passo 1 |
| `edges_case` | 5 | E3 no passo 2, quando a soma em três bits passa de 7 para 0 |

O benchmark numera as propriedades a partir de P1 em cada programa. Por exemplo, P3 corresponde a C3 em `counter` e a N3 em `nondet_loop`. Para N3 com limite 8, a última consulta consumiu 511 das 836 chamadas ao DPLL. Estes valores dependem da instância e da heurística de pesquisa.
