# A reversal on 187 vertices

On the same connected simple graph of size 1,416, Alice wins with six colours and Bob wins with seven. Its chromatic number is three and its game chromatic number is six. The complete statement [Zhu.witness](Lean/Main.lean) also includes Bob's wins with every smaller palette.

[Paper](witness.pdf) · [LaTeX](witness.tex) · [中文报告](REPORT.zh-CN.md) · [Graph](187.edges) · [Build log](verification.txt)

## What changed

The [earlier construction](../witness.pdf) used seven groups of order 31. Each group now has a root and three six-cycles. Each cycle has one private satellite. Each pair of cycles also has a shared satellite, adjacent to positions 1 through 5 of both cycles. The resulting group has order 25. The saving is 42 vertices.

Overlapping neighbourhoods can spoil a strategy by removing two options at once. Here every satellite leaves position zero untouched. A proper completion must use both remaining path colours at positions 1 and 2. An additional satellite seeing either one sees both, so it cannot take either colour in a completable position. [End.lean](Lean/End.lean) proves this restriction, [Tree.lean](Lean/Tree.lean) proves the choice of satellites against all replies, and [Trap.lean](Lean/Trap.lean) relates the local game to the actual graph. The proof of Alice's defence ends in [Alice.lean](Lean/Alice.lean).

## Verification

Run the following commands in this directory using Python 3.10+ with assertions enabled. The full run requires Lean 4.24.0 on PATH or an absolute executable path in the LEAN environment variable. It builds in a new temporary directory without Mathlib.

```sh
python verify.py --only python
python verify.py
```

The first command reconstructs the graph, checks the local endings and replays all four control policies with sets of named colours. The second also proves the global strategies in Lean. The finite checks use `native_decide` with trust in Lean's compiler and native execution. No external solver result is assumed. The [source record](../SOURCES.md) and the paper credit the Davis project, related list constructions and the earlier versions of this work. This is a research draft with no claim of peer review, priority or optimality.

| Colours | File | Bob decisions | Calls with repeats |
| --- | --- | ---: | ---: |
| 3 | [exact3.txt](exact3.txt) | 855 | 5,070 |
| 4 | [exact4.txt](exact4.txt) | 5,231 | 38,069 |
| 5 | [exact5.txt](exact5.txt) | 13,445 | 115,542 |
| 7 | [exact7.txt](exact7.txt) | 25,112 | 290,942 |

A row gives the four control capacities, the two group and leaf counters, the sorted colour masks and the action with its zero-based colour index. See the paper for the masks and rules. The search is optional. To reproduce the decisions in a scratch directory compile [discover.cpp](discover.cpp) with a C++17 compiler, then run it once per palette and redirect standard output to a new file. The independent check and the proof take only the supplied policies as inputs.

```sh
g++ -std=c++17 -O3 discover.cpp -o discover
./discover 3 > trial3.txt
./discover 4 > trial4.txt
./discover 5 > trial5.txt
./discover 7 > trial7.txt
```
