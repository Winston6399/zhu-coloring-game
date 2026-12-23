# Five colours versus six on ten cycles

[Paper](wide.pdf) · [LaTeX](wide.tex) · [中文报告](REPORT.zh-CN.md) · [Source record](../SOURCES.md) · [Verification](verification.txt)

In the ordinary vertex colouring game Alice starts, and passing is forbidden. Both graphs below are connected and simple. Alice wins with five colours. Bob wins with six colours and with every positive palette size below five.

| Order | Size | Chromatic number | Game chromatic number | Lean entry points |
|---:|---:|---:|---:|---|
| [129](129.edges) | 1,364 | 3 | 5 | [Graph and game](Five/Main.lean), [first-block rule and four colours](Five/Audit.lean) |
| [133](133.edges) | 1,374 | 5 | 5 | [Clique transfer](../triples/Join/Lift.lean) via [the new instance](Join/Lift.lean), [theorem](Join/Main.lean) |

## What changed

The [141-vertex graph](../triples/README.md) always retained three untouched units from a common class. With ten cycles there can be just two in each class. We now record when a colour outside the controls has appeared twice on cycles. In the tight case the controller chooses a colour that has appeared there at most once. One of ten satellites that each omit a single unit can cover all four remaining units. A separate exit uses one satellite and a root to leave at most one colour on an edge. See [Tree](Five/Tree.lean), [Edge](Five/Edge.lean) and [Exit](Five/Exit.lean).

[Bound.lean](Bound.lean) proves the sharp minimum of ten extra supports for the stated covering condition. It concerns the two classes of five and the requirement to serve every two-and-two set avoiding any one outside index. It gives no lower bound on general counterexamples.

## Reproduction

Run `python ten/verify.py` from the root of a full checkout with Python 3.10+ and Lean 4.24.0. Set the environment variable `LEAN` to the Lean executable if needed. Use `--only python` or `--only lean` for separate checks. The verifier resolves unchanged Lean files from `triples/`, `five/157/` and `exact/`, then builds in a fresh directory. No Mathlib dependency is needed. The largest certificate can take many minutes. Native decision procedures trust the compiler and runtime.

Each edge list uses zero-based indices and smaller endpoint first. [graph.py](graph.py) generates both lists in memory and compares them with the files. [independent.py](independent.py) reconstructs incidences and checks local responses, assignment and opening rules. [check.py](check.py) checks the clique attachment. [replay.py](replay.py) traverses control decisions with sets of named colours. These independent tests complement the Lean proof of the global strategies.

To regenerate the tables with a C++17 compiler, compile [search.cpp](search.cpp) four times with the following definitions and redirect each executable's standard output to the indicated file.

| Definitions | Table | Decisions |
|---|---|---:|
| `-DPALETTE=3` | search3.txt | 719 |
| `-DPALETTE=4` | four.txt | 6,042 |
| `-DPALETTE=6` | pol.txt | 40,602 |
| `-DPALETTE=6 -DEXTRA=1` | join.txt | 440,669 |

A row gives the remaining vacancies in U, A, E, B and b, the number of moves on cycles, satellites and roots, then the number of vacant new clique vertices for the last table only. Next come the sorted colour masks and the chosen role and zero-based index. In the masks U, A, E, B, b, cycle, S, T, repeated cycle use and the clique extension have values 1, 2, 4, 8, 16, 32, 64, 128, 256 and 512. The repeated-use bit is dropped on assignment to a control. Roots contribute only to the move count.

No minimum order, worldwide priority or independent peer review is claimed. The four-colour result here is a Bob win. This work leaves the four-to-five reversal open in this project.
