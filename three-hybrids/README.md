# A five-colour obstruction for three hybrid satellites

**Bob wins with five colours on every graph in the family below.** This excludes a way of turning the [local covering construction](../hybrid-cover/README.md) into a five-versus-six example. It also gives two connected graphs of chromatic number five, on 97 and 99 vertices, which pass all 420 local tests and fail the required five-colour game. The 99-vertex graph here is different from [H99](../compact/README.md).

[Research note](obstruction.pdf) · [Source](obstruction.tex) · [中文报告](REPORT.zh-CN.md) · [Formal theorem](Barrier/Bob.lean) · [Examples](Barrier/Examples.lean) · [Verification log](verification.txt) · [References](../SOURCES.md)

## Family

Start with four independent vertices U, two vertices A and E, a pair Q and a vertex b. Join U to Q and b, and b to A and E. Use eight disjoint six-cycles, each with its own root adjacent to all six positions and all of U. Join Q and b to every cycle position. Three independent hybrid vertices each see U, A and E, and positions 1 through 5 in each of their supported cycles. Positions are numbered from 0. Each support has at least four units, each pair has union of size at least six, and the triple intersection is empty. These are all the edges of the 68-vertex core.

Each extra vertex may see any selection of the four classes U, {A}, {E}, {b}, with all or none of U. In each cycle it sees one of the following sets independently.

- No positions
- Positions 1, 3, 4, 5
- Positions 1, 2, 3, 5
- Positions 1 through 5

All edges between extra vertices are arbitrary. There are no further edges. The theorem applies to any finite number of extra vertices.

| File | Order | Edges | Chromatic number | First player with five colours |
|---|---:|---:|---:|---|
| [97.edges](97.edges) | 97 | 859 | 5 | Loses |
| [99.edges](99.edges) | 99 | 869 | 5 | Loses |

Neither example gives an upper bound for the reversal problem. There is no assertion about the six-colour outcome here, or a lower bound for other families.

## Reproduce

Use Python 3.10 or later and Lean 4.24.0 with Std. Set `LEAN` to the executable path when needed. Run from this directory.

```sh
python verify.py
```

The Python part can be run separately with `--only python` and the Lean part with `--only lean`. All Lean modules are built in a new temporary directory. [graphs.py](graphs.py) constructs both examples independently and checks the local test. [replay.py](replay.py) uses sets of named roles and searches both small endgames. It checks the abstract strategy and the concrete masks. The passage from that type of certificate to every legal play in the graph family is proved in Lean. The Lean proof uses `native_decide`, so the compiler and runtime are trusted.

Regeneration of [policy.txt](policy.txt) is optional. A C++17 compiler on a 64-bit system suffices.

```sh
c++ -O3 -std=c++17 search.cpp -o search
./search > regenerated.txt
python replay.py regenerated.txt
```

A row consists of five vacancy counts (U, A, E, Q, b), the touch bound, five sorted colour masks and a Bob action (role mask and zero-based colour index). [Control.lean](Barrier/Control.lean) checks all replies and a decreasing rank. [Model.lean](Barrier/Model.lean) and [Sim.lean](Barrier/Sim.lean) prove the correspondence with legal play. [Finish.lean](Barrier/Finish.lean) and [TrapEnd.lean](Barrier/TrapEnd.lean) justify the endings. [Main.lean](Barrier/Main.lean) proves the obstruction and [Bob.lean](Barrier/Bob.lean) proves determinacy and the Bob strategy statement. No search optimality is required.
