# Three hybrid satellites in the vertex colouring game

**In the eight-unit template with three four-element hybrid supports, every proposal that passes all 420 selection tests with at most fourteen ordinary S supports loses the five-colour game for Alice.** This rules out the proposed 97- and 99-vertex compressions within this template. It gives no new positive reversal record.

[Research note](obstruction.pdf) · [LaTeX](obstruction.tex) · [中文报告](REPORT.zh-CN.md) · [Graph theorem](Barrier/Exclusion.lean) · [Local theorem](Barrier/Classify.lean) · [Verification log](verification.txt) · [Sources and comparisons](../SOURCES.md)

## From local selection to the whole game

There are eight units, in two classes of four. Choose an intact four-set and a disjoint forbidden pair. A successful support avoids the pair. A hybrid must meet at least two intact units. An ordinary S must leave two intact units in the same class after any one deletion. There are 420 choices. This is the [earlier local problem](../hybrid-cover/README.md) for three hybrids of size four.

For fixed hybrid supports let R consist of the pairs meeting all three. The minimum number of ordinary S supports equals |R|. Exactly one family attains equality up to order, the complements of the pairs of R. The least possible |R| is **11**. If the hybrids have a common unit, all these complements must occur even when up to **14** ordinary S supports are allowed. The proof uses exact integer prices, includes three-element supports contained in a class, and allows repeated supports. It makes no claim of optimality for hybrids of unrestricted sizes.

The graph starts with four independent vertices U, controls A and E, two vertices Q and a vertex b. Join U to Q and b, and b to A and E. Each unit consists of a six-cycle and a root adjacent to the cycle and to U. Every cycle vertex sees Q and b. Three independent hybrid vertices each see U, A, E and positions 1 through 5 of their supported cycles, numbered 0 through 5. This specifies the 68-vertex core.

An S satellite sees U, A and positions 1, 3, 4, 5 on its support. A T satellite sees U, E and positions 1, 2, 3, 5. Add the S family, one T for each of the twelve within-class pairs, one empty T, and any number of additional empty S vertices. Add four neighbours of b inducing a clique. There are no further edges. The order is 85 plus the number of S vertices, including padding. The theorem [Zhu.Local.exclusion](Barrier/Exclusion.lean) constructs this graph after renumbering the hybrids and proves its order, a Bob win and the absence of an Alice win.

The [more general game theorem](Barrier/Bob.lean) also allows larger hybrid supports and arbitrary extra vertices under the incidences and resource conditions in [Graph.lean](Barrier/Graph.lean). Each hybrid must cover at least four units and two pairwise unions with a common hybrid must have size at least six. If the triple intersection is empty no S or T resources are needed. Otherwise the proof uses all within-class T pairs and four suitably assigned S choices at each common unit. The paper specifies the permissible additional edges.

## Four examples

| Edge list | Common units | Vertices | Edges | Chromatic number | Alice with five colours |
|---|---:|---:|---:|---:|---|
| [97](97.edges) | 0 | 97 | 859 | 5 | Loses |
| [99](99.edges) | 0 | 99 | 869 | 5 | Loses |
| [97, one shared unit](shared1-97.edges) | 1 | 97 | 883 | 5 | Loses |
| [99, two shared units](shared2-99.edges) | 2 | 99 | 917 | 5 | Loses |

All four graphs are connected and pass all 420 tests. The [99-vertex positive example](../compact/README.md) is a different graph of chromatic number three. The [103-vertex positive example](../103/README.md) still has both chromatic numbers equal to five. We make no claim about the six-colour outcome of the four graphs above.

## Reproduction

Run from this directory with Python 3.10 or later and Lean 4.24.0 with Std. Set the environment variable `LEAN` to the absolute path of the Lean executable if needed.

```sh
python verify.py
```

Use `--only python` or `--only lean` for one part. The full check starts with no compiled modules and can take several minutes. The Lean proofs use `native_decide` and trust the compiler and runtime. Python needs no third-party packages. Keep assertions enabled.

- [coverage.py](coverage.py) checks the prices by dynamic programming, classifies 59,640 unordered triples with repetitions, and tests the 221,152 critical nonempty subsets by summing the largest columns. [Local.lean](Barrier/Local.lean) uses a different branching recurrence. [Rigidity.lean](Barrier/Rigidity.lean) uses an upper bound without sorting. [Permute.lean](Barrier/Permute.lean) proves the relabelling reduction.
- [graphs.py](graphs.py) re-creates the four graphs. [Examples.lean](Barrier/Examples.lean) verifies the exact edge files, vertex lists, distances to b, clique and colourings.
- [replay.py](replay.py) checks the two policies using sets of role names. [Control.lean](Barrier/Control.lean) checks the finite transitions and rank. [Sim.lean](Barrier/Sim.lean) proves move legality and coverage, [Pair.lean](Barrier/Pair.lean) handles a delayed two-satellite attack and [Finish.lean](Barrier/Finish.lean) links the endgames. [Main.lean](Barrier/Main.lean) and [Bob.lean](Barrier/Bob.lean) pass to actual plays and prove finite determinacy.
- [search.cpp](search.cpp) is an optional C++17 finder. Run without arguments to regenerate [policy.txt](policy.txt), or with argument `armed` for [armed.txt](armed.txt). The finder is outside the proof. Only the independently checked tables are used.

The [first version](https://github.com/Winston6399/zhu-coloring-game/tree/1af8806ddb48691c204264f9ebc1508c80a889e4/three-hybrids) covered empty triple intersection with all three unions large. This revision adds the sharp local count for four-sets, the forced complements, the shared-unit strategy, and the formal implication for the template. No universal minimality or priority is asserted.
