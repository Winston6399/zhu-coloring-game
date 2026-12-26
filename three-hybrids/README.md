# Three hybrid satellites in the vertex colouring game

**Eleven ordinary supports are necessary and sufficient for the 420 local tests with three arbitrary hybrid supports.** With at most twelve ordinary supports, every successful hybrid triple consists of three four-sets. Thirteen allow sizes 3, 3 and 2.

**Game consequence.** In the template below, Bob wins with five colours on every 97-vertex proposal passing the tests. The same conclusion holds at order 99 when every hybrid has size at least four. At order 99, smaller hybrid supports remain a possible direction. Passing the tests alone gives no strategy.

[Research note](obstruction.pdf) · [LaTeX](obstruction.tex) · [中文报告](REPORT.zh-CN.md) · [Unrestricted optimum and order 97](Barrier/Unrestricted.lean) · [Order 99 under a size hypothesis](Barrier/General.lean) · [Four-set theorem](Barrier/Classify.lean) · [Verification log](verification.txt) · [Sources and comparisons](../SOURCES.md)

## From local selection to the whole game

There are eight units, in two classes of four. Choose an intact four-set and a disjoint forbidden pair. A successful support avoids the pair. A hybrid must meet at least two intact units. An ordinary S must leave two intact units in the same class after any one deletion. There are 420 choices. This is the [earlier local problem](../hybrid-cover/README.md) with three hybrids of arbitrary size.

For fixed hybrid supports **of size four** let R consist of the pairs meeting all three. The minimum number of ordinary S supports equals |R|. Exactly one family attains equality up to order, the complements of the pairs of R. The least possible |R| is **11**. If the hybrids have a common unit, all these complements must occur even when up to **14** ordinary S supports are allowed. The proof uses exact integer prices, includes three-element supports contained in a class, and allows repeated supports.

For the unrestricted lower bound, a hybrid smaller than two serves no test. A hybrid larger than four can be shrunk to four without losing any test. With at least one hybrid smaller than four, the reduced problem has 1,679 types allowing repetitions. The [integer certificates](dual.txt) prove a lower bound of thirteen for every such type. If all three hybrids have size at least four but one has size at least five, there are at least thirteen forbidden pairs meeting all of them. These facts force three four-sets under the budget of twelve.

The tight local example at thirteen has hybrid masks **19, 100, 136** and ordinary masks **15, 61, 94, 121, 122, 167, 181, 190, 199, 214, 221, 235, 240**. Bit zero indexes unit zero. [Lean](Barrier/Unrestricted.lean) checks all tests for this list. The game on its 99-vertex extension with one empty S is unresolved here.

The graph starts with four independent vertices U, controls A and E, two vertices Q and a vertex b. Join U to Q and b, and b to A and E. Each unit consists of a six-cycle and a root adjacent to the cycle and to U. Every cycle vertex sees Q and b. Three independent hybrid vertices each see U, A, E and positions 1 through 5 of their supported cycles, numbered 0 through 5. This specifies the 68-vertex core.

An S satellite sees U, A and positions 1, 3, 4, 5 on its support. A T satellite sees U, E and positions 1, 2, 3, 5. Add the S family, one T for each of the twelve within-class pairs, one empty T, and any number of additional empty S vertices. Add four neighbours of b inducing a clique. There are no further edges. The order is 85 plus the number of S vertices, including padding. [Zhu.Local.unrestricted](Barrier/Unrestricted.lean) handles up to twelve S supports with arbitrary hybrids. [Zhu.Local.atLeastFour](Barrier/General.lean) handles up to fourteen S supports with each hybrid of size at least four. Both theorems allow any additional empty S vertices and prove the graph order, a Bob win and the absence of an Alice win after at most a cyclic renaming of hybrids. The local reduction to smaller supports does not delete game edges in either proof.

The three hybrid vertices are interchangeable as labels. If the construction uses a cyclic rotation, map each original hybrid vertex to the slot carrying its old index after the rotation, fixing all other vertices. Its control neighbours are unchanged and its cycle neighbours follow its support. This bijection preserves edges in both directions, including when two supports coincide. Transport a position by keeping its colours and applying this bijection to vertices. It preserves legal moves, the player to move and terminal outcomes. Pulling the strategy back therefore gives the same winner on the original labelling.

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

Use `--only python` or `--only lean` for one part. The full check rebuilds 38 Lean modules in a temporary directory and may take more than ten minutes. The Lean proofs use `native_decide` and trust the compiler and runtime. Python needs no third-party packages. Keep assertions enabled.

- [coverage.py](coverage.py) checks the prices by dynamic programming, classifies 59,640 unordered triples with repetitions, and tests the 221,152 critical nonempty subsets by summing the largest columns. [Local.lean](Barrier/Local.lean) uses a different branching recurrence. [Rigidity.lean](Barrier/Rigidity.lean) uses an upper bound without sorting. [Permute.lean](Barrier/Permute.lean) proves the relabelling reduction.
- [check_dual.py](check_dual.py) enumerates pairs of class multisets and checks all 33,548 integer terms. [Weights.lean](Barrier/Weights.lean) proves the charge inequalities. [Bills.lean](Barrier/Bills.lean) checks each record. [Mixed.lean](Barrier/Mixed.lean), [Small.lean](Barrier/Small.lean) and [Trim.lean](Barrier/Trim.lean) establish completeness. [Broad.lean](Barrier/Broad.lean) treats a five-element support.
- [graphs.py](graphs.py) re-creates the four graphs. [Examples.lean](Barrier/Examples.lean) verifies the exact edge files, vertex lists, distances to b, clique and colourings.
- [replay.py](replay.py) checks the two policies using sets of role names. [Control.lean](Barrier/Control.lean) checks the finite transitions and rank. [Sim.lean](Barrier/Sim.lean) proves move legality and coverage, [Pair.lean](Barrier/Pair.lean) handles a delayed two-satellite attack and [Finish.lean](Barrier/Finish.lean) links the endgames. [Main.lean](Barrier/Main.lean) and [Bob.lean](Barrier/Bob.lean) pass to actual plays and prove finite determinacy.
- [search.cpp](search.cpp) is an optional C++17 finder. Run without arguments to regenerate [policy.txt](policy.txt), or with argument `armed` for [armed.txt](armed.txt). The finder is outside the proof. Only the independently checked tables are used.

## Certificate format

Each line in [dual.txt](dual.txt) contains a triple encoded as (256x + y)256 + z, a column bound B and a sequence of terms 65536w + 256I + P. The masks I and P denote the intact set and forbidden pair. With I nonzero, the term charges w to any ordinary support serving a test missed by the three hybrids. Its required income is w. With I zero, P meets all three hybrids. Charge 174w to its complement and w times the paper's table price to each short support. Its required income is 174w. The required total exceeds 12B and each of the 256 possible supports pays at most B.

[find_dual.py](find_dual.py) optionally prints the integer records to standard output. Their generation used NumPy and HiGHS via highspy. Neither dependency is used by verification. Different solver versions may select different dual solutions.

The [first version](https://github.com/Winston6399/zhu-coloring-game/tree/1af8806ddb48691c204264f9ebc1508c80a889e4/three-hybrids) covered empty triple intersection with all three unions large. The [second version](https://github.com/Winston6399/zhu-coloring-game/tree/433ecc9673b5c37cb538e04a6498c54432e675a6/three-hybrids) added the sharp count for four-sets, the forced complements and shared-unit strategy. This revision removes the size hypothesis for the local optimum and order 97, and allows larger supports at order 99. No general lower bound on the order of palette reversals or claim of priority follows.
