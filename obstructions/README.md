# A structural obstruction to a five-versus-six reversal

**Bob wins with both five and six colours** on the [99-vertex graph](99.edges), and on an entire family of related graphs. This rules out a natural attempt to shrink the [229-vertex reversal](../README.md). It gives no lower bound on the order of a reversal outside the stated hypotheses.

[中文说明](REPORT.zh-CN.md) · [General theorem](NinetyNine/General.lean) · [Fixed graph](NinetyNine/Formal.lean) · [Verification log](verification.txt)

## Construction and scope

Take independent sets U, A, B of sizes 4, 2, 2 and a vertex b. Take at least six finite rooted trees. Each root is internal and every internal node has at least two children. These trees serve as indices. Each internal node represents one graph vertex, and a leaf represents a cycle of length six, in cyclic order 0 through 5, and one satellite. Use precisely the following edges.

- Join U to B, b, every internal vertex and every satellite.
- Join A to b and every satellite. Join B and b to all cycle vertices.
- Join each internal vertex to every cycle vertex below it.
- Keep the cycle edges. Join each satellite to positions 1 through 5 of its own cycle.

With six trees of height one, each with two leaves, this gives 9 + 6 × 15 = 99 vertices and 530 edges. The vertex indices start at 0. Each 15-vertex block after the controls starts with its root and then two cycles with the corresponding satellites last.

### Formal scope

[General.lean](NinetyNine/General.lean) proves `Grove.obstruction` for **every** finite graph supplied with a `Layout` and a proof of `Forest`. It includes a concrete instance and `Grove.tested`. [Formal.lean](NinetyNine/Formal.lean) independently defines the fixed adjacency predicate, checks the edge file and proves `Small.obstruction` for that graph. Both routes use the same control certificates.

Here is the mathematical translation of the construction into the general hypotheses. Select six of the trees for the six disjoint regions. In each, select any two distinct leaves for the satellite and cycle samples. The four types of controls see exactly the specified roles. The role tags for cycles, satellites and internal vertices are 16, 32 and 64. A move in any other tree still has its role recorded. Bounding the number of touched selected trees by one more after such a move is conservative.

For the inductive `Route` condition, take the current region to consist of the vertices below and including its node. At an internal node choose the corresponding graph vertex z, and any descendant as a second blank witness. For each possible reply y choose a child whose region misses y. Its region also misses z. There are at least two disjoint child regions. Recurse with z adjoined to the set of ancestors. At a leaf the six-cycle has an adjacent ancestor at every position, and all its exterior neighbours are controls, ancestors or the satellite. This gives a `Tip`. This translation for arbitrary index trees is a written argument. The formal theorem quantifies directly over the stated layout and route conditions.

## Why the obstruction works

The strategy first records the four remaining control capacities and the set of roles using each colour. For every colour, add the weights U = 1, A = 2, B = 4, b = 8, cycle = 16, satellite = 32, internal = 64. Sort the resulting masks. A decision row in [lean5.txt](lean5.txt) or [lean6.txt](lean6.txt) contains the four capacities, two counters t and g, the sorted masks, an action code and a zero-based colour index. The abstract game includes every projected Alice move. The Lean simulation proves that Bob can execute each prescribed action on the real graph.

The counters bound the number of selected trees and sampled leaves touched by t and t + g respectively. A satellite move by Bob can reuse a region when t > 0 and t + g < 2t. Pad the touched trees to t and use a fresh sampled leaf in one of them. Otherwise he takes a fresh tree. In the first case g increases, in the second t increases. This alternative matters when a tree has only two leaves.

Apart from immediate blocks or direct finishes, the certificate specifies a final palette of two or three colours including a satellite colour v. If necessary Bob reserves v on a satellite before descent. At most one colour outside that palette still requires removal after the exclusions from B and b. Bob deletes it at the root, using the colour of b as padding if no deletion is needed. He repeats the **same** colour on every subsequent internal vertex. This works because internal vertices are independent, U cannot claim this colour, and the selected region was untouched. At the final leaf the resulting cycle strategy tolerates moves outside the cycle. See the [endgame and the earlier construction](../witness.pdf) for the underlying mechanism.

## Reproduction

With Python 3.10+ and Lean 4.24.0 installed, run `python obstructions/verify.py` from the repository root. The Python checker reconstructs the graph and replays both policies using sets of named colours. The Lean build uses a clean directory and treats warnings as errors. The Python checks can also be run alone with `--only-python`.

| Colours | Bob decisions | Calls including repeats | Tree exits | Direct finishes | Blocks |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 | 19,518 | 279,818 | 54,912 | 1,455 | 282 |
| 6 | 25,172 | 431,381 | 81,804 | 736 | 272 |

The counts describe the Python policy replay. The formal proofs use `native_decide` and trust Lean's compiler and native evaluation. The proof dependencies are reported in the verification log. See the [source record](../SOURCES.md) for the Davis project, related work and provenance. This is a research note without external peer review.
