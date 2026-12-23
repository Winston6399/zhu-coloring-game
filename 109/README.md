# A connected five-to-six reversal with both chromatic numbers equal to five

[Paper](control.pdf) · [中文报告](REPORT.zh-CN.md) · [Graph](109.edges) · [Verification record](verification.txt) · [Sources](../SOURCES.md)

This simple graph has **109 vertices and 808 edges**. Its chromatic number and game chromatic number are both five. Alice starts and wins with five colours. Bob wins with six colours. Play stops if any uncoloured vertex loses its last available colour.

The [105-vertex graph](../105/README.md) has chromatic number three. We remove the edges of an empty-support satellite, reuse that vertex as the endpoint of a bridge in a five-clique and add four vertices in all. The bridge goes directly to control 8, so each colour now needs a flag for the clique endpoint. This improves the [111-vertex bound](../111/README.md) for the version requiring equality at five.

## Checking the result

Use Python 3.10 or newer and Lean 4.24.0. In this directory run

```sh
python verify.py
python regenerate.py
```

The first command builds 40 modules in a fresh directory and runs the independent Python checks. Allow several minutes. No mathlib download is needed. The second command is optional and regenerates three policies using a GCC-compatible C++17 compiler. Set LEAN and CXX to executable paths as needed. The verifier also accepts `--only lean` and `--only python`.

| Question | Source |
| --- | --- |
| Which graph and edge list? | [Graph](Five/Graph.lean), [generator](generate.py) |
| Can the bridge endpoint get blocked? | [Opening](Five/Opening.lean), [Entry](Five/Entry.lean), [Play](Five/Play.lean), [Alice](Five/Alice.lean) |
| Why may the assignment test ignore clique moves? | [View](Five/View.lean), [Arrival](Five/Arrival.lean) |
| How is the new bridge handled by Bob? | [Control](Five/Control.lean), [Model](Five/Model.lean), [Sim](Five/Sim.lean), [Exit](Five/Exit.lean), [Bob](Five/Bob.lean) |
| Where are the global theorems? | [Main](Five/Main.lean), [Audit](Five/Audit.lean) |
| What is checked separately? | [Graph and opening audit](audit.py), [policy replay](replay.py) |

The Python programs check graph structure, all 512 sets of surviving units, the opening and abstract policies. The Lean proof connects the finite checks to legal play on the graph. The three policies have been regenerated. The six-colour policy contains 95,910 rows. The solver is outside the proof. Lean uses `native_decide`, which trusts its compiler and runtime. We make no claim of minimum order, priority or external peer review.
