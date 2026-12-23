# Five versus six on 105 vertices

[Paper](hybrid.pdf) · [中文报告](REPORT.zh-CN.md) · [Edge list](105.edges) · [Build record](verification.txt) · [Sources](../SOURCES.md)

A connected simple graph has **105 vertices, 802 edges, chromatic number 3 and game chromatic number 5**. Alice wins with five colours. Bob wins with six and with every smaller palette below five. Alice starts and there are no passes.

The [121-vertex graph](../split/README.md) uses two classes of five units. Deleting one unit leaves a problem when four intact units split two and two. Here vertex 41 serves all four units in the smaller class and can replace both satellite moves in a single turn. Bob can also retain a triple through later control moves and leave the root colour undecided until Alice replies.

## Checking the result

Use Python 3.10 or newer and Lean 4.24.0. Run these commands in this directory. No mathlib download is required. The first command uses a fresh temporary directory and can take several minutes.

```sh
python verify.py
python regenerate.py
```

The optional second command regenerates the three strategy tables with a GCC-compatible C++17 compiler. Set LEAN and CXX to the corresponding executable paths if needed. The verifier accepts `--only lean` or `--only python`. The Python checks rebuild the graph, check all 512 sets of surviving units and replay the policies using named colour sets.

| Proof component | Lean entry |
| --- | --- |
| Graph and file equality | [Graph](Five/Graph.lean) |
| Five-colour global strategy | [Alice](Five/Alice.lean) |
| Counter for an earlier move | [Backed](Five/Backed.lean) |
| Balanced case and late choice | [Hybrid](Five/Hybrid.lean), [Adaptive](Five/Adaptive.lean) |
| Policy verification and realisation | [Control](Five/Control.lean), [Model](Five/Model.lean), [Sim](Five/Sim.lean), [Exit](Five/Exit.lean) |
| Reversal and exact game chromatic number | [Main](Five/Main.lean), [Audit](Five/Audit.lean) |

Lean checks the passage from abstract states to the actual graph. Finite evaluations use `native_decide` and trust the Lean compiler and runtime. The program finding the strategy is outside the proof. The result establishes an upper bound on the required order. Priority, minimum order, and external peer review remain open. See the [previous construction](../split/README.md) for an example with both chromatic parameters equal to five.
