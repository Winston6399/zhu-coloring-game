# A reversal on 107 vertices

On a connected graph with 107 vertices and 1,305 edges, Alice wins with six colours and Bob wins with seven. The ordinary chromatic number is three and the game chromatic number is six. [Zhu.witness](Lean/Main.lean) also covers the smaller palettes, exact edge list and connectivity.

[Paper](witness.pdf) · [LaTeX](witness.tex) · [中文报告](REPORT.zh-CN.md) · [Graph](107.edges) · [Verification log](verification.txt)

## Colouring the root last

In the [123-vertex graph](../123/README.md) Bob chose a root first and then a private satellite. He now uses a satellite shared by two cycles and waits for Alice's reply before choosing a root. Nine cycles suffice, at the cost of more edges.

The two cycles come from one of two classes. Any three untouched regions include two from the same class. When two different satellite colours are needed, Bob first needs four available regions to withstand Alice's intervening move. Fourteen broad satellites supply them. The [incidence checks](Lean/Design.lean) and [selection proof](Lean/Reserve.lean) take account of earlier occupations and of the possible occurrence of the planned colour on one cycle. See also [the endgame](Lean/End.lean) for the effect of overlapping neighbourhoods and [Alice's global proof](Lean/Alice.lean).

## Checking the result

Use Python 3.10+ and Lean 4.24.0. Set LEAN to an absolute executable path if Lean is not on PATH. Run these commands inside this directory.

```sh
python verify.py --only python
python verify.py
```

The first invocation rebuilds the graph, checks both ring endings, tests 1,849 incidence and occupancy cases and 608,565 projected replies, and replays all four control policies with sets of named colours. The full invocation also compiles the global game proofs in a new temporary directory. Finite decisions use `native_decide`, with trust in the compiler and native evaluator. The [log](verification.txt) lists the axioms.

The optional [discovery program](discover.cpp) takes one argument, 3, 4, 5 or 7. Compile with a C++17 compiler and compare its standard output line by line with the corresponding exactK.txt. The columns are the four vacancy counts, t, g, w, the sorted masks, the role and the zero-based colour index. Bit 128 marks repeated cycle colours. The search keys include the turn as well as the counters and the masks. The proof and checker do not rely on search correctness.

See the [source record](../SOURCES.md) for the earlier Davis result and related contributions. This is a research draft without a claim of worldwide priority, minimality or peer review. For the subsequent five-versus-six constructions see the [157-vertex example](../five/README.md) and the [exact-five example](../exact/README.md).
