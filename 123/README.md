# A reversal on 123 vertices

On a connected graph with 123 vertices and 1,048 edges, Alice wins with six colours and Bob wins with seven. The ordinary chromatic number is three and the game chromatic number is six. [Zhu.witness](Lean/Main.lean) also covers the smaller palettes, exact edge list and connectivity.

[Paper](witness.pdf) · [LaTeX](witness.tex) · [中文报告](REPORT.zh-CN.md) · [Graph](123.edges) · [Verification log](verification.txt)

## Seven satellites instead of twenty-one

The [137-vertex graph](../137/README.md) used one bridge satellite for each pair of groups. Here the seven groups are the points of the Fano plane. Each of seven bridge satellites serves the four groups outside one line. A group still has one root and two six-cycles with their private satellites.

Sharing a satellite this widely creates a new risk. An earlier use of its planned colour on a third or fourth group can make the move illegal. The new policy tracks whether each colour has appeared on zero, one or at least two cycle vertices, and counts occupied bridges separately. It guarantees that the chosen colour is already on at most one cycle vertex. The [incidence lemma](Lean/Fan.lean) and [choice of bridge](Lean/Reserve.lean) show there is a legal bridge still serving two untouched groups. Whatever Alice does next, one of the two groups remains available. The [endgame](Lean/End.lean) explains why other satellites cause no loss of a necessary colour. The proof for Alice is in [Alice.lean](Lean/Alice.lean) and its imports.

## Checking the result

Use Python 3.10+ and Lean 4.24.0. Set LEAN to an absolute executable path if Lean is not on PATH. Run these commands inside this directory.

```sh
python verify.py --only python
python verify.py
```

The first invocation rebuilds the graph, checks both ring endings, tests 9,164 incidence and occupancy cases and 19,530 projected replies, and replays all four control policies with sets of named colours. The full invocation also compiles the global game proofs in a new temporary directory. Finite decisions use `native_decide`, with trust in the compiler and native evaluator. The [log](verification.txt) lists the axioms.

The optional [discovery program](discover.cpp) takes one argument, 3, 4, 5 or 7. Compile with a C++17 compiler and compare its standard output line by line with the corresponding exactK.txt. The columns are the four vacancy counts, t, g, w, the sorted masks, the role and the zero-based colour index. Bit 128 marks repeated cycle colours. The search keys include the turn because w saturates. The proof and checker do not rely on search correctness.

See the [source record](../SOURCES.md) for the earlier Davis result and related contributions. This is a research draft without a claim of worldwide priority, minimality or peer review. The five-versus-six question remains open in this project.
