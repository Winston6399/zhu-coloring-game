# Equal chromatic and game chromatic numbers at five

**Theorem.** There is a connected graph on 161 vertices and 1,260 edges with ordinary and game chromatic numbers both five. Alice wins with five colours and Bob wins with six. Both players stop at the first blocked vertex.

[Paper](exact.pdf) · [LaTeX](exact.tex) · [中文说明](REPORT.zh-CN.md) · [Edges](161.edges) · [Lean theorem](Join/Main.lean) · [Build log](verification.txt)

Take the [157-vertex graph](../five/README.md). Add four vertices and make them a clique together with vertex 0. There are no other new edges. The clique gives the chromatic lower bound. Its location matters in both games.

* **Five colours.** Alice opens at vertex 0 and answers moves among the four new vertices in pairs. [Lift](Join/Lift.lean) transfers the original post-opening proof and checks the projection on actual boards.
* **Six colours.** Alice may open anywhere, including in the new clique. In the control phase Bob copies a colour at U only if the new vertices have never used it. This works even if vertex 0 is the sole remaining U vacancy. The new [control proof](Join/Control.lean), [simulation](Join/Sim.lean) and [endgame](Join/Tree.lean) account for all such moves. The first-block and least-palette statements appear together in [Main](Join/Main.lean).

## Reproduction

Run the following from this directory in a checkout of the repository, with Python 3.10+ and Lean 4.24.0. Set LEAN to the executable path if necessary. No network access is needed once the tools are installed.

```sh
python verify.py --only python
python verify.py --only lean
```

Running `python verify.py` performs both checks. Allow time for 564,197 stored decisions and their responses. The scripts work in fresh directories. The Lean build imports the five-colour strategy and its dependencies from [five/157](../five/157/Five/Alice.lean). The six-colour proof uses its own graph, game and certificate modules. The proof uses native evaluation and trusts the Lean compiler. No binary plugins or prebuilt project modules are required.

[check.py](check.py) reads the original edge list, generates the enlarged graph, tests distances and the colouring, and enumerates proper partial clique states. [replay.py](replay.py) checks the policy using sets of named colours and examines all projected Alice moves. The global strategy proofs are in Lean. The optional C++17 program [search.cpp](search.cpp) regenerates [join.txt](join.txt) on standard output. Compare by lines to allow for platform line endings. The columns give vacant counts in U, A, E, B and b, the outside move count t, vacancies in J, six sorted masks, the role and the zero-based colour index. The new bit is 512. A root move increments t and adds no bit.

The result gives one losing palette immediately above five. We have no minimum-order or priority claim. See the [source record](../SOURCES.md) for the Davis construction, the work credited to Antamansid, Gu's separate family, and other prior material. This is a research draft prepared with OpenAI Codex, without independent peer review.
