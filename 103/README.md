# Five versus six on 103 vertices

This connected graph has 742 edges. Its chromatic number and game chromatic number are both five. Alice wins with five colours and Bob wins with six.

[Paper](clique.pdf) · [LaTeX](clique.tex) · [中文报告](REPORT.zh-CN.md) · [Edge list](103.edges) · [Graph theorem](Five/Main.lean) · [Game theorem](Five/Audit.lean) · [Verification log](verification.txt)

## The shared vertex

Start from the [99-vertex graph](../compact/H99/99.edges). Add vertices 99 to 102 and make them a clique with vertex 8. The four new vertices have degree four. The common control at 8 sees every new colour, while 6 and 7 do not. This change saves two vertices from the [previous example](../compact/G105/105.edges) with equal chromatic numbers.

The [five-colour opening](Five/Opening.lean) checks the modified control incidences. The [six-colour certificate](q6.txt) has 89,803 rows. Bit 8192 of a colour mask records its presence among the four new vertices. The [control verifier](Five/Control.lean) and [simulation proof](Five/Sim.lean) check all first moves and all subsequent replies. The clique itself rules out smaller palettes.

## A separate covering question

[Eight22.lean](Eight22.lean) determines two sharp thresholds for a specific eight-unit reduction. With one forbidden index in each class the unique optimal family has 16 blocks. Allowing both forbidden indices in the first class raises the minimum to 22. The [independent checker](cover.py) tests the constructions and counting inequalities using sets. These are conditional bounds on the local test. They do not establish a lower bound on all counterexamples.

## Reproduce

From this directory with Lean 4.24.0 and Python 3.10 or newer, run

```sh
python verify.py
lean -DwarningAsError=true Eight22.lean
python cover.py
```

The first command builds all 46 game modules in a clean directory, regenerates the graph, checks the opening and replays the six-colour policy with named sets. Select one part with `--only lean` or `--only python`. Set `LEAN` to the absolute path of the Lean executable if required. The second and third commands check the separate covering theorem.

To repeat the optional C++17 search, run `python regenerate.py`. Set `CXX` to a GCC-compatible compiler if necessary. The exported policy is checked independently of the search. The edge list is zero-based and gives the smaller endpoint first.

Both formal proofs use `native_decide`, trusting the compiler and runtime. Prepared with OpenAI Codex. No claim of global priority, minimum graph order or independent peer review is made. See the [source record](../SOURCES.md).
