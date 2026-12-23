# Five versus six on 121 and 125 vertices

[Paper](split.pdf) · [LaTeX](split.tex) · [中文证明](REPORT.zh-CN.md) · [Verification log](verification.txt) · [Research history](../SOURCES.md)

In the ordinary vertex colouring game Alice moves first and neither player can pass. On both graphs Alice wins with five colours and Bob wins with six. Bob also wins with each positive palette size below five.

| Graph | Order | Edges | Chromatic number | Game chromatic number | Lean entry points |
|---|---:|---:|---:|---:|---|
| [H](121.edges) | 121 | 964 | 3 | 5 | [Graph and game](Five/Main.lean), [lower palettes and first-block rule](Five/Audit.lean) |
| [G](125.edges) | 125 | 974 | 5 | 5 | [Full theorem and first-block rule](Join/Main.lean) |

Both graphs are connected and simple. G attaches four new vertices to the opening vertex of H to form a clique of order five. The [five-colour transfer](Join/Lift.lean) uses the parity of those four vertices. A separate [six-colour policy](join.txt) covers all Alice openings on G.

## Why the graph is smaller

The [129-vertex graph](../ten/README.md) had ten extra S satellites, each serving nine cycles. Here one S and one T serve no cycles. The new controller changes the conditions on the remaining units. A T move on the reserve consumes no ordinary region. Even if Alice takes the reserve first, her move has already supplied this saving.

A new endgame lets Bob postpone the choice between two colours until Alice has replied to his first satellite move. In the typical case, one colour fills U, and two other colours occur on B and b. Of the three remaining colours Bob puts one on S. At least one of the remaining two is absent from E. He uses that colour on T and the other on a private root. Any full extension would give the same colour to all three odd positions. Bob can break this condition at an even position after any Alice reply. See [the two choices](Five/Split.lean) and [the last move](Five/Odd.lean).

The [two-test minimum](../joint/README.md) for the previous design assumes uniform coverage when just four ordinary regions are intact. Here the two-satellite endings always have at least five. Neither the minimum order of a reversal nor the existence of a four-to-five reversal is settled here.

## Reproduction

This directory contains its own graph files, policy data and Lean sources. From this directory, with Lean 4.24.0 and Python 3.10 or later, run

```sh
python verify.py
```

Use `--only lean` or `--only python` to select a pass. Set `LEAN` to the Lean executable if necessary. The Lean pass builds from source in a fresh temporary directory. It uses `native_decide` and trusts the Lean compiler and runtime. The theorem names are `Zhu.witness`, `Zhu.Audit.exactGame` and `Join.exactFive`.

The Python pass compares independently specified edge sets, checks the colourings, tests the local colour choices, regenerates the graphs and replays each abstract control policy using colour sets. The proof that these policies and the endgames work in the actual game is in Lean. For optional regeneration of the policy files, run `python regenerate.py` with a GCC-compatible C++17 compiler. Set `CXX` to the executable if necessary.

Each policy row begins with the counts of blanks in U, A, E, B and the singleton b, the number of moves on units or satellites, the indicator that Bob has used T, and the count of uncoloured added clique vertices. Sorted colour masks follow. The final two numbers specify a vertex class and a zero-based colour index in that sorted order. File names are `s3.txt`, `s4.txt`, `pol.txt` and `join.txt` for three, four and six colours on H and six on G, respectively.

The proofs reuse the opening and local five-colour defence of the [157-vertex construction](../five/README.md), the two classes of satellite used in the [triples construction](../triples/README.md), and the single-edge exit and other parts of the [ten-cycle proof](../ten/README.md). The changes and the limits of the literature search are recorded in [SOURCES.md](../SOURCES.md).
