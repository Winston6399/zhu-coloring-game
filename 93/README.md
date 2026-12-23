# A 93-vertex reversal in the vertex colouring game

[Paper](witness.pdf) · [TeX](witness.tex) · [中文报告](REPORT.zh-CN.md) · [Edge list](93.edges) · [Sources](../SOURCES.md)

This connected graph has 762 edges, chromatic number 3 and game chromatic number 6. Alice moves first. She wins with six colours. Bob wins with seven and with each positive number below six. See [Zhu.witness](Lean/Main.lean) and [Zhu.Audit.checked](Lean/Audit.lean), which includes the first-block stopping rule.

The [99-vertex version](../99/README.md) chose a fresh broad satellite at the end. Here Bob can make that move during the control game. A recorded colour and a count of the regions it still serves let him return to it later. Three broad satellites suffice. The [selection lemma](Lean/Wide.lean), [invariant](Lean/Badge.lean) and [endgame](Lean/Reserve.lean) explain why this avoids the earlier conditional covering bound.

## Reproduction

Use Python 3.10 or later and Lean 4.24.0. No mathlib is needed. Set LEAN to the executable if it is outside PATH. Run from this directory.

```sh
python verify.py --only python
python verify.py --only lean
```

The first command regenerates the graph, checks the local lists and incidences, and replays the four control tables using sets of named colours. The second builds from source in an empty temporary directory. The global proof includes all Alice replies and legal realisations of the abstract Bob actions. Finite computations use native_decide and rely on Lean's compiler and native evaluation. See the [log](verification.txt). To reproduce the search separately, set CXX to leanc, g++ or clang++ and run `python regenerate.py`. The proof does not rely on the search implementation.

The work extends this repository's previous research with assistance from OpenAI Codex. No minimum order, global priority or independent peer review is claimed.
