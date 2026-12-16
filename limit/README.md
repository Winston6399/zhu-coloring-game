# Sharp bounds for two separate satellite lists

The [107-vertex graph](../107/README.md) uses 16 satellites serving pairs and 14 broad satellites. Both counts are minimal **under the local requirements below**. This leaves open the possibility of a smaller graph, including one using a different endgame on the same nine units.

[Two-page proof](cover.pdf) · [LaTeX](cover.tex) · [中文说明](REPORT.zh-CN.md) · [Lean theorem](Limit/Main.lean) · [Verification](verification.txt)

The first list must contain a pair in every triple of indices. For the second list, write down the indices omitted by each satellite. For each index d, every four-set avoiding d must be disjoint from an omission containing d. Every five-set avoiding d must intersect at least two entries containing d in at most one point each. Arbitrary sizes and repeated entries are allowed. The [proof of the second bound](Limit/Broad.lean) assigns weights to incidences and uses the existence of a four-point transversal when at most four relevant entries contain a point.

The Lean theorem counts 11 controls, nine units of seven vertices each and three reserves as fixed inputs. It assumes the two lists use separate vertices. It does not assert that every game strategy needs these lists or that the two tests suffice for a win. For the game itself see [Zhu.witness](../107/Lean/Main.lean).

Run `python limit/verify.py` from the repository root with Python 3.10+ and Lean 4.24.0. If necessary set LEAN to the executable path. The [independent checker](check.py) enumerates all 512 omission sets and 1,467 possible sets of representative partners with a distinguished point. The Lean build uses a fresh temporary directory. In [Base.lean](Limit/Base.lean), mask bit i denotes membership of index i. The lists in [Main.lean](Limit/Main.lean) are the specifications in the 107-vertex construction. Finite computations use `native_decide` with trust in the compiler and native evaluation. The paper also gives a direct proof without computation.

The note is a research draft. See the [source record](../SOURCES.md) for the background on Zhu's question.
