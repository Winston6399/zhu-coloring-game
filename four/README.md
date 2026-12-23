# A common four-colour certificate for two graphs

**Result.** The connected [157-vertex and 1,025-vertex graphs](../five/README.md) both have chromatic number three and game chromatic number **five**. The two five-colour wins and six-colour losses were already known in this project. Here we resolve the remaining four-colour outcomes. Bob wins both.

[Lean theorem](Four.lean) · [Revised paper](../five/reversal.pdf) · [中文说明](REPORT.zh-CN.md) · [Log](verification.txt)

The control proof in each graph takes the palette size as an argument. With four colours, once b has been filled there are at most three colours absent from B and b. For the satellite exit we need a colour v absent from the controls and barred from any vacant A, E or B by a previous move on S, T or a cycle, respectively. The colour of b itself can be used at the root, since it is forbidden throughout U. It need not remove another colour. There are at most two colours left to account for beyond v. The satellite and root arguments of the respective graph now apply with q equal to v.

The same 11,387 decisions work in both control games. The Python replay uses the tighter outside-move threshold of seven and requires only single-colour satellite exits. The abstract roles contain no cycle or tree identifiers. The proofs lifting them to legal play are specific to each graph.

From this directory run `python verify.py`, or specify `157` or `1025` to check one graph. Use Python 3.10+ and Lean 4.24.0. Set LEAN to the executable path if necessary. Each build starts in an empty directory and imports the original graph and [first-block audit](../audit/README.md) before checking `Zhu.Audit.exactGame`. The checker uses native evaluation and trusts the Lean compiler. Run `python replay.py` for only the independent finite replay. The optional [search program](search.cpp) outputs [the policy](four.txt) with the column order of the original five-colour project and four sorted masks.

The two negative outcomes impose a constraint on attempts to find a four-to-five reversal. They do not settle that question for other graphs. See [sources and limitations](../SOURCES.md).
