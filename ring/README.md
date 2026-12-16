# A list-game criterion on all simple cycles

[Paper](cycles.pdf) · [LaTeX](cycles.tex) · [中文说明](REPORT.zh-CN.md) · [Lean theorem](Ring/General.lean) · [Verification](verification.txt)

Bob starts on a blank cycle. Colours 1 and 2 are in every list. Before play, retain any subset of the extra colours, deleting the others everywhere. Call the lists robust when Alice can win for every such choice. The choice is known to both players.

**Theorem.** Robustness holds exactly on the four-cycle with arbitrary lists of this form, or on the six-cycle when each vertex offering an extra colour has a distinct nonadjacent vertex offering the same colour. In particular, checking every extra colour separately suffices. A single fixed list assignment may allow Alice to win without meeting this stronger criterion.

[Cycles.all_cycles](Ring/General.lean) handles arbitrary lengths at least three and arbitrary offers indexed by natural numbers. [Ring.reply](Ring/Reply.lean) gives the stronger response on the six-cycle. After the first reply, Bob may pass or use arbitrary extra colours and Alice needs only base colours. The first reply must still be available when applied inside a larger game.

Run `python ring/verify.py` from the repository root with Python 3.10+ and Lean 4.24.0. Set LEAN to the executable path if necessary. The independent [minimax program](check.py) checks 64 single supports, 1,081 two-support combinations from the 46 passing supports and 30 two-move responses. The tests for longer cycles through length 300 are samples. The [Lean proof](Ring/General.lean) handles every length. Finite decisions use `native_decide` with trust in the compiler and native evaluation.

The classical two-colour reply at distance three appears in [Andres, Game-perfect graphs](https://doi.org/10.1007/s00186-008-0256-3). The [107-vertex construction](../107/README.md) motivates the extra-colour question. See the [source notes](../SOURCES.md). The result concerns a local game and gives no five-versus-six counterexample.
