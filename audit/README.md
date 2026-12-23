# First-block rule and nonmonotonicity

[107 vertices](AtSix.lean) · [157 and 1025 vertices](AtFive.lean) · [Shared proof](Rules.lean) · [Checks](verification.txt)

The original completion predicate can continue a play after a blank vertex has lost every colour. In the ordinary game that position ends the play immediately. The results do not depend on this choice.

* `Zhu.Audit.Immediate` permits a move for either player only if no blank is blocked. Alice starts on the empty board. She must force a full proper colouring. There are no passes.
* `standard` proves equivalence to the original predicate at every proper partial colouring, for either turn and any palette on the given graph. A winning continuation needs a proper full extension. A blocked blank rules out such an extension.
* `exclusive` rules out simultaneous wins. Together with the original determinacy theorem this yields `complement`, equating a Bob win with the absence of an immediate-rule Alice win.
* `Zhu.Audit.checked` applies these facts to the actual graph witness. It refutes both one-step monotonicity and the claim that Alice wins with every palette above the minimum winning size. In the five-colour cases the minimum belongs to {4,5}. The [subsequent four-colour proof](../four/Four.lean) determines it to be five in both cases. On the 107-vertex graph the minimum is six.

The shared equivalence proof introduces no new native evaluation. The full results still depend on native evaluation and the Lean compiler. This audit imports the existing graph definitions and strategy proofs. It is an additional formal check within the same project, with no claim of external review.

## Reproduction

Use Python 3.10+ and Lean 4.24.0. From the repository root run `python audit/check.py 157`, replacing 157 by 107 or 1025 as desired. Omit the argument to check all three. The executable can be supplied through the LEAN environment variable. Each build uses its own temporary directory. The runner writes a one-line module named Verified importing that graph's Main, so the same Rules source works with both module layouts. It rebuilds the original Lean sources and runs the project's independent Python checks. Large native evaluations may take many minutes.

## 中文摘要

新增证明要求任一空点无合法颜色时立即停局。对任何合法局面、任一方行棋及任意颜色数，原先的完成着色判据与这一规则下的 Alice 必胜等价，且 Bob 必胜等价于 Alice 不能必胜。三张图都直接否定了逐色单调性和超过最小获胜色数就始终能赢的命题。157 点和 1025 点图的四色胜负仍未判定。原图和策略不变。全局结论仍依赖 Lean 的原生计算，未经过第三方同行评议。
