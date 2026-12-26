# Hybrid supports in the eight-unit model

This is a local covering theorem for the selection step studied in [the 103-vertex paper](../103/clique.pdf). The graph records in this project are unchanged.

[Research note](covering.pdf) · [LaTeX](covering.tex) · [中文报告](REPORT.zh-CN.md) · [Verification](verification.txt) · [Source comparison](../SOURCES.md)

## Result

Split eight units into two classes of four. Choose four intact units and two forbidden units outside them. A support must avoid the forbidden pair. An ordinary support must retain two intact units in one class after any one deletion. A hybrid support can serve directly if it meets at least two intact units, regardless of class. The entire family of supports is chosen in advance. Every pattern needs one successful support.

The table gives the **minimum number of ordinary supports** when the specified number of hybrids may be chosen arbitrarily.

| Patterns | Count | No hybrids | One hybrid | Two hybrids |
|---|---:|---:|---:|---:|
| Two intact per class | 216 | 28 | 21 | 15 |
| All distributions | 420 | 28 | 22 | 16 |

With three hybrids, eleven ordinary supports suffice for all 420 patterns. We make no optimality claim for that construction. The test ignores occupied satellites, other colour constraints and which patterns can be forced. These bounds alone establish no win in the colouring game.

## Verification

Use Python 3.10 or later and Lean 4.24.0 with Std. The command below runs two set-based checks, then builds the Lean modules in a fresh temporary directory. To select a Lean executable, set the environment variable `LEAN` to its absolute path.

```sh
python verify.py
```

The options `--only python` and `--only lean` select one part. No optimisation package is needed. The Lean proofs employ `native_decide`, with compiler and runtime trust. The Python checks use assertions and require no nonstandard modules.

- [Hybrid21.lean](Hybrid21.lean) defines the balanced problem and proves the one-hybrid optimum 21. Its table is checked for every hybrid mask and every ordinary mask. [check_single.py](check_single.py) checks the weights from [dual.json](dual.json) using sets.
- [Orbit.lean](Orbit.lean) relates the fast tests to the deletion rule. It checks the relabellings and every reduction of supports to sizes two through four.
- [Ordinary.lean](Ordinary.lean) proves both 28 bounds via a rounded inequality for each same-class forbidden pair.
- [HybridPair.lean](HybridPair.lean) proves the two-hybrid optima and the one-hybrid full optimum. Two equal hybrid supports have exactly the effect of one. The file also proves the three-hybrid construction. [check_pairs.py](check_pairs.py) independently classifies the pairs by membership counts and decodes the integer certificates.

In each packed record the first field is 256 times the first mask plus the second, the second field is the capacity, and the third field is a hexadecimal integer. Read the integer in groups of 32 bits from the low end. Bits 0–7 encode the intact set, bits 8–15 the forbidden pair, and bits 16–31 the weight. Intact mask zero denotes a pure-pair inequality. The two supplemental tables replace three full-family certificates and two equal-pair certificates respectively. The checker validates each inequality directly.

The masks use bit positions 0 through 3 for the first class and 4 through 7 for the second. The results are suitable for independent review. Priority, game-level optimality and peer review are unestablished.
