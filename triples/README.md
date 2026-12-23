# Five versus six with eleven cycles

Both graphs are connected. Alice wins with five colours and Bob wins with six, and every smaller palette loses for Alice.

| Graph | Vertices | Edges | Chromatic number | Game chromatic number |
|---|---:|---:|---:|---:|
| [H](141.edges) | 141 | 1,223 | 3 | 5 |
| [G](145.edges) | 145 | 1,233 | 5 | 5 |

[Paper](triples.pdf) · [LaTeX](triples.tex) · [中文报告](REPORT.zh-CN.md) · [Graph generator](graph.py) · [Verification record](verification.txt)

## Why a triple comes first

Split eleven units into classes of six and five. Each unit contains a six-cycle and its private root. Put an S satellite on every triple within a class and a T satellite on every pair within a class. Assign each satellite to the least index in its support. At most six moves on roots, cycles or satellites have occurred when Bob needs to make his choice. At least five regions are untouched, so three are in one class.

Bob plays on their S. After Alice replies, two of their units and their assigned T satellites are untouched. Bob plays on the T of that pair. Now only the units themselves matter. Alice can touch at most one, and Bob plays on the other root. An outside satellite can still affect a chosen cycle. The [final-cycle proof](Five/End.lean) handles this by showing what every full proper completion must retain.

The [counting lemma](Blocks.lean) proves a restricted optimum of 141 for odd orders with nine controls, disjoint blocks of the two types specified in the paper and the requirement of tolerating six arbitrary marks. It says nothing about the minimum order among all counterexamples.

## What the formal proofs check

* [Five.Main](Five/Main.lean) and [Five.Audit](Five/Audit.lean) give the graph, the full game, the four-colour lower bound and the immediate-stop rule for H. [Five.Space](Five/Space.lean) and [Five.Tree](Five/Tree.lean) implement the triple and pair choices.
* [Join.Main](Join/Main.lean) proves the equal-parameter result for G. The [five-colour transfer](Join/Lift.lean) depends on a fixed first move at vertex 0. The six-colour proof includes openings on the four new vertices and a separate [descent](Join/Tree.lean).

## Reproduction

Use a checkout of the repository. With Python 3.10+ and Lean 4.24.0, run from the repository root. Set LEAN to the absolute path of the executable if needed.

```sh
python triples/verify.py --only python
python triples/verify.py
```

The script builds in a fresh temporary directory. This directory supplies all changed Lean modules. Unchanged modules come from [five/157](../five/README.md) and [exact](../exact/README.md). It reuses their original abstract policies, the [four-colour policy](../four/four.txt) and their respective named-colour replay programs. The original C++ generators are optional. The graph checks and the proofs realising moves on the two new graphs are specific to this construction. [Independent checks](independent.py) include incidence reconstruction, the 2,772 projected replies, the local game and the five-colour opening. [Clique checks](check.py) and [block counts](count.py) are separate. The Lean proof uses native_decide and trusts the compiler and native evaluator.

For previous work and limitations see the [sources](../SOURCES.md). Research draft, without claims of priority, global minimality or peer review.
