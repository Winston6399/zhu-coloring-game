# Palette monotonicity in the vertex colouring game

**Both chromatic numbers equal five on 103 vertices.** Identify a vertex of a five-clique with vertex 8 of the 99-vertex graph below. The resulting connected graph has 742 edges. Alice wins with five colours and Bob wins with six. A separate covering theorem gives sharp thresholds of 16 and 22 blocks for two local tests on eight units.

[Construction](103/README.md) · [Paper](103/clique.pdf) · [中文报告](103/REPORT.zh-CN.md) · [Game proof](103/Five/Audit.lean) · [Local bounds](103/Eight22.lean) · [Verification](103/verification.txt)

**Three hybrids on eight units, 27 December 2026.** Eleven ordinary supports are optimal for the 420 local tests, even with no restriction on the three hybrid sizes. Twelve ordinary supports still force three four-element hybrids. Thirteen permit a triple of sizes 3, 3 and 2. In the specified graph template, every passing 97-vertex proposal loses for Alice with five colours. So does every passing 99-vertex proposal in which each hybrid has size at least four. The game for smaller hybrids at order 99 remains open in this study.

[Model and proofs](three-hybrids/README.md) · [Research note](three-hybrids/obstruction.pdf) · [中文报告](three-hybrids/REPORT.zh-CN.md) · [Lean for order 97](three-hybrids/Barrier/Unrestricted.lean) · [Lean for order 99](three-hybrids/Barrier/General.lean)

**Local covering bounds on eight units, 27 December 2026.** With zero, one or two hybrid supports, the minimum ordinary support counts are 28, 21 and 15 for the 216 balanced patterns. For all 420 patterns the counts are 28, 22 and 16. For three hybrids, the [new sharp minimum](three-hybrids/README.md) for the full test is eleven. These results concern a single local step. The graph records above and below are unchanged.

[Definition and checks](hybrid-cover/README.md) · [Research note](hybrid-cover/covering.pdf) · [中文报告](hybrid-cover/REPORT.zh-CN.md) · [Lean certificates](hybrid-cover/HybridPair.lean)

**Five versus six on 99 vertices.** A connected graph with 732 edges has chromatic number three and game chromatic number five. A second connected graph on 105 vertices and 746 edges has both chromatic numbers equal to five. On both graphs Alice wins with five colours and Bob wins with six. The same control policies work on both graphs, with separate Lean proofs.

[Construction and verification](compact/README.md) · [Paper](compact/palette.pdf) · [中文报告](compact/REPORT.zh-CN.md) · [99 vertices](compact/H99/Five/Audit.lean) · [105 vertices](compact/G105/Five/Audit.lean)

**A direct bridge on 109 vertices.** Joining the five-clique to a control saves two vertices. The resulting connected graph has 808 edges and both chromatic numbers equal to five. Alice wins with five colours and Bob wins with six. The new six-colour policy distinguishes a prohibition on one control from a prohibition on all three.

[Construction](109/README.md) · [Paper](109/control.pdf) · [中文报告](109/REPORT.zh-CN.md) · [Lean theorem](109/Five/Audit.lean) · [Verification](109/verification.txt)

**Five versus six with both chromatic numbers equal to five.** A connected graph on 111 vertices and 815 edges improves the 125-vertex bound in this repository. A single bridge attaches a five-clique. Alice protects the endpoint while maintaining the two-colour defence on the cycles.

[Construction](111/README.md) · [Paper](111/bridge.pdf) · [中文报告](111/REPORT.zh-CN.md) · [Lean theorem](111/Five/Audit.lean) · [Verification](111/verification.txt)

**Five versus six on 105 vertices.** This connected graph has 802 edges, chromatic number three and game chromatic number five. A single hybrid satellite covers the case of two surviving units in each class. A separate argument lets Bob choose the root colour after Alice replies.

[Construction](105/README.md) · [Paper](105/hybrid.pdf) · [中文报告](105/REPORT.zh-CN.md) · [Lean theorem](105/Five/Audit.lean) · [Verification](105/verification.txt)

**Six versus seven on 93 vertices.** A connected graph with 762 edges, chromatic number three and game chromatic number six. Bob can reuse an early satellite move in the final attack, saving six vertices over the 99-vertex graph.

[Construction](93/README.md) · [Paper](93/witness.pdf) · [中文报告](93/REPORT.zh-CN.md) · [Lean theorem](93/Lean/Main.lean) · [Verification](93/verification.txt)

**Five versus six on 121 and 125 vertices.** Both connected graphs have game chromatic number five. The 125-vertex graph also has chromatic number five. Bob can leave two colours available until Alice replies to his first satellite move. He then forces all three odd positions of a six-cycle to need the same colour. A reserve vertex keeps a fifth ordinary region available for the two-satellite attacks.

[Construction](split/README.md) · [Paper](split/split.pdf) · [中文报告](split/REPORT.zh-CN.md) · [121-vertex result](split/Five/Audit.lean) · [125-vertex theorem](split/Join/Main.lean) · [Verification](split/verification.txt)

**Five versus six on 129 and 133 vertices.** Both connected graphs have game chromatic number five. On the 133-vertex graph the ordinary chromatic number is also five. Tracking repeated colours releases Bob from needing three untouched units in the same class. A separate theorem proves minimum size and uniqueness for a specified covering problem on ten units.

[Ten-cycle construction](ten/README.md) · [Paper](ten/wide.pdf) · [中文报告](ten/REPORT.zh-CN.md) · [129-vertex theorem](ten/Five/Audit.lean) · [133-vertex theorem](ten/Join/Main.lean) · [Covering theorem](ten/Bound.lean) · [Verification log](ten/verification.txt)

**A sharp bound for the 129-vertex design.** With the twenty second-step pairs fixed, two coverage conditions force at least thirty first-step supports, even if each may be an arbitrary subset of the ten units. The unique minimum family consists of twenty triples and ten complements of singletons. The bound applies only under those coverage conditions.

[Proof and scope](joint/README.md) · [中文证明](joint/proof.zh.md) · [Lean classification](joint/Four.lean) · [Independent finite check](joint/verify4.py)

**Five versus six on 141 and 145 vertices.** Both connected graphs have game chromatic number five and lose with six colours. Their chromatic numbers are three and five, respectively. Bob narrows his choice from a triple to a pair and then to one of eleven cycles. The paper proves a sharp bound under two restricted construction rules.

[Earlier construction](triples/README.md) · [Paper](triples/triples.pdf) · [中文报告](triples/REPORT.zh-CN.md) · [141-vertex theorem](triples/Five/Audit.lean) · [145-vertex theorem](triples/Join/Main.lean) · [Verification log](triples/verification.txt)

**Below one hundred vertices.** A connected graph on 99 vertices and 984 edges has chromatic number three and game chromatic number six. Alice wins with six colours and Bob wins with seven. We need only one extra colour to survive at the distinguished cycle position. An earlier transition in one branch reduces the required broad satellites from fourteen to eight. Eight is optimal for the two new local covering tests.

[99-vertex result](99/README.md) · [Paper](99/witness.pdf) · [中文报告](99/REPORT.zh-CN.md) · [Lean theorem](99/Lean/Main.lean) · [First-block rule](99/Lean/Audit.lean) · [Covering bound](99/Lean/Cover.lean) · [Verification log](99/verification.txt)

**Earlier exact-five construction.** On a connected graph with 161 vertices and 1,260 edges, both parameters equal five, yet Bob wins with six colours. Identifying a vertex of a five-clique with the opening vertex preserves Alice's five-colour strategy. A new certificate handles all six-colour openings, including those inside the clique.

[Construction and reproduction](exact/README.md) · [Paper](exact/exact.pdf) · [中文报告](exact/REPORT.zh-CN.md) · [Lean theorem](exact/Join/Main.lean) · [Verification log](exact/verification.txt)

**Five colours versus six on 157 vertices.** Alice wins with five colours and Bob wins with six on a connected 1,250-edge graph of chromatic number three. The result also holds on a 1,025-vertex graph with a different satellite arrangement. Both have game chromatic number five. A [shared four-colour certificate](four/README.md) proves Bob wins with four on each graph.

[Construction and reproduction](five/README.md) · [Paper](five/reversal.pdf) · [中文报告](five/REPORT.zh-CN.md) · [Lean theorem](five/157/Five/Main.lean) · [Verification log](five/157/verification.txt)

[First-block rule audit](audit/README.md) · [Lean proof](audit/Rules.lean) · [Updated literature check](SOURCES.md#publication-check-on-22-december-2026)

**107 vertices, 1,305 edges.** On this connected graph Alice wins with six colours and Bob wins with seven. Its chromatic number is three and game chromatic number is six. Bob can now colour the root last. Nine cycles and two classes of pair satellites, supported by fourteen broad and three reserve satellites, suffice. The formal proof covers all palettes from one to seven.

[107-vertex result](107/README.md) · [Paper](107/witness.pdf) · [中文报告](107/REPORT.zh-CN.md) · [Lean theorem](107/Lean/Main.lean) · [Verification log](107/verification.txt)

[Local covering bounds](limit/README.md) · [Two-page proof](limit/cover.pdf) · [中文说明](limit/REPORT.zh-CN.md) · [Lean theorem](limit/Limit/Main.lean)

Under the two stated covering requirements, 16 pair satellites and 14 broad satellites are optimal. This is a bound for a fixed strategy design. The minimum order of a reversal remains unknown here.

[Cycle list-game criterion](ring/README.md) · [Paper](ring/cycles.pdf) · [中文说明](ring/REPORT.zh-CN.md) · [Lean theorem](ring/Ring/General.lean)

With Bob starting and two permanent colours, the cycle lists that remain winning for Alice under every whole-colour deletion have a simple characterisation. This is a separate local result.

[Paired-region obstruction at five colours](pairs/README.md) · [中文报告](pairs/REPORT.zh-CN.md) · [Lean theorem](pairs/Pair/Main.lean) · [Verification](pairs/verification.txt)

Changing the sizes of U, A and B or their induced graph cannot yield a five-colour Alice win in this family. The proof applies even with just two reserves and no broad satellites. Run `python pairs/verify.py`.

[123-vertex result](123/README.md) · [Paper](123/witness.pdf) · [中文报告](123/REPORT.zh-CN.md) · [Lean theorem](123/Lean/Main.lean) · [Verification log](123/verification.txt)

[137-vertex result](137/README.md) · [Paper](137/witness.pdf) · [中文报告](137/REPORT.zh-CN.md) · [Lean theorem](137/Lean/Main.lean) · [Verification log](137/verification.txt)

[Five-colour obstruction](wide/README.md) · [中文说明](wide/REPORT.zh-CN.md) · [Lean theorem](wide/Wide/Main.lean) · [Verification log](wide/verification.txt)

The five-colour obstruction now covers arbitrary sizes of U, A and B and all choices of edges in their union under the stated remaining incidences. Run `python wide/verify.py` for the general proof and its 137-vertex instance.

[179-vertex result](179/README.md) · [Paper](179/witness.pdf) · [中文报告](179/REPORT.zh-CN.md) · [Lean theorem](179/Lean/Main.lean) · [Verification log](179/verification.txt)

[187-vertex result](187/README.md) · [Paper](187/witness.pdf) · [中文报告](187/REPORT.zh-CN.md) · [Lean theorem](187/Lean/Main.lean) · [Verification log](187/verification.txt)

Run `python 99/verify.py` for the 99-vertex proof and `python 107/verify.py` with Lean 4.24.0 for the 107-vertex proof. Earlier versions have their own verification scripts. The files at the repository root document the previous 229-vertex result. The [obstruction theorem](obstructions/README.md) treats a separate family of unsuccessful five-colour reductions.

## Earlier 229-vertex reversal

**Alice wins with six colours. Bob wins with seven.** The same connected simple graph has 1,619 edges, chromatic number 3 and game chromatic number 6. Every game starts with a blank board and Alice to move. Players colour one vertex per turn, with a common palette and no passes.

[Paper (PDF)](witness.pdf) · [LaTeX](witness.tex) · [中文研究报告](REPORT.zh-CN.md) · [Lean theorem](Lean/Main.lean) · [Edge list](229.edges) · [Sources](SOURCES.md)

| Palette size | Winner | Main proof dependency |
| --- | --- | --- |
| 1, 2 | Bob | Triangle on 7, 15 and 16 |
| 3, 4, 5 | Bob | Control certificates, tree descent and cycle endgame |
| 6 | Alice | Opening, protected colours, slot counts and parity |
| 7 | Bob | Control certificate, tree descent and cycle endgame |

This is a research draft with a Lean 4 formalisation. No claim of minimality, worldwide priority or external peer review is made. The answer to Zhu's question comes from the earlier [Davis project](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/). Its [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/) reports 4,325 vertices at six versus seven. That construction also has ordinary chromatic number six and treats arbitrary finite intervals. This repository treats the smaller fixed graph.

## Reproduce the result

Use Python 3.10 or newer and Lean 4.24.0. Lean's standard library suffices. With elan, the included `lean-toolchain` selects the version. Alternatively, point the `LEAN` environment variable at the executable. From the repository root run

```sh
python verify.py
```

The script builds all dependencies of [Main.lean](Lean/Main.lean) in a new temporary directory with warnings treated as errors. It also runs the independent Python checks. Use `--only lean` or `--only python` to run one part. The checks require no network access once the tools are installed. See [verification output](verification.txt).

- [Graph.lean](Lean/Graph.lean) defines adjacency on `Fin 229` and proves equality with the supplied zero-based edge list. Read [Game.lean](Lean/Game.lean) for legal moves, the initial position and Alice's objective. The Boolean turn parameter in `Wins` is true at Bob's turn.
- [Alice.lean](Lean/Alice.lean) proves `Zhu.Six.six`. [Two.lean](Lean/Two.lean) handles the two-protected-colour case. [Tempo.lean](Lean/Tempo.lean) gives the parity argument.
- [Control.lean](Lean/Control.lean) checks the finite policy. [Sim.lean](Lean/Sim.lean) relates its states to genuine moves. [Reserve.lean](Lean/Reserve.lean), [Tree.lean](Lean/Tree.lean), [End.lean](Lean/End.lean) and [Trap.lean](Lean/Trap.lean) implement the passage to a losing leaf. [Bob.lean](Lean/Bob.lean) proves the global losses.
- [Main.lean](Lean/Main.lean) proves `Zhu.reversal` and `Zhu.witness`. The latter gives positive Bob strategies via finite determinacy with a blocked-vertex stopping rule.

**Trust boundary.** The proof uses `native_decide` for finite computations. The reported dependencies are `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. This includes trust in the Lean compiler and native evaluation. No external solver output is assumed true. The Python programs cross-check the graph, local play and Bob's policies. The global proof uses Lean.

## Data and discovery

The four text files are policies. Rows contain six counters, one sorted mask per colour, a move type, and a zero-based index into the sorted list. See Section 5 of the paper for the coding and the independent acceptance test.

| Colours | Data | Decision rows |
| --- | --- | ---: |
| 3 | [exact3.txt](exact3.txt) | 434 |
| 4 | [exact4.txt](exact4.txt) | 4,144 |
| 5 | [exact5.txt](exact5.txt) | 13,366 |
| 7 | [c7-0.txt](c7-0.txt) | 29,560 |

[graph229.py](graph229.py) reconstructs the graph and compares two generators. [check229.py](check229.py) checks each policy using sets of named colours. [cycle_check.py](cycle_check.py) checks local cycle positions. The C++ search programs are optional. Example discovery commands for a separate scratch directory follow. A search failure has no mathematical force.

```sh
g++ -O3 -std=c++17 cap.cpp -o cap
./cap 7 2 trial7.txt 0
g++ -O3 -std=c++17 -DCOLORS=5 exact.cpp -o exact5
./exact5 7 1 trial5.txt 12
```

Replace 5 by 3 or 4 for the other small palettes. The shipped certificates are the inputs to the formal proof. [SHA256SUMS](SHA256SUMS) records the release files.

## A structural obstruction

A five-colour reduction leads to a family on which Bob wins with both five and six colours. The [research note](obstructions/README.md) and [Chinese report](obstructions/REPORT.zh-CN.md) give the general theorem, a 99-vertex instance and a separate Lean verification procedure. That graph differs from the [99-vertex reversal](99/README.md).
