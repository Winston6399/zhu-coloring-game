# Sources and scope of the comparison

Literature check updated on 22 December 2026, Singapore time.

1. Xuding Zhu, [The Game Coloring Number of Planar Graphs](https://doi.org/10.1006/jctb.1998.1878), *Journal of Combinatorial Theory, Series B* 75 (1999), 245–258. The motivating question is Question 1. The title refers to planar graphs, while the monotonicity question concerns the game on general graphs. See also the [author's preprint](https://www.math.nsysu.edu.tw/~zhu/papers/game/planar.pdf#page=11).
2. Lawrence Hollom, [On monotonicity in Maker–Breaker graph colouring games](https://arxiv.org/abs/2308.03528), *Discrete Applied Mathematics* 347 (2024), 131–138, Questions 1.1 and 1.2. This repository concerns the ordinary vertex game.
3. Cinna Davis, OpenAI Codex and contributors, [Arbitrarily long losing intervals in the vertex coloring game](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/), with the [source and verification record](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/), dated 12 December 2026. The audit reports 4,325 vertices for the parameters 6 and 7. The earlier project establishes a general family with equal chromatic and game chromatic numbers. Its online record describes the review status of its own proof.
4. [Issue 1567](https://github.com/1337isnot1337/solved-conjectures/issues/1567) and the [grouped bipartite construction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/groups.md) document earlier work on opening reductions, list obstructions and endgames, including the contribution credited to Antamansid.
5. A privately supplied, unpublished note and generator, `zhu_2311.py`, discusses a 2,311-vertex construction. We credit that source for its two-board reduction and reduced leaf construction. Authorship and public bibliographic details remain unconfirmed. The private file is not distributed. Reproduction of the present theorem needs no material from it.

The present project investigates a single board, a six-cycle with one satellite per leaf, early exits using colours already present on cores or satellites, and formal verification of the resulting fixed graph. The construction and proof development used OpenAI Codex. The public account hosting this repository is not evidence of the authorship of earlier sources.

Searches covered web, arXiv and GitHub results in English and Chinese, including both spellings of colouring, the names Zhu, Hollom and Davis, the counts 4,325, 2,311 and 229, and terms including `six-cycle`, `C6`, `monotonicity`, `palette`, `smaller` and `图着色博弈`. We did not locate an identical public derivation in the material searched. Recent work may be missing from indexes, and private work cannot be excluded. No priority or minimum-order conclusion follows from this search. No external peer review is claimed.


## Follow-up on 17 December 2026

The 107-vertex revision uses nine six-cycles and plays the selected root last. Searches for the new vertex counts and the local game included both spellings of colouring, Zhu, Davis, game-perfect graphs, cycle lists and extra colours. A query on covering designs informed the background reference in the [local covering note](limit/README.md). Earlier network interruptions during the 123-vertex follow-up and incomplete indexing limit the scope of the comparison.

The response at distance three on a two-colour six-cycle is already explicit in S. D. Andres, [Game-perfect graphs](https://doi.org/10.1007/s00186-008-0256-3), 2009, discussion of Figure 2, with a rule allowing Alice to skip her opening move. This attribution applies to earlier versions of this project as well. See also D. Andres and E. Lock, [Characterising and recognising game-perfect graphs](https://doi.org/10.23638/DMTCS-21-1-6), 2019, for the breaker-first convention. The [cycle note](ring/README.md) studies arbitrary supports under removal of whole extra colours. No general priority claim is made.

## Five colours versus six

The [157-vertex and 1,025-vertex constructions](five/README.md) use separate control vertices for two kinds of satellite. The omitted pairs intersect in one vertex. This changes both the opening invariant and the final plan. The 157-vertex construction shares one type across all unordered pairs of groups and uses a certificate restricted to a single extra colour. The earlier [107-vertex construction](107/README.md) concerned six versus seven.

On 17 December 2026 (Singapore time) we revisited the Davis proof and audit above and searched for Zhu, Hollom, Davis, palette monotonicity, five versus six, and the vertex counts, with both English spellings and Chinese queries. We did not identify an identical five-versus-six construction in the results reviewed. Index coverage, especially for recent work, is incomplete. This is no certification of priority, optimality, or independent peer review. Codex was used for research, implementation, proof development and drafting.

## Publication check on 22 December 2026

Alex Gu, [The graph colouring game is not monotone in the number of colours](https://doi.org/10.5281/zenodo.25152417), gives a separate counterexample family. The [archived paper source](https://github.com/PalomarArchive/FireflySentinel--wp-open-math-problem-llm-experiment--d9ecccaab5b3/blob/1e2125380378bbc64f20a7c2848604f490f4463f/colouring-game/paper/colouring-game-monotonicity.tex) states the transition from 2s+1 to 2s+2 for integers s at least 47. The [archived Lean statement and proof entry point](https://github.com/PalomarArchive/FireflySentinel--wp-open-math-problem-llm-experiment--d9ecccaab5b3/blob/1e2125380378bbc64f20a7c2848604f490f4463f/colouring-game/lean/Solution.lean) give 101 colours versus 102 colours. These counts are palette sizes. We checked the text and theorem statement, without independently rebuilding Gu's project. The Zenodo title was checked against DataCite. This citation was added in the December 22 revision.

We also revisited the Davis construction and verification record above. Its reported 4,325-vertex example concerns six versus seven colours. The project gives a stronger interval conclusion for starting palettes of at least six. Here the focus is on small fixed graphs and the five-to-six transition. We do not claim the first solution or first Lean formalisation.

The search covered web and arXiv results, GitHub repositories, issues and comments, including the [discussion of the construction](https://github.com/1337isnot1337/solved-conjectures/issues/1567) and [a formal conjecture proposal](https://github.com/google-deepmind/formal-conjectures/issues/10440). Queries combined both spellings of colouring, Zhu, Davis, Gu, monotonicity, game chromatic number, 107, 157, five versus six, and Chinese equivalents. No matching construction of order 107 or 157 was identified in the results reviewed. Indexing and access are incomplete. This does not establish priority or optimality.

See the [formal rule audit](audit/README.md) for the additional immediate-stop proofs.
