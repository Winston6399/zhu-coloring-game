# Sources and scope of the comparison

Literature check updated on 27 December 2026, Singapore time.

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

## Exact five on 23 December 2026

The [161-vertex graph](exact/README.md) identifies the opening vertex of the [157-vertex graph](five/README.md) with a vertex of a five-clique. The use of a distinguished opening and clique attachments has a precedent in the [Davis project](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/). The [audit page](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/) now describes a Lean theorem for all integers 6 ≤ k < L, with both chromatic parameters equal to k and Bob winning with k+1 through L colours. Its stated formal scope excludes the order calculation. We checked the online scope statement without rebuilding that project.

For k = 5 we use one copy and a new six-colour policy. The extra vacancy count, colour masks on the new clique, and restricted copies at U are important to that proof. We checked English and Chinese web results and arXiv- and GitHub-targeted queries for Zhu, the game chromatic number, five versus six, Davis, 157 and 161. We found no matching exact-five construction in the results inspected. Recent or unindexed work could be missing. This is a fixed-graph result without any assertion of priority, minimum order, external review or a longer interval at five.

## Below one hundred on 23 December 2026

The [99-vertex witness](99/README.md) adapts this project's [107-vertex graph](107/README.md), including its opening strategy, choice of a root after satellite moves, and the formal proof infrastructure. It changes the control policy, the broad incidence system, and the guarantee required of the extra colours in the endgame. The local bound in [Cover.lean](99/Lean/Cover.lean) uses different tests from the [earlier covering note](limit/README.md). The [other graph of order 99](obstructions/README.md) illustrates a failed reduction.

We searched for 99 and 107 vertices, Zhu, Davis, Gu, monotonicity, the game chromatic number and six versus seven, including both English spellings, Chinese queries and searches targeting GitHub and arXiv. The search returned the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). We identified no matching 99-vertex reversal in the results reviewed. Some targeted queries returned few relevant results. The search cannot establish priority or minimality.

## Triples and pairs on 24 December 2026

The [141- and 145-vertex graphs](triples/README.md) reuse the colour policies of this project's [157-vertex example](five/README.md), its [four-colour certificate](four/README.md), and the [161-vertex clique extension](exact/README.md). The two types of satellite, the reduction to six-cycles, the clique transfer and these control policies are earlier ingredients. The new incidence argument uses all triples and pairs within classes of six and five units. The counting bound covers only the two specified block types with the six-mark and odd-order requirements.

English and Chinese web queries covered Zhu, Gu, Davis, graph colouring and coloring games, monotonicity, five versus six and the orders 141 and 145. We also tried GitHub- and arXiv-targeted queries. Results included the [Davis research history](https://itsdavis.com/solved-conjectures/history/) and its [repository](https://github.com/1337isnot1337/solved-conjectures). No matching construction was identified in the results inspected. Several searches returned little relevant material. This check does not establish priority, completeness of coverage or minimality.

## Ten cycles on 24 December 2026

The [129- and 133-vertex examples](ten/README.md) build on our [triples and pairs](triples/README.md) construction and adapt parts of that paper. We retain the two satellite types and five-colour defence. We give a different control certificate, a separate exit using one edge, a test for repeated colours on cycles, and a restricted covering theorem. The earlier bound for complete triples and pairs does not cover this design with ten additional supports each omitting a single unit.

We rechecked the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Web searches included the names Zhu, Davis and Gu, both spellings of the game, monotonicity, five versus six, the orders 129 and 133, and Chinese equivalents. We tried GitHub- and arXiv-specific queries. The direct retry for the Gu sources failed to connect, so the Gu citation rests on the earlier source check above. No matching construction was found in the material inspected. Incomplete indexing and access preclude a conclusion about priority. The bound on ten supports does not establish minimum graph order.

## Joint covering bound on 24 December 2026

The [joint bound](joint/README.md) extends this project's [single-test bound](ten/Bound.lean). The new proof permits all first-step supports to serve either or both sets of tests. It reuses the counting lemmas and the score for a singleton complement. It changes the other bonuses to accommodate simultaneous use and proves uniqueness up to permutation.

We revisited the [Davis reversal](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [source audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Searches included Zhu, both spellings of colouring game, 129 vertices, Chinese equivalents, separating systems, generalized covering designs and cover-free families on hypergraphs. The last topic includes [work on hypergraph-constrained group testing](https://doi.org/10.1007/s10878-026-01429-0), where the aim is to identify defective vertices or edges. Here test B can be viewed as separating one point from a prescribed four-set, while A permits several different surviving subsets. We found no matching two-test classification in the material inspected. Some queries returned little relevant material. This is a limited check and establishes no priority claim.

## Independent satellite colours on 24 December 2026

The [121- and 125-vertex graphs](split/README.md) reuse the units, five-colour defence and clique attachment of earlier examples. The paper and Lean modules adapt material from [ten](ten/README.md), [triples](triples/README.md) and their dependencies. We change the support family, the controller and its reserve accounting, and add an endgame with a delayed colour choice. The two-satellite attacks now require five intact regions. This avoids the second test in the [joint lower bound](joint/README.md), whose hypotheses thus do not apply.

We checked the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/), and tried the [Gu DOI](https://doi.org/10.5281/zenodo.25152417) again. The DOI was inaccessible in this check, so we rely on the earlier record above for Gu. Queries included 121 and 125 vertices, both spellings of the game, Zhu, Davis, Gu, five versus six, palette monotonicity, Chinese terms and targeted GitHub and arXiv searches. We found no matching construction in the results reviewed. Several searches returned little relevant material. This check cannot establish global priority or minimum order.

## Reusing a satellite on 24 December 2026

The [93-vertex construction](93/README.md) adapts the [99-vertex graph](99/README.md), including its six-colour defence, local list analysis and proof infrastructure. The new part is an early choice of a broad satellite whose colour and usable regions remain available for a later attack. The earlier lower bound on choosing a fresh satellite has different hypotheses.

We revisited the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Searches in English and Chinese included 93 vertices, Zhu, Davis, Gu, six versus seven, and monotonicity with both spellings of colouring. The few relevant results reviewed did not identify a matching example. We rely on the existing reference record for Gu. This comparison does not establish priority or minimum order.

## A hybrid satellite on 24 December 2026

The [105-vertex graph](105/README.md) uses the [five-colour opening](five/README.md), the [split-colour endgame](split/README.md) and the idea of [preserving an earlier move](93/README.md). The hybrid satellite, the two-plus-two case and a choice between two private-root colours after the final reply are the changes studied in this revision.

We revisited the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Searches included both spellings of graph colouring game, Zhu, Gu, Davis, monotonicity, five versus six, 105 vertices and Chinese equivalents. The relevant results reviewed did not show the same construction. The comparison with Gu relies on the December 22 record above. The search cannot settle priority or minimum order.

## A bridge to a five-clique on 24 December 2026

The [111-vertex construction](111/README.md) adapts the [105-vertex graph](105/README.md). It reuses the three policy tables. A five-clique, protection of its bridge endpoint and a revised opening allow both chromatic numbers to equal five, as in our [125-vertex example](split/README.md).

We revisited the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Further searches included English and Chinese terms for the colouring game and monotonicity, Zhu, Davis, Gu, five versus six and 111 vertices. We found no matching graph in the results reviewed. The comparison with Gu relies on the December 22 record above. This search establishes neither priority nor minimality.

## A direct bridge on 24 December 2026

The [109-vertex construction](109/README.md) transfers the [bridge](111/README.md) to control 8. It uses the [105-vertex endgame](105/README.md) and regenerates the policies with one additional flag per colour. Both bridge papers share text and proofs. The direct attachment and revised certification account for the change in order.

In addition to the source checks for the 111-vertex graph, we searched for 109 vertices, five versus six, monotonicity in the colouring game and the names Zhu, Gu and Davis, including Chinese queries. The [Davis audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/) was among the results. We found no matching example in the material reviewed. This does not establish priority or minimality.

## Sharing satellites on 24 December 2026

The [99- and 105-vertex examples](compact/README.md) build on this project's [hybrid satellite](105/README.md) and [clique defence](111/README.md). The comparison for equal chromatic numbers uses [109 vertices](109/README.md). The article and code reuse the earlier construction, proof text and implementation. The new ingredients include the four-element supports on five units, joint estimates for two and three possible colours, a longer counter and a root move that preserves the bound on the number of affected regions.

We revisited the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). Additional searches included English and Chinese queries for 99 and 105 vertices, five versus six, Zhu, game chromatic number and palette monotonicity. The Gu reference in the article relies on the earlier source check recorded here. We did not obtain a fresh copy of that deposit for this comparison. We found no matching 99-vertex or 105-vertex result with the respective parameters in the material reviewed. Search coverage is incomplete and establishes neither priority nor minimality.

## A clique at vertex 8 on 24 December 2026

The [103-vertex graph](103/README.md) uses the [99-vertex core](compact/README.md). It shares a control with a clique. The [133-vertex construction](ten/README.md) shared the opening vertex, and [109 vertices](109/README.md) used a bridge at vertex 8. We reused the core construction, the counting and endgame arguments, exposition and verification code. Both control checks were adapted and the six-colour policy was regenerated.

We revisited the [Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/). We searched for 103 vertices, game chromatic number, five versus six and palette monotonicity, including Chinese queries. The Gu citation relies on the earlier checks above. The deposit could not be reopened in this search. We found no matching graph in the material reviewed. For the local question we also searched for separating systems and cover-free families. The bounds are elementary results about explicitly restricted configurations. We make no assertion of novelty in general set system theory, global priority or graph minimality.

## Local hybrid supports on 27 December 2026

The [new note](hybrid-cover/README.md) extends [our local test of 24 December](103/Eight22.lean). It allows both kinds of same-class forbidden pairs and optimises the hybrid supports over all subsets. We revisited the [Davis construction](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) and [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/), and checked the [archived Gu paper](https://github.com/PalomarArchive/FireflySentinel--wp-open-math-problem-llm-experiment--d9ecccaab5b3/blob/1e2125380378bbc64f20a7c2848604f490f4463f/colouring-game/paper/colouring-game-monotonicity.tex). Its example uses 101 and 102 colours. The article and code at those sources have their own review and trust status.

Two [reviews](https://github.com/lefttosolve2/open-math-agents/issues/335317) [on 25 December](https://github.com/lefttosolve2/open-math-agents/issues/334845) point to an [adaptation of Davis's proof](https://github.com/lefttosolve2/open-math-agents/blob/44d9717ab261f224b56fc10646ccb68078525612/proofs/wp-vertex-coloring-game.lean). A [ten-vertex example in a review updated on 26 December](https://github.com/lefttosolve2/open-math-agents/issues/244564) concerns a fresh-colour move in an already partially coloured position. Its hypotheses differ from the empty-board game.

We searched public web and arXiv records and GitHub code, commits and issues using colouring and coloring, Zhu, Hollom, Davis, game chromatic number, monotonicity, palette reversal, 99 and 103 vertices, five versus six, four versus five and Chinese equivalents. We also checked references to hybrid supports, separating systems and cover-free families. We found no matching smaller graph or statement of these particular local optima in the material inspected. Indexing and access are incomplete. There is no inference of global priority, general graph minimality or novelty across the theory of set systems.

## Obstruction for three hybrids on 27 December 2026

The [obstruction](three-hybrids/README.md) is a follow-up to the eight-unit local test above. It adapts the earlier game definitions, finite strategy checks and cycle arguments of this repository. The three particular masks come from the [local example](hybrid-cover/HybridPair.lean). The proof here concerns a five-colour loss on a specified family. It adds no positive graph record.

We reopened the [written Davis proof](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/), [audit](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/audit/) and [formalization page](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/formalization/). The formalization page describes the general result for 6 ≤ k < L and explicitly excludes the vertex count and optional endgame searches from its statement. We distinguish that scope from the audit of the written proof. We also revisited [Hollom](https://arxiv.org/abs/2308.03528), and searched the web, arXiv full text and GitHub repositories, recent commits and issues for the names Zhu and Davis, monotonicity, vertex colouring games, five and six colours, and orders 97, 99 and 103. English and Chinese web queries were used. The [two](https://github.com/lefttosolve2/open-math-agents/issues/335317) [reviews](https://github.com/lefttosolve2/open-math-agents/issues/334845) identified in the recent issue search concern earlier public solutions. OpenAlex rate-limited a supplemental lookup. No identical obstruction or new matching compression was located in the results reviewed. Coverage is incomplete. We make no priority or minimality claim.
