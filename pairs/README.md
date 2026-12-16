# A five-colour obstruction for paired regions

**Theorem.** For every finite graph satisfying [Layout and Forest](Pair/Base.lean), Bob wins the five-colour game with Alice starting. [Pair.obstruction](Pair/Main.lean) proves this uniformly. [Pair.tested](Pair/Instance.lean) instantiates it on the [107-vertex graph](../107/README.md). The theorem imposes no size or edge restrictions within the union of the three control sets. It also works with just two reserve satellites and no broad satellites.

[中文说明](REPORT.zh-CN.md) · [Verification](verification.txt) · [Policy](pair.txt)

## A sufficient family

Use nine disjoint units consisting of a six-cycle and a root joined to that cycle. Pick any graph on the nine indices with independence number at most two. For each edge, add a satellite adjacent to positions 1 to 5 on both cycles. Include two reserves serving no cycles. Optional additional satellites can serve any collection of cycles in the same way, with arbitrary edges among these additional satellites. Use sets U, A and B of arbitrary finite sizes, possibly zero. Join all of U and A to every satellite, all of B to all cycle vertices, and a single b to every vertex of U, A and the cycles. Each root can see any subset of U. Allow any edges in the union of U, A and B. All other pairs are nonedges.

Orient the index edges and charge each edge satellite to its tail. A region consists of a unit and its charged satellites. Any three untouched regions contain the endpoints of a directed edge. The [formal interface](Pair/Base.lean) states this condition directly. It also specifies the required incidences and allows further layouts.

## Accounting and strategy

The [abstract game](Pair/Control.lean) gives Alice unlimited control moves subject to the required incidences. Bob plays only b, position 0 of a fresh cycle or a satellite. Write r for the number of regions occupied and d for the number of occupied designated reserves. Maintain

    r ≤ t,   r + d ≤ t + g.

Each noncontrol move by Alice increases t, including the use of a reserve. The first two satellite moves by Bob increase g. For such a move take an available reserve. If both are occupied, d = 2 > g, so r < t. Then Bob can afford to touch a region by playing an edge satellite between fresh units. Later satellite moves charge t directly. This accounts even for early reserve occupations by Alice. See [Space](Pair/Space.lean) and [Sim](Pair/Sim.lean).

In addition to direct blocks and leaving fewer than two colours outside the colours D of B and b, the policy forces a position with t at most six. A colour v occurs on a cycle and a satellite, while a different colour p occurs on b or a satellite. At most two colours remain outside D and the two chosen colours. Bob uses v on the satellite for a fresh edge. Alice can occupy at most one of the two units. Bob plays p on the other root. Legal moves and interference in future extensions are treated in [End](Pair/End.lean) and [Trap](Pair/Trap.lean). The [earlier obstruction](../wide/README.md) used a different order of moves and two private satellites under one root.

## Verification

Run `python pairs/verify.py` from the repository root with Python 3.10+ and Lean 4.24.0. Set LEAN to the executable path if necessary. The [independent checker](check.py) uses sets of named colours. The Lean run builds the nine general modules and the concrete instance in a fresh directory. Finite decisions use `native_decide` and rely on the compiler and native execution.

Compile [discover.cpp](discover.cpp) with a C++17 compiler and compare stdout line by line with pair.txt to rediscover the strategy. The fixed first fields are 1 0 0 for compatibility. The next three fields are the vacancy count for b, t and g. Five sorted masks follow with bits 1, 2, 4, 8, 16 and 64 for U, A, B, b, cycle and satellite. The final fields are the move role and zero-based colour index. Role 32 plays on a satellite. The search program is unnecessary for verification.

This builds on the [source project and related work](../SOURCES.md). The theorem gives no conclusion at six colours. The general five-versus-six question remains unresolved here.
