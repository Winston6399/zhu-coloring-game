# A five-colour obstruction with arbitrary control sizes

**Theorem.** Let a finite graph admit a [Layout and Forest](Wide/Base.lean). With five colours and Alice moving first, Bob can force a blocked vertex. In particular, changing only the sizes of U, A and B, or changing any edges within or between those three sets, cannot turn the [137-vertex construction](../137/README.md) into a five-versus-six reversal. The control sets may be empty. This theorem makes no assertion at six colours.

[Lean theorem](Wide/Main.lean) · [137-vertex instance](Wide/Instance.lean) · [中文说明](REPORT.zh-CN.md) · [Verification](verification.txt)

## A concrete family

Start with the seven rooted groups of the 137-vertex graph. Each root sees both of its six-cycles. Each cycle has a private satellite seeing positions 1 through 5. Keep the distinguished vertex b adjacent to every cycle vertex and to U and A, with no other neighbours. Require all U and A vertices to see all satellites, and all B vertices to see every cycle vertex. Each root may see any subset of U. Edges of the induced graph on U, A and B may be chosen arbitrarily. Additional satellites may see positions 1 through 5 of any collection of cycles, with arbitrary edges among the additional satellites. All remaining pairs are nonedges. This description gives a sufficient family. The formal hypotheses also admit deeper branching.

To see the hypotheses here, take each root, its rings and their private satellites as a region, leaving additional satellites uncounted. For the fork, use the root and one private satellite as the two distinct vertices. After a reply, select a leaf not containing the reply. Its ancestor is the root. Every satellite touching the ring misses position 0 and sees both 1 and 2. The Lean instance instead charges each additional satellite to its owner, in accordance with the original numbering.

## Proof outline

The [abstract game](Wide/Control.lean) allows Alice unlimited plays on U, A and B subject only to the required incidences. It forgets untracked moves but charges them to the region budget. Bob uses only b, the zero position of a fresh ring, and private satellites during this phase. With t an upper bound on touched regions and t+g an upper bound on touched sampled leaves, he can take a private satellite without increasing a positive t if t+g is less than 2t. [Space](Wide/Space.lean) proves the accounting even if the actual number of touched regions is smaller than the bound. [Model](Wide/Model.lean) and [Sim](Wide/Sim.lean) prove that all legal Alice moves are covered and every prescribed Bob move lifts.

Write D for colours on B or b, C for ring colours and S for satellite colours. In addition to blocking b or leaving fewer than two colours outside D, the policy reaches a fresh region with colours v in C and S and p different from v on a satellite or b. Outside D, v and p, there are at most two colours x and y. The colour p is unavailable on U. The colour v is unavailable on U, A, B and b. These facts persist under proper extensions. The last step uses no assumption that x and y remain absent from B.

Bob uses p on successive fork vertices. He always chooses an untouched descendant after Alice replies. At a tip he uses v on the private satellite. Now slots 1 through 5 admit at most x and y. Any complete proper extension must use both colours on slots 1 and 2. Hence an exterior neighbour seeing these two slots cannot take either colour in such an extension. Slot 0 also retains v, as no satellite sees it. The [ring argument](Wide/Trap.lean) allows Alice to move outside the ring, and [the lifting proof](Wide/End.lean) handles exterior interference. [Main](Wide/Main.lean) derives Bob's win from the blank board with the usual immediate blocking rule.

## Reproduction

Run `python wide/verify.py` from the repository root with Python 3.10+ and Lean 4.24.0. The script runs [independent set-based replay](check.py) and compiles the proof in an empty directory. The general result needs only the nine local modules and [the policy](wide.txt). The concrete instance imports the geometry from the 137-vertex proof. Finite computations use `native_decide`, including trust in Lean's compiler and native evaluation.

To regenerate the policy optionally compile [discover.cpp](discover.cpp) with a C++17 compiler and run the executable with no arguments. Compare stdout line by line with wide.txt. The first three fields are fixed compatibility fields 1 0 0. Then come the number of vacant b vertices, t, g, five sorted colour masks and the action role and zero-based colour index. Bits 1, 2, 4, 8, 16 and 64 denote U, A, B, b, cycle and satellite. Action 32 plays on a private satellite. The search includes the turn in its memoization key. The proof uses a decreasing rank between Bob turns, independently of the search.

The construction develops the [Davis project](https://itsdavis.com/solved-conjectures/results/zhu-coloring-game/reversal/) framework. See the [source notes](../SOURCES.md) and the [earlier obstruction](../obstructions/README.md). This is a structural exclusion for a particular family. It does not settle the general five-versus-six problem. No claim of priority or peer review is made.
