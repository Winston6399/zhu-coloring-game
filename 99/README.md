# A connected 99-vertex reversal

On this graph of 984 edges, Alice wins with six colours and Bob wins with seven. Its chromatic number is three and its game chromatic number is six. The graph in the [separate obstruction example](../obstructions/README.md) happens to have the same order.

[Paper](witness.pdf) · [LaTeX](witness.tex) · [中文报告](REPORT.zh-CN.md) · [Edge list](99.edges) · [Verification](verification.txt)

## What changed

Starting from the [107-vertex construction](../107/README.md), we keep all nine cycles, sixteen pair satellites and the same Alice defence. We reduce the broad satellites from fourteen to eight and the reserves from three to one.

* Whenever the first of two distinct satellite colours has already appeared on a cycle, Bob enters that endgame a turn earlier in the count of regional and broad moves. A new policy makes the stronger timing condition possible. [Control game](Lean/Control.lean) · [Simulation](Lean/Sim.lean) · [Incidence proof](Lean/Reserve.lean)
* In a full proper completion, two adjacent cycle positions must display both path colours. This protects those colours against outside moves. Bob needs just one reliable extra colour at position zero. The other may be lost, and Alice may use it if available. [Local game](Lean/Cycle.lean) · [Lifting](Lean/Trap.lean) · [Final cycle](Lean/End.lean)
* Eight is sharp for two conditional covering tests. The [proof](Lean/Cover.lean) permits arbitrary repeated omission sets. The earlier [fourteen bound](../limit/README.md) uses stronger tests. Neither gives a lower bound for the order of a reversal.

## Reproduction

Run these commands here with Python 3.10+ and Lean 4.24.0. Set LEAN to an absolute executable path if necessary.

```sh
python verify.py --only python
python verify.py
```

The Python checks regenerate the edges, solve both ring endings, examine 1,219 incidence cases and 291,630 projected replies, check the covering arithmetic and replay all four policies using sets of named colours. The global arguments are in Lean. [Zhu.witness](Lean/Main.lean) includes the graph, both chromatic parameters and all outcomes through seven. [Zhu.Audit.checked](Lean/Audit.lean) checks the immediate-stop rule and the two monotonicity formulations. The full command compiles in a fresh directory. Finite decisions use `native_decide`, trusting Lean's compiler and native evaluator.

The optional [discovery program](discover.cpp) takes one argument, 3, 4, 5 or 7. Compile as C++17 and compare standard output line by line with the corresponding exactK.txt. Columns give vacancies in U, A, B and b, counters t, g, w, the sorted colour masks, a role and a zero-based colour index. The paper describes the masks and transitions. Search failure gives no conclusion.

See [sources and scope](../SOURCES.md) for earlier work. This research draft makes no claim of minimality, worldwide priority or external review. For equal chromatic and game chromatic numbers at five see the separate [161-vertex graph](../exact/README.md).
