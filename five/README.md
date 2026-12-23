# Five colours versus six

[English paper](reversal.pdf) · [LaTeX](reversal.tex) · [中文报告](REPORT.zh-CN.md) · [Sources](../SOURCES.md)

Alice moves first in the ordinary vertex colouring game. For both connected simple graphs below she has a winning strategy with five colours. Bob wins with six. Both have chromatic number three, and Bob wins for all palettes of size at most four. Their game chromatic number is five. The new [four-colour supplement](../four/README.md) and its [Lean theorem](../four/Four.lean) complete the original builds below.

| Order | Edges | Six-colour policy rows | Formal statement | Clean build |
|---:|---:|---:|---|---|
| [157](157/157.edges) | 1,250 | 52,159 | [Main](157/Five/Main.lean) | [Log](157/verification.txt) |
| [1,025](1025/1025.edges) | 7,014 | 67,786 | [Main](1025/Five/Main.lean) | [Log](1025/verification.txt) |

The smaller graph uses sixteen six-cycles in eight pairs. A satellite of type S acts on the four cycles in a chosen pair of groups. A satellite of type T acts on a single group. Separately the types omit positions {0,2} and {0,4}. The intersection leaves exactly one position. The larger version uses four levels and can play two different satellite colours. The change in the number of groups required for a move is justified separately for each graph.

## Reproduce

With Python 3.10 or newer and Lean 4.24.0, change into **one** of the two numbered directories and run

```console
python verify.py
```

The two builds use the same module names for different graphs. Keep them separate. Set the environment variable `LEAN` to the executable if needed. The script uses a fresh temporary directory, checks the toolchain, rejects declaration shortcuts, builds dependencies with warnings as errors and runs the Python checks. There is no Mathlib dependency. Use `--only python` for the independent checks or `--only lean` for the formal proof. Native checks on the larger graph can take many minutes. Python assertions must remain enabled.

* `graph.py` defines `generate()` returning the full edge list as text. Running it compares the list with the distributed file. Numbering is zero based. Each line contains a smaller and larger endpoint, separated by one space.
* `independent.py` reads the graph, reconstructs the incidences and distance-two alternatives, counts the quiet-ring cases, solves the end trap allowing Alice passes, and checks a separate opening and assignment search using named roles. In its local notation D denotes the special control b, X denotes a cycle vertex and Y,Z denote the two satellite types.
* `replay.py 6` and `replay.py 3` traverse the two control policies using sets of colour names. They check move availability and the exit predicates. There are no graph-wide minimax claims based on those replays alone.
* The complete graph-level lifting, including all opponent moves, the parity schedule, legal realisation and determinacy, is in `Five/`. The theorem is `Zhu.witness`. Inspect `Graph`, `Game` and `Main` for the precise statement. Native evaluation uses the Lean compiler. The logs show `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` and `Quot.sound`. No independent peer review, global priority or minimum order is asserted.

## Certificate format and regeneration

A row contains the five remaining capacities in order U,A,E,B,b, followed by the count of noncontrol moves, then the sorted list of k colour masks, and finally a role and a zero-based index into that sorted list. The role bits U,A,E,B,b,C,S,T have values 1,2,4,8,16,32,64,128. Alice's root moves consume one noncontrol move and never change a mask. Missing policy entries must satisfy a proved exit test. The finite five-colour opening is evaluated directly.

For the 157-vertex graph use these commands in its directory with a 64-bit C++ compiler, for example Lean's `leanc`. For the 1025-vertex graph replace `7 9` with `8 1` in both invocations of the search. Output may use platform-specific line endings.

```console
leanc -O3 -DPALETTE=6 search.cpp -o find6
./find6 7 9 1 1 2 0 > regenerated6.txt
leanc -O3 -DPALETTE=3 search.cpp -o find3
./find3 7 9 1 1 2 0 > regenerated3.txt
```

Compare the outputs with `pol.txt` and `search3.txt`. Local regeneration matched all four files byte for byte before source-control line-ending normalisation. The search uses pruning and a bounded hash table. A miss gives no lower bound. The verifier does not trust the search program.

## Guide to the proof

| Task | Source modules |
|---|---|
| Graph and rules | Graph, Game, Basic, Main |
| Five-colour opening and projected control replies | Opening, Entry, OpenModel, View, Guard, Arrival |
| Permanent colours, exceptional cycle replies and parity | Playable, Table, Row, Partner, Healthy, Special, Play, Alice |
| Bob's strategy and faithful move simulation | Control, Cert, Masks, Model, Sim, Space, Dead, Exit, Bob, Short |
| Choice of leaf and lifting the local trap | Tree, End, Trap, Cycle, also Zone in the larger graph |

This is a computer-assisted proof and research draft. See the [project history](../README.md) for the separate 107-vertex six-versus-seven result.
