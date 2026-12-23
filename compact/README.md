# Five versus six below 100 vertices

Both connected graphs have game chromatic number five. Bob wins with six colours. The smaller graph is 3-colourable. The other attains the same game reversal with ordinary chromatic number five.

| Graph | Vertices | Edges | χ | χg | Evidence |
|---|---:|---:|---:|---:|---|
| [H](H99/99.edges) | 99 | 732 | 3 | 5 | [Graph theorem](H99/Five/Main.lean) · [Game theorem](H99/Five/Audit.lean) · [Log](H99/verification.txt) |
| [G](G105/105.edges) | 105 | 746 | 5 | 5 | [Graph theorem](G105/Five/Main.lean) · [Game theorem](G105/Five/Audit.lean) · [Log](G105/verification.txt) |

[Paper](palette.pdf) · [LaTeX](palette.tex) · [中文研究报告](REPORT.zh-CN.md) · [Sources](../SOURCES.md)

The older [99-vertex example](../99/README.md) concerns six versus seven. The older [105-vertex graph](../105/README.md) has chromatic number three. These are distinct examples.

## Main change

On five units the ten possible triple supports are replaced by five four-element supports. A four-element support tolerates one damaged unit if the desired colour does not occur there. The proof counts obstructions for several possible colours at once. It also tracks the life of a previously occupied satellite, and uses one exceptional root move that need not consume another intact region. The paper proves the counting tests and explains the exits.

G adds a five-clique and one connecting vertex to H. The control policies are byte-for-byte identical on the two graphs. Each graph has a separate proof of the lifting to real moves, including the handling of the connecting vertex.

## Reproduction

Use Python 3.10 or newer and Lean 4.24.0. Run the commands from either H99 or G105, then repeat in the other directory. The proofs use the same module names and are compiled in separate temporary directories.

```sh
python verify.py
python regenerate.py
```

The first command checks the graph and certificates in Python and builds the entire Lean proof. Use `--only python` or `--only lean` for one part. Set `LEAN` to the absolute path of the Lean executable if necessary. The second command is optional. It uses a GCC-compatible C++17 compiler to reproduce all three policy files. Set `CXX` to the compiler path if needed. Graph labels start at zero. The edge files have one ordered pair per line with the lower label first.

## Reading the proof

- [Graph](H99/Five/Graph.lean) defines adjacency. [Basic](H99/Five/Basic.lean) checks the edge file, connectivity and ordinary colouring.
- [Opening](G105/Five/Opening.lean), [Play](G105/Five/Play.lean) and [Alice](G105/Five/Alice.lean) include the clique defence for G.
- [Stock](H99/Five/Stock.lean), [Locate](H99/Five/Locate.lean), [Economy](H99/Five/Economy.lean) and [Corner](H99/Five/Corner.lean) give the counting and exceptional move arguments.
- [Control](H99/Five/Control.lean) checks the policy format and induction. [Sim](G105/Five/Sim.lean) relates abstract moves to the graph. [Exit](H99/Five/Exit.lean) verifies the winning continuations.
- [Audit](G105/Five/Audit.lean) checks immediate stopping, determinacy and the minimum winning palette.

The Python replay checks the finite abstraction separately. Lean checks both the abstraction and the global strategy. The proof uses `native_decide` and trusts the Lean compiler and runtime. This is a computer-assisted research draft prepared with OpenAI Codex. No claim of minimality, priority or independent peer review is made.
