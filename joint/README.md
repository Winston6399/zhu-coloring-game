# A sharp bound for all first-step supports on ten units

[中文证明](proof.zh.md) · [Lean](Four.lean) · [Independent finite check](verify4.py) · [Construction](../ten/README.md) · [Sources](../SOURCES.md)

**Theorem.** Split ten units into two classes of five. Under tests A and B below, a list of first-step supports has at least 30 entries. Up to permutation the only list of length 30 consists of the twenty triples contained in one class and the ten complements of singletons.

In the [129-vertex graph](../ten/README.md), the second-step supports are exactly the twenty same-class pairs. A first-step support records the units served by one S satellite. We permit **any subset** of the ten units as a support, including repeated choices in the list. The theorem allows a support to serve both tests. Consequently this model requires at least $9+7\cdot10+20+30=129$ vertices. The tests impose uniform coverage even on patterns that may never arise in a play. The theorem leaves open the use of different controllers, different second-step supports or weaker coverage requirements. It gives no general lower bound for a reversal.

## Two tests

A test specifies intact units and forbidden units. A passing support avoids the forbidden units. Within its intact units it must still contain a same-class pair after the loss of any one unit. Thus it needs a triple in one class or at least two units in each. Each test must have a passing support, which can depend on the test.

* **A.** The intact set has class sizes 3 and 2 in either order. Four of the other five units are forbidden. The remaining unit is allowed but contributes nothing to the surviving pair.
* **B.** Two intact units lie in each class. One other unit is forbidden. In this case a passing support contains all four intact units.

[The earlier bound](../ten/Bound.lean) optimizes test B alone. One cannot simply add separate bounds, since a support having two elements of each class can pass instances of both A and B.

## Proof

There are $2\binom53\binom52\cdot5=1000$ tests A. Give each support 21 points for each such test passed.

For B, fix a forbidden unit $p$. There are $\binom42\binom52=60$ tests. Write $h$ for the number passed by a given support. If it contains $p$, then $h=0$. Otherwise $h=\binom i2\binom j2$ where $i,j$ are its two class sizes. Define a gain as follows.

* The complement of $\{p\}$ earns 105. A support with $h=0$ earns zero.
* For the remaining supports with $h>0$, call a support large if one class size is at least four. Its gain is $h+15$.
* A small support has both sizes in $\{2,3\}$. Its gain is $h$ plus a bonus of 12 if $h=9$ and 5 otherwise.

**For every $p$ the total gain is at least 105.** The singleton complement suffices by itself. In its absence, the sum of $h$ is at least 60. It suffices to show that bonuses sum to at least 45. Three large supports suffice. With at most one large support, use $h\le36$ on that support and a bonus of at least $4h/3$ on each small one. Three times the total bonus is at least $4\cdot60-(4\cdot36-3\cdot15)=141$.

Suppose there are exactly two large supports. Choose a unit $a$ missed by the first and a unit $b$ missed by the second, both different from $p$, possibly equal to one another. If there are at most two small supports, pad their list to two with empty sets. Choose $x$ missed by the first on the side opposite $a$, and $y$ missed by the second on the side opposite $b$, both different from $p$. Each small support has at most three units per side, so these choices exist. The set $\{a,b,x,y\}$ uses at most two units per side. Extend it to a test B avoiding $p$. No support passes, a contradiction. Hence at least three small supports contribute, giving at least $30+15=45$ in bonuses.

**Combine the scores.** Add ten times the gains over all $p$ to the points from A. The family scores at least $21000+10500=31500$. For a support $M$, each intact set $F$ of type A whose intersection with $M$ survives one loss contributes five passes if $M\subseteq F$, one if $|M\setminus F|=1$, and zero otherwise. This gives the following scores by class sizes, using symmetry to take $i\le j$.

| i / j | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
|0|0|0|0|1050|840|0|
|1||0|0|546|336|0|
|2|||990|946|924|750|
|3||||966|990|900|
|4|||||1020|1050|
|5||||||0|

The maximum 1050 proves the bound. Equality allows only class triples and singleton complements. In A only the triple of the three intact units in the larger intact class can pass among these supports. In B only the complement of the forbidden unit can pass. Every listed support is therefore forced, and together they pass all tests.

## Reproduction

Run in this directory with Lean 4.24.0 and Python 3.9 or later.

```sh
lean Four.lean
python verify4.py
```

In the namespace `FourBound`, `Robust` specifies both tests. A support is a ten-bit mask. In `five` each test A is represented by the intact set and its union with the one allowed extra unit. The theorems `minimum`, `classification`, `witness` and `order_bound` give the lower bound, the permutation statement, attainment and the conditional vertex count. Finite checks use `native_decide` and trust the Lean compiler. [Verification output](verification.txt) records the axiom lists. Python independently uses sets and single-unit deletions to check the finite data, including the equality cases. The argument for lists of arbitrary length is in the proof above and in Lean.
