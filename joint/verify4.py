"""Independent check of the finite inequalities in Four.lean (Python >= 3.9)."""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

V = frozenset(range(10))
X = frozenset(range(5))
Y = V - X
def subs(s,k):
    return set(map(frozenset,combinations(sorted(s),k)))
def split(s):
    return len(s & X),len(s & Y)
def robust(s):
    # The surviving pair must be inside the same class after one arbitrary deletion.
    return all(max(split(s-{a})) >= 2 for a in V)
A = {s for s in subs(V,5) if sorted(split(s)) == [2,3]}
B = {p:{s for s in subs(V-{p},4) if split(s)==(2,2)} for p in V}
assert len(A)==200 and all(len(bs)==60 for bs in B.values())
assert all(sum({a,b}<=s for s in B[p])>=6 for p in V for a,b in product(V-{p},repeat=2))
for p in V:
    for a,b in product(V-{p},repeat=2):
        for x,y in product((Y if a in X else X)-{p},(Y if b in X else X)-{p}):
            assert any({a,b,x,y}<=s for s in B[p])
ideal = subs(X,3)|subs(Y,3)|subs(V,9)
values = Counter()
equality = set()
for k in range(11):
    for m in subs(V,k):
        assert robust(m)==(max(split(m))>=3 or min(split(m))>=2)
        c = sum(robust(m&s) * (5 if not m-s else 1 if len(m-s)==1 else 0) for s in A)
        g = 0
        for p in V-m:
            h = sum(s<=m for s in B[p])
            big=h>0 and max(split(m))>=4
            bonus=15 if big else 12 if h==9 else 5 if h else 0
            if len(m)<9:
                assert 4*h<=3*bonus+99*int(big)
                if not big and h:
                    assert X-m-{p} and Y-m-{p}
            g += 105 if len(m)==9 else h+bonus
        score = 21*c+10*g
        values[(tuple(sorted(split(m))),score)] += 1
        assert score<=1050
        if score==1050:
            equality.add(m)
assert ideal==equality
forced=set()
for s in A:
    for q in V-s:
        opts={m for m in equality if m<=s|{q} and robust(m&s)}
        assert len(opts)==1
        forced.update(opts)
for p in V:
    for s in B[p]:
        opts={m for m in equality if s<=m and p not in m}
        assert len(opts)==1
        forced.update(opts)
assert forced==ideal
assert sum(values.values())==1024
print("1024 supports checked. Equality forces the 30 specified supports.")
for (pair,score),count in sorted(values.items()):
    print(pair,score,count)
