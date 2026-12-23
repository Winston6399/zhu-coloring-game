"""A second, set-based check of the finite inequalities in Bound.lean."""
from itertools import combinations, product
if not __debug__:
    raise SystemExit("Enable assertions")

points = set(range(10))
tests = [set(a+b) for a,b in product(combinations(range(5),2),combinations(range(5,10),2))]
cases = {i:[f for f in tests if i not in f] for i in points}
for i,D in cases.items():
    assert len(D)==60
    assert all(any({a,b}<=f for f in D) for a,b in product(points-{i},repeat=2))

maxima = []
for k in range(11):
    scores = []
    for omit in combinations(points,k):
        O = set(omit)
        score = 0
        for i in O:
            c = sum(f.isdisjoint(O) for f in cases[i])
            score += 105 if k==1 else c + 15*(c>0)
        scores.append(score)
    maxima.append(max(scores))
assert maxima[1]==105 and max(maxima[2:])<105
print("Maximum score by cardinality of omitted set",maxima)
