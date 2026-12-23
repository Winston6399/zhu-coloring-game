"""Independent checks of the local lower bound using ordinary sets."""
from itertools import combinations, product
if not __debug__:
    raise SystemExit('Enable assertions')
V = set(range(9))
def subsets(V, k):
    return [set(c) for c in combinations(V, k)]
for d in V:
    six = subsets(V - {d}, 6)
    five = subsets(V - {d}, 5)
    assert len(six)==28 and len(five)==56
    for s in range(1,10):
        for x in subsets(V - {d}, s-1):
            assert sum(len(x & m)<=2 for m in six) == [28,28,28,18,6,0,0,0,0][s-1]
            if s>5:assert all(len(x & m)>1 for m in five)
    for x,y in product(subsets(V - {d},2), repeat=2):
        assert any(x|y <= m for m in five)
# An assignment with charge <48 uses at most three positive items.
for a,b,c,e in product(range(4), repeat=4):
    if 28*(a+b)+18*c+6*e>=56 and 30*a+20*b+15*c+12*e<48:
        assert (a,b,c,e)==(0,2,0,0)
assert 7*60 < 9*48
print("Eight broad satellites required under the conditional tests")
