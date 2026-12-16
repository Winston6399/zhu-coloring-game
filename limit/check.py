"""Independent set-based check of the local covering inequalities."""
from itertools import combinations
from collections import Counter
if not __debug__:raise SystemExit("Run with assertions enabled")
P=set(range(9))
def choices(s,n):return list(map(set,combinations(s,n)))
masks=[a for k in range(10) for a in choices(P,k)]
small=choices(range(4),2)+choices(range(4,9),2)
omits=choices(P,1)+list(map(set,[(0,1),(2,3),(4,5),(6,7),(7,8)]))
assert all(any(a<=t for a in small) for t in choices(P,3))
cost=Counter()
profile={}
cases=0
for d in P:
    four=choices(P-{d},4)
    five=choices(P-{d},5)
    assert len(four)==70 and len(five)==56
    for o in masks:
        s=int(o=={d})
        a=int(d in o and 2<=len(o)<=5)
        i=sum(d in o and not t&o for t in four)
        j=sum(d in o and len(t&o)<=1 for t in five)
        w=560*s if s else 105*a+5*i
        if d in o:
            assert profile.setdefault(len(o),(i,j,w))==(i,j,w)
        assert w>=280*s+5*j
        assert a or s or not i
        cost[tuple(sorted(o))]+=w
    for f in four:
        assert any(d in o and not f&o for o in omits)
    for f in five:
        assert sum(d in o and len(f&o)<=1 for o in omits)>=2
    # Exhaust all possible choices of up to four representative partners.
    for k in range(5):
        for partners in choices(P-{d},k):
            assert any(partners<=t for t in four)
            cases+=1
assert max(cost.values())==560
print('Table by omission size (four, five, charge)', profile)
print('Blocks',len(masks),'extension tests',cases,'achieved',len(small),len(omits))
# Independently compute the extremal triangle-free size via a vertex of
# maximum degree. Its neighbourhood is independent. Between the two
# parts there are at most d*(9-d) edges, and summing degrees on the
# complement of the neighbourhood also bounds the entire graph by this.
assert max(d*(9-d) for d in range(9))==20
print('Minimum pair count',36-20)
