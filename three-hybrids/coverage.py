"""Independent finite check using sets, deletion tests, cheapest covers and sorting."""
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache

U=frozenset(range(8))
X=frozenset(range(4))
Y=U-X
def subsets(S,k):
    return tuple(map(frozenset,combinations(sorted(S),k)))
P=subsets(U,2)
F=subsets(U,4)
def works(A):
    # Every deletion leaves a pair in one of the two classes.
    return bool(A) and all(max(len((A-{i})&g) for g in [X,Y])>=2 for i in A)
short=[s for k in range(3,6) for s in subsets(U,k) if works(s)]
def weight(p,s):
    if p&s:return 0
    a,b=sorted([len(X-s),len(Y-s)],reverse=True)
    same=p<=X or p<=Y
    return {(3,0):(52,0),(2,1):(54,51),(4,0):(26,0),
            (3,1):(12,21),(2,2):(42,18),(4,1):(12,21)}[a,b][int(not same)]
def cheapest(p):
    I=subsets(U-p,4)
    assert len(I)==15 and all(works(i) for i in I)
    for h in F:
        if not h&p:assert all(len(h&i)>=2 for i in I)
    # Dynamic programming on the set of tests served, 0/1 per support.
    best={0:0}
    for s in short:
        if s&p:continue
        t=sum(1<<j for j,i in enumerate(I) if works(i&s))
        v=weight(p,s)
        for old,c in tuple(best.items()):
            if c+v < best.get(t|old,10**6):best[t|old]=c+v
    return best[(1<<len(I))-1]
def signature(H):
    # The unordered pair of multisets of unit incidence words.
    return min(tuple(sorted(tuple(sorted(tuple(i in h for h in hs) for i in g))
               for g in [X,Y])) for hs in permutations(H))
def check(R):
    # Try all nonempty sets of missing complements. In each case
    # overestimate the possible income by taking the largest columns.
    w=[[(j,v) for j,s in enumerate(short) if (v:=weight(p,s))] for p in R]
    total=[0]*len(short)
    n=len(R)
    worst=-10**6
    for z in range(1,1<<n):
        i=(z&-z).bit_length()-1
        m=z^(z>>1)
        sign=1 if m&(1<<i) else -1
        for j,k in w[i]:total[j]+=sign*k
        r=m.bit_count()
        have=sum(sorted(total,reverse=True)[:14+r-n])
        worst=max(worst,have-174*r)
    assert worst<0
    return worst
def main():
    assert __debug__ and len(short)==134
    assert all(works(s) == (s in short) for k in range(6) for s in subsets(U,k))
    cost=Counter(cheapest(p) for p in P)
    bound=max(sum(weight(p,s) for p in P) for s in short)
    assert min(cost)==174 and bound==156
    print('28 row prices',dict(cost),'column maximum',bound)
    reps={}
    stats=Counter()
    for H in combinations_with_replacement(F,3):
        R=[p for p in P if all(p&h for h in H)]
        n=len(R)
        C=frozenset.intersection(*H)
        assert n>=11
        stats[n]+=1
        if n>14:continue
        assert len(C)<=2 and sum(len(a|b)>=6 for a,b in combinations(H,2))>=2
        if C:
            assert n>=12
            for a in C:
                assert all(frozenset([a,b]) in R for b in U-C)
            if n<14:reps.setdefault(signature(H),R)
    assert sum(stats.values())==59640 and min(stats)==11
    print('unordered triples by residual size',dict(sorted(stats.items())))
    total=0
    by_size=Counter()
    for R in reps.values():
        by_size[len(R),check(R)]+=1
        total+=(1<<len(R))-1
    assert len(reps)==32
    print('types by (residual size, largest excess)',dict(by_size),'nonempty subsets',total)
if __name__=='__main__':main()
