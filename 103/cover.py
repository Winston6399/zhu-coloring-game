"""Independent set-based check of the local two-class covering lemma."""
from itertools import combinations,product
from collections import Counter
if not __debug__:raise SystemExit('Enable assertions')
X=set(range(4))
Y=set(range(4,8))
universe=X|Y
def cases(g):
    for xy in combinations(g,2):
        for v in g-set(xy):yield set(xy),{v}
P=[(i|j,x|y) for (i,x),(j,y) in product(cases(X),cases(Y))]
assert len(P)==144
def works(B,I,V):
    if B&V:return False
    return all(any(len((I&B&g)-{r})>=2 for g in (X,Y)) for r in universe)
counts=Counter()
tight=[]
for k in range(9):
    for A in combinations(universe,k):
        B=set(A)
        f=lambda n:n*(n-1)*(4-n)//2
        n=sum(works(B,I,V) for I,V in P)
        assert n==f(len(X&B))*f(len(Y&B))
        counts[n]+=1
        if n==9:tight.append(B)
assert max(counts)==9 and len(tight)==16
for I,V in P:
    assert [B for B in tight if works(B,I,V)]==[universe-V]
print(len(P),dict(counts),len(tight),'unique optimal blocks')
def subsets(A):
    return [set(t) for k in range(len(A)+1) for t in combinations(A,k)]
def pairs(A):
    return [set(t) for t in combinations(A,2)]
Q=[(x|y,X-x) for x,y in product(pairs(X),pairs(Y))]
assert len(Q)==36
candidate=tight+[x|Y for x in pairs(X)]
assert len(candidate)==22 and all(any(works(B,I,V) for B in candidate) for I,V in P+Q)
for B in subsets(universe):
    mixed=sum(works(B,I,V) for I,V in P)
    charge=(3 if Y<=B else 1) if len(B&X)==2 else 0
    assert mixed+3*charge<=9
for x in pairs(X):
    for I,V in Q:
        if I&X==x:
            for B in subsets(universe):
                if works(B,I,V):assert B&X==x
# Any two proper Y subsets miss a common demand.
for a,b in product(subsets(Y)[:-1],repeat=2):
    assert any(not y<=a and not y<=b for y in pairs(Y))
assert (len(P)+3*3*len(pairs(X)))//9==22
print(len(P)+len(Q),'configurations, 256 capacity tests, all proper Y pairs and 22-block construction verified.')
