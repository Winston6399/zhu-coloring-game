"""Local cross-check with explicit lists. Alice may pass on any turn."""
from functools import cache
if not __debug__:
    raise SystemExit("Enable Python assertions")
@cache
def force(L,bob):
    if -1 in L: return True
    if not any(L): return False
    if not bob and not force(L,True):return False
    for i,a in enumerate(L):
        for c in range(3 if bob else 4):
            if a & (1<<c):
                M=list(L)
                M[i]=0
                for j in ((i-1)%6,(i+1)%6):
                    if M[j]: M[j]=M[j]&~(1<<c) or -1
                if force(tuple(M),not bob)==bob:return bob
    return not bob

for m in [3,4]:
    assert force(((1<<m)-1,3,3,3,3,3),False)
print("Both ring endings confirmed",force.cache_info())
for i in range(6):
    j=(i+3)%6
    for k in set(range(6))-{i,j}:
        nbrs={(k+1)%6,(k-1)%6}
        assert any(nbrs <= {x,(x+2)%6,(x+4)%6} and
                   all(u==x or (u-y)%6 in (1,5) for u in nbrs)
                   for x,y in [(i,j),(j,i)])
print("Opposite-pair geometry confirmed")

# Reconstruct the incidence system from the edge list alone.
from pathlib import Path
from itertools import combinations
adj=[set() for _ in range(93)]
for row in Path("93.edges").read_text().splitlines():
    i,j=map(int,row.split())
    adj[i].add(j)
    adj[j].add(i)
N=set(range(9))
def root(a):return 11+7*a
def core(a):return set(range(root(a)+1,root(a)+7))
def path(a):return core(a)-{root(a)+1}
def pack(a):return core(a)|{root(a)}
def subsets(S):
    for n in range(len(S)+1):
        for c in combinations(S,n):yield set(c)
pairs={}
wide={}
charge={a:pack(a) for a in N}
for a in N:
    assert adj[root(a)]==set(range(4))|core(a)
for z in range(74,93):
    targets={a for a in N if adj[z]&pack(a)}
    assert adj[z]==set(range(7)).union(*(path(a) for a in targets))
    if z<90:
        assert len(targets)==2
        pairs[z]=targets
        charge[min(targets)].add(z)
    else:
        assert len(targets)==6
        wide[z]=targets
assert len(wide)==3 and all(sum(a not in T for T in wide.values())==1 for a in N)
assert set.union(*charge.values())==set(range(11,90))
assert sum(map(len,charge.values()))==79
def route(free):
    P=[z for z,T in pairs.items() if T<=free]
    assert P
    z=P[0]
    for y in (set.union(*(pack(a) for a in pairs[z]))|{-1}):
        leaf=next(a for a in pairs[z] if y not in pack(a))
        assert not {z,y}&pack(leaf)
    return 15
paths=projections=0
for dirty in subsets(N):
    left=N-dirty
    if len(left)<3:continue
    projections+=route(left)
    for z,T in wide.items():
        loss=len(left-T)
        assert loss<=3
        if dirty-T:assert loss<=2
        # No initial damaged unit but t>=1 also permits the saving.
        if len(T&left)>=3:
            projections+=route(T&left)
    for d in dirty|{-1}:
        if d<0 and dirty:d=min(dirty)
        options=[z for z,T in wide.items() if d not in T and len(left-T)<=(2 if dirty else 3)]
        assert options
        for z in options:
            paths+=1
            for a in left:
                assert len((left&wide[z])-{a})>=len(left&wide[z])-1
print('Local cases, aligned choices and projected replies',paths,projections)
