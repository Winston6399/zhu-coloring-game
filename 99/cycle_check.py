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
adj=[set() for _ in range(99)]
for row in Path("99.edges").read_text().splitlines():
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
for z in range(74,99):
    targets={a for a in N if adj[z]&pack(a)}
    assert adj[z]==set(range(7)).union(*(path(a) for a in targets))
    if z<90:
        assert len(targets)==2
        pairs[z]=targets
        charge[min(targets)].add(z)
    elif z<98:
        assert len(targets) in (6,7,8)
        wide[z]=targets
    else:
        assert not targets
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
    if len(left)<4:continue
    for d in dirty|{-1}:
        options=[z for z,T in wide.items() if d not in T and len(T&left)>=4]
        if d!=-1 and len(dirty)>4:continue
        cap=5-len(dirty) if d==-1 else min(4-len(dirty),1)
        assert len(options)>cap
        paths+=1
        for z in options:
            for a in (left&wide[z])|{-1}:
                projections+=route((left&wide[z])-{a})
print('Local cases, broad choices and projected replies',paths,projections)
