"""Reconstruct the graph and check the geometry used by both players."""
from itertools import combinations
from functools import cache
from pathlib import Path
if not __debug__:raise SystemExit('Use assertions')
def read(n):
    edges=[tuple(map(int,s.split())) for s in Path(__file__).with_name(f'{n}.edges').read_text().splitlines()]
    assert sorted(set(edges))==edges and all(0<=x<y<n for x,y in edges)
    return edges
E=read(103)
assert len(E)==742
N=[set() for _ in range(103)]
for u,v in E:N[u].add(v);N[v].add(u)
assert {0}|N[0]|set.union(*(N[v] for v in N[0]))==set(range(103))
odd=lambda v:v>=36 and (v-36)%7 in (2,4,6)
def color(v):
    if v>=99:return [0,1,3,4][v-99]
    if v<=5:return 0
    if v<36 or (v-36)%7==0:return 2
    return int(odd(v))
assert all(color(u)!=color(v) for u,v in E)
J=set(range(99,103))
assert all(N[i]==(J-{i})|{8} for i in J)
assert all(0<=color(i)<5 for i in range(103))
U=set(range(4)); D={6,7,8}; V=set(range(9))
roots=[36+7*i for i in V]
rings=[set(range(r+1,r+7)) for r in roots]
allc=set.union(*rings)
for i in U: assert N[i]==D|set(range(9,36))|set(roots)
assert N[4]=={8,35}|set(range(9,18)) and N[5]=={8,35}|set(range(18,34+1))
for i in D:assert N[i]==U|allc|({4,5}|J if i==8 else set())
for i,r in enumerate(roots):
    assert N[r]==U|rings[i]
    for j in range(6):
        x=r+j+1
        assert N[x]&allc=={r+1+(j+1)%6,r+1+(j-1)%6}
        for u in (0,4,5):
            assert any(N[r+(j+d)%6+1]-rings[i]<=N[x]|N[u] for d in (2,4))
def same(q):return len({x<4 for x in q})==1
X=set(range(4));Y=V-X
for sat,k,ctrl,offs in [(range(9,18),3,4,(1,3,4,5)),(range(18,35),2,5,(1,2,3,5))]:
    wanted={frozenset(group-{u}) for group in (X,Y) for u in group} if k==3 else {frozenset(t) for t in combinations(V,2) if same(t)}|{frozenset()}
    for x in sat:
        q=frozenset(i for i in V if roots[i]+2 in N[x])
        assert N[x]==U|{ctrl}|{roots[i]+1+j for i in q for j in offs}
        wanted.remove(q)
    assert not wanted
assert N[34]==U|{5}
assert N[35]==U|{4,5}|{roots[i]+1+j for i in X for j in range(1,6)}
print("103 vertices, 742 edges. Neighbourhoods, clique, colouring and local geometry verified.")
n=103
classes=(U,{4},{5},{6,7},{8},{35},set(),allc,set(range(9,18)),set(range(18,35)),set(roots),J)
assert sorted(x for c in classes for x in c)==list(range(n))
# A type could be partially adjacent. Ignore such constraints on Bob.
neighbors=tuple(frozenset(j for j,B in enumerate(classes) if all(B<=N[v] for v in A)) for A in classes)
for i in [0,1,2,3,4,6]:
    for v in classes[i]:assert N[v]==set.union(*(classes[j] for j in neighbors[i]))
cap=tuple(len(c) for c in classes[:7])
def moves(z,idx,assign=False):
    caps,marks=z
    for i in idx:
        if i<7 and not caps[i]:continue
        c2=tuple(c-(j==i) for j,c in enumerate(caps))
        for a,x in enumerate(marks):
            if (a and x==marks[a-1]) or (assign and -1 in x) or not neighbors[i].isdisjoint(x):continue
            yield c2,tuple(sorted(marks[:a]+(tuple(sorted(set(x)|{i})),)+marks[a+1:]))
def view(z):
    caps,marks=z
    return caps,tuple(sorted((-1,) if x and x[0]<5 else x for x in marks))
@cache
def defend(z,depth):
    if all(-1 in x for x in z[1]):return True
    if depth==0 or any(7 in x for x in z[1]):return False
    for step in moves(z,range(len(classes))):
        q=view(step)
        if not all(-1 in x for x in q[1]) and not any(defend(view(t),depth-1) for t in moves(q,(3,1,2),True)):return False
    return True
@cache
def win(z,depth):
    caps,marks=z
    cnt=lambda i:sum(i in x for x in marks)
    if not caps[4]:
        if cnt(0)>=3:return True
        if cnt(0)==2 and not any(0 in x and 7 in x for x in marks) and defend(view(z),2):return True
    if not depth or next(moves(z,(0,4,3,1,2)),None) is None:return False
    for q in moves(z,(5,8,9,7,0,4,1,2,3,10,11)):
        c,m=q
        if not c[4] and sum(0 in x for x in m)>=3:continue
        if not any(win(r,depth-1) for r in moves(q,(0,4,3,1,2))):return False
    return True
first=next(moves((cap,((),)*5),(0,)))
assert win(first,3)
print('Five-colour opening verified from role neighbourhoods.',win.cache_info().currsize,'states.')

# Check the two support counts for all dirty sets and all subsets
# carrying the candidate colour. This includes the four-unit seed.
def subsets(A):
    for n in range(len(A)+1):
        for t in combinations(A,n):yield set(t)
sups=[{i for i in V if roots[i]+2 in N[u]} for u in range(9,18)]
cases=0
for dirty in subsets(V):
    x,y=len(X&dirty),len(Y&dirty)
    for bad in subsets(dirty):
        cases+=1
        q=len(Y&bad)
        eligible=[len(S-dirty) for S in sups if not S&bad]
        f=4 if not x else int(x==1)
        r=0 if y>=3 or q>=2 else 1 if q else 2 if y==2 else 5
        assert sum(z>=3 for z in eligible)>=f+r
        if len(dirty)<=1:assert 4 in eligible
assert cases==3**9
print(cases,'support configurations checked.')
