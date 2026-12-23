"""Reconstruct the graph and check the geometry used by both players."""
from itertools import combinations
from pathlib import Path
if not __debug__:raise SystemExit('Use assertions')
def read(n):
    edges=[tuple(map(int,s.split())) for s in Path(__file__).with_name(f'{n}.edges').read_text().splitlines()]
    assert sorted(set(edges))==edges and all(0<=x<y<n for x,y in edges)
    return edges
E=read(105)
assert len(E)==802
N=[set() for _ in range(105)]
for u,v in E:N[u].add(v);N[v].add(u)
assert {0}|N[0]|set.union(*(N[v] for v in N[0]))==set(range(105))
odd=lambda v:v>=42 and (v-42)%7 in (2,4,6)
def color(v):
    if v<=5:return 0
    if v<42 or (v-42)%7==0:return 2
    return int(odd(v))
assert all(color(u)!=color(v) for u,v in E)
assert {43,44}<=N[42] and 43 in N[44]
U=set(range(4)); D={6,7,8}; V=set(range(9))
roots=[42+7*i for i in V]
rings=[set(range(r+1,r+7)) for r in roots]
allc=set.union(*rings)
for i in U: assert N[i]==D|set(range(9,42))|set(roots)
assert N[4]=={8,41}|set(range(9,24)) and N[5]=={8,41}|set(range(24,40+1))
for i in D:assert N[i]==U|allc|({4,5} if i==8 else set())
for i,r in enumerate(roots):
    assert N[r]==U|rings[i]
    for j in range(6):
        x=r+j+1
        assert N[x]&allc=={r+1+(j+1)%6,r+1+(j-1)%6}
        for u in (0,4,5):
            assert any(N[r+(j+d)%6+1]-rings[i]<=N[x]|N[u] for d in (2,4))
def same(q):return len({x<4 for x in q})==1
def family(verts,n,base,offsets):
    lib={}
    for v in verts:
        q=frozenset(i for i,r in enumerate(roots) if r+2 in N[v])
        assert N[v]==U|base|{roots[i]+1+j for i in q for j in offsets}
        assert q not in lib
        lib[q]=v
    assert set(lib)=={frozenset(q) for q in combinations(V,n) if same(q)}|{frozenset()}
    return lib
S=family(range(9,24),3,{4},{1,3,4,5})
T=family(range(24,41),2,{5},{1,2,3,5})
assert T[frozenset()]==40
X={0,1,2,3}
assert N[41]==U|{4,5}|{roots[i]+1+j for i in X for j in range(1,6)}
for mask in range(512):
    F={i for i in V if mask>>i&1}
    tri=any(q and q<=F for q in S)
    pair=any(q and q<=F for q in T)
    if len(F)>=3:assert pair
    if len(F)>=5:assert tri
    if len(F)>=4:assert tri or len(X&F)>=2
    if len(F)>=7:assert len(X&F)>=2
for q in S:
    if q:
        for i in q:assert (q-{i}) in T
print('105 vertices, 802 edges. Structure, colouring, partners and 512 availability sets checked.')
