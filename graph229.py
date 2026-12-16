"""Canonical 229-vertex graph. stdlib, no data dependencies."""
import itertools
from pathlib import Path
def graph():
    # U 0..3, A 4..6, B 7..9, b 10, e 11
    G=[set() for i in range(229)]
    def edge(i,j):
        assert j not in G[i] and i!=j
        G[i].add(j)
        G[j].add(i)
    def join(P,Q):
        for i,j in itertools.product(P,Q):edge(i,j)
    U,A,D=range(4),range(4,7),range(7,11)
    join(U,range(7,12))
    join(A,[10])
    for i in range(12,229,31):
        join(U,range(i,i+3))
        for a in range(4):
            first=i+3+7*a
            c=range(first,first+6)
            s=first+6
            join(c,D)
            join(c,[i,i+1+a//2])
            join([s],list(U)+list(A)+list(c)[1:])
            for j in range(6):edge(c[j-1],c[j])
    return G
def check(G):
    # Verify three-colourability, degrees, triangle and connectedness
    f=[0]*7+[1]*5+([1]*3+[0,2,0,2,0,2,1]*4)*7
    assert all(f[i]!=f[j] for i,N in enumerate(G) for j in N)
    assert {13+2,16}<=G[7] and 16 in G[15]
    assert list(map(len,G))==[54]*4+[29]*3+[172]*3+[175,4]+([28,16,16]+[8,9,9,9,9,9,12]*4)*7
    seen={0}
    while any(G[i]-seen for i in seen):seen=seen.union(*(G[i] for i in seen))
    assert len(seen)==len(G)==229 and sum(map(len,G))==2*1619
def independent(G):
    # Map the second generator's labels to this numbering.
    from cycle import build,audit
    L,E=build(6,7)
    audit(6,7,L,E)
    p=[i if i<12 else i-6 if i>=18 else None for i in range(len(L))]
    assert sorted((p[i],p[j]) for i,j in E if None not in (p[i],p[j]))==[(i,j) for i,N in enumerate(G) for j in sorted(N) if i<j]
if __name__=='__main__':
    G=graph()
    check(G)
    independent(G)
    Path("229.edges").write_text(''.join(f'{i} {j}\n' for i,N in enumerate(G) for j in sorted(N) if i<j))
    print('229 vertices, 1619 edges, connected, chromatic number 3')
