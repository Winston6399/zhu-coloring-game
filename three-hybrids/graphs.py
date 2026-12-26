"""Independent generator of four illustrative rejected candidates."""
from itertools import combinations
from pathlib import Path
M = [240,204,43]
S = [190,126,189,125,219,231,215,183,119,159,95]
T = [2**a + 2**b for g in [range(4),range(4,8)] for a,b in combinations(g,2)] + [0]
def graph(n, common=0):
    if common==0:
        mm,ss=M,S
    else:
        mm=[15,51,197 if common==1 else 195]
        ss=[255^p for p in range(256) if p.bit_count()==2 and all(p&m for m in mm)]
        assert len(ss)==11+common
    assert n>=85+len(ss)
    assert n in (97,99)
    edges=set()
    def join(A,B):
        for x in A:
            for y in B: edges.add(tuple(sorted((x,y))))
    U,A,E,Q,b=range(4),[4],[5],[6,7],[8]
    J=range(n-4,n)
    join(U,Q);join(U,b);join(A+E,b);join(b,J)
    edges.update(combinations(J,2))
    col=[0]*6+[1]*3+[2]*3
    for i in range(8):
        r=12+7*i
        C=list(range(r+1,r+7))
        join([r],U);join([r],C);join(C,Q+b)
        for x,y in zip(C,C[1:]+C[:1]):join([x],[y])
        col.extend([2]+[3,4]*3)
    def sat(first,ms,ctl,js):
        for y,m in enumerate(ms,first):
            join([y],list(U)+ctl)
            for i in range(8):
                if m & (1<<i):join([y],[13+7*i+j for j in js])
    sat(9,mm,A+E,[1,2,3,4,5])
    sat(68,ss+[0]*(n-85-len(ss)),A,[1,3,4,5])
    sat(n-17,T,E,[1,2,3,5])
    col.extend([2]*(n-72)+[0,2,3,4])
    assert len(col)==n and all(0<=a<b<n and col[a]!=col[b] for a,b in edges)
    assert set(combinations([8,*J],2))<=edges
    reach={8}
    for _ in range(2):
        reach |= {w for e in edges if not reach.isdisjoint(e) for w in e}
    assert reach==set(range(n))
    assert all(any(not (m & p) and (i&m).bit_count()>=2 for m in mm) or
               any(not (m & p) and sum(max(0,(i&m&g).bit_count()-1) for g in [15,240])>=2 for m in ss)
               for i in range(256) for p in range(256) if i.bit_count()==4 and p.bit_count()==2 and not p&i)
    return sorted(edges)
def main(write=False):
    for n,common in [(97,0),(99,0),(97,1),(99,2)]:
        edges=graph(n,common)
        label=str(n) if not common else f"shared{common}-{n}"
        data=''.join(f'{a} {b}\n' for a,b in edges).encode()
        path=Path(__file__).with_name(f'{label}.edges')
        if write: path.write_bytes(data)
        assert path.read_text(encoding='ascii').encode()==data
        print(f'{label} / {n} vertices, {len(edges)} edges, connected, clique and colouring of size 5, 420 cases OK')
if __name__=='__main__':
    import sys
    assert __debug__
    main('--write' in sys.argv)
