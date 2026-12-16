"""Independent replay with named colours and capacity counts."""
from pathlib import Path
import collections
K,N=5,7
if not __debug__:raise SystemExit('Enable assertions')
data=Path(__file__).with_name('wide.txt')
P=set(range(K))
counts=collections.Counter()
visited=set()
book={}
for row in data.read_text().splitlines():
    *key,role,i=map(int,row.split())
    assert len(key)==6+K and 0<=i<K and tuple(key) not in book
    book[tuple(key)]=(role,i)
def rec(R,L,bob):
    u,a,b,h,t,g=R
    U,A,B,F,C,S=L
    D=B|F
    caps=2*max(1,t)
    legal=[P-F-S,P-F-S,P-C,P-U-A-C,P-D,P-U-A]
    assert (u,a,b)==(1,0,0)
    if bob:
        vals={c:sum(w for w,X in zip((1,2,4,8,16,64),L) if c in X) for c in P}
        order=sorted(P,key=vals.get)
        key=R+tuple(sorted(vals.values()))
        counts['bob']+=1
        if key in visited:return
        visited.add(key)
    if h and not legal[3]:
        counts['block']+=1
        return
    def step(j,c):
        m=list(R)
        if j==3:m[j]-=1
        elif j<3:pass
        elif bob and j==5:
            assert t<N
            m[5 if t and t+g<caps else 4]+=1
        else:
            if bob:assert j==4 and t<N
            m[4]+=1
        rec(tuple(m),L[:j]+(L[j]|{c},)+L[j+1:],not bob)
    if not bob:
        rec((u,a,b,h,t+1,g),L,True)
        for j in range(6):
            if j==3 and not h:continue
            for c in legal[j]:step(j,c)
    elif key in book:
        role,i=book[key]
        j={1:0,2:1,4:2,8:3,16:4,32:5}[role]; c=order[i]
        assert c in legal[j] and (j in (4,5) or j==3 and h)
        counts['rows']+=1
        step(j,c)
    else:
        assert t<N
        if len(P-D)<=1:
            counts['one']+=1
            return
        assert not h and len(F)==1 and not F&(C|U|A)
        for v in S&C:
            for p in (S|F)-{v}:
                if len(P-D-{v,p})<=2:
                    counts['descent']+=1
                    counts['t',t]+=1
                    return
        raise ValueError(key)
assert __debug__
rec((1,0,0,1,0,0),(set(),)*6,False)
assert counts['rows']==len(book)
print(data.name,dict(counts))
