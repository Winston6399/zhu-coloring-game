"""Independent named-colour replay, using the encoded policies supplied to Lean."""
from pathlib import Path
import sys,collections
K = int(sys.argv[1])
if K not in (5, 6) or not __debug__:
    raise SystemExit("Use python check.py 5 or python check.py 6 with assertions enabled")
N, H = 6, 1
data = Path(__file__).with_name(f"lean{K}.txt")
P=set(range(K))
counts=collections.Counter()
visited=set()
book={}
for row in data.read_text().splitlines():
    *key,role,i=map(int,row.split())
    assert len(key)==6+K and tuple(key) not in book
    book[tuple(key)]=(role,i)
def rec(R,L,bob):
    u,a,b,h,t,g=R
    U,A,B,F,C,S,I=L
    D=B|F
    caps=2**H*max(1,t)
    legal=[P-D-S-I,P-F-S,P-U-C,P-U-A-C,P-D,P-U-A,P-U]
    if bob:
        vals={c:sum(w for w,X in zip((1,2,4,8,16,32,64),L) if c in X) for c in P}
        order=sorted(P,key=vals.get)
        key=R+tuple(sorted(vals.values()))
        counts['bob']+=1
        if key in visited:return
        visited.add(key)
    if any(R[j] and not legal[j] for j in [0,2,3]):
        counts['block']+=1
        return
    def step(j,c):
        m=list(R)
        if j<4:m[j]-=1
        elif bob and j==5:
            assert t<N
            m[5 if t and t+g<caps else 4]+=1
        else:
            if bob:assert j==4 and t<N
            m[4]+=1
        rec(tuple(m),L[:j]+(L[j]|{c},)+L[j+1:],not bob)
    if not bob:
        rec((u,a,b,h,t+1,g),L,True)
        for j in range(7):
            if j<4 and not R[j]:continue
            for c in legal[j]:step(j,c)
    elif key in book:
        role,i=book[key]
        j={1:0,2:1,4:2,8:3,16:4,32:5}[role]; c=order[i]
        assert c in legal[j] and (j>=4 or R[j]>0)
        counts['rows']+=1
        step(j,c)
    else:
        assert t<N
        if len(P-D)<=1 or any(R[j] and len(legal[j])==1 and not D&legal[j] for j in (2,3)):
            counts['early']+=1;return
        assert not h and len(F)==1 and not F&(C|U|A) and len(P-D)<=3+H
        for v in P-D-U-A:
            lock=(u or a) and v not in S
            if lock and t+1+(not t or t+g>=caps)>=N:continue
            blocked=(U|C)-D if b else P-D
            keep=legal[0]-{v} if u else U
            if v in blocked and keep<=blocked-{v} and len(keep)<=min(2,len(P-D)-1) and len(blocked)>=min(3,len(P-D)):
                counts['descent']+=1
                return
        raise ValueError(key)
assert __debug__
rec((4,2,2,1,0,0),(set(),)*7,False)
assert counts['rows']==len(book)
print(data.name,dict(counts))
