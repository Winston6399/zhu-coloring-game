"""Independent replay with named colours and capacity counts."""
from pathlib import Path
import sys, collections
K,N=int(sys.argv[1]),7
if K not in (3,4,5,7) or not __debug__:
    raise SystemExit("Require k=3,4,5,7 and assertions enabled")
data=Path(__file__).with_name(f'exact{K}.txt')
P=set(range(K))
counts=collections.Counter()
visited=set()
book={}
for row in data.read_text().splitlines():
    *key,role,i=map(int,row.split())
    assert len(key)==7+K and 0<=i<K and tuple(key) not in book
    book[tuple(key)]=(role,i)
def rec(R,L,bob):
    u,a,b,h,t,g,w=R
    U,A,B,F,C,S,I,Rp=L
    D=B|F
    legal=[P-D-S-I,P-F-S,P-U-C,P-U-A-C,P-D,P-U-A,P-U]
    if bob:
        vals={c:sum(w for w,X in zip((1,2,4,8,16,64,32,128),L) if c in X) for c in P}
        order=sorted(P,key=vals.get)
        key=R+tuple(sorted(vals.values()))
        counts['bob']+=1
        if key in visited:return
        visited.add(key)
    if any(R[j] and not legal[j] for j in [0,2,3]):
        counts['block']+=1
        return
    def step(j,c,cross=False):
        m=list(R)
        if cross==2:m[5]+=1
        elif cross:m[6]=min(w+1,2);m[4]+=1
        elif j<4:m[j]-=1
        elif bob and j==5:
            assert t<N
            if g==3: assert t<6 and K==5
            m[5 if g<3 else 4]+=1
        else:
            if bob:assert j==4 and t<N
            m[4]+=1
        mL=L[:j]+(L[j]|{c},)+L[j+1:]
        if j==4 and c in C:mL=mL[:-1]+(Rp|{c},)
        rec(tuple(m),mL,not bob)
    if not bob:
        rec((u,a,b,h,t+1,g,w),L,True)
        if U:
            rec((u,a,b,h,t+1,g,min(2,w+1)),L,True)
            if g<3:rec((u,a,b,h,t,g+1,w),L,True)
        for j in range(6):
            if j<4 and not R[j] or j==5 and U:continue
            for c in legal[j]:
                step(j,c)
                if j==5:
                    step(j,c,True)
                    if g<3:step(j,c,2)
    elif key in book:
        role,i=book[key]
        j={1:0,2:1,4:2,8:3,16:4,32:5}[role]; c=order[i]
        assert c in legal[j] and (j>=4 or R[j]>0)
        if j==0:assert c in U
        if j==1 and U:assert c in U|A
        counts['rows']+=1
        step(j,c)
    else:
        assert t<N
        if len(P-D)<=1 or any(R[j] and len(legal[j])==1 and not D&legal[j] for j in (2,3)):
            counts['early']+=1;return
        assert not h and len(F)==1 and not F&(C|U|A) and len(P-D)<=5
        for v in P-D-U-A:
            lock=(u or a) and v not in S
            blocked=(U|C)-D if b else P-D
            keep=legal[0]-{v} if u else U
            if v not in blocked:continue
            for q in (blocked-A-U-{v} if len(P-D)==5 else [v]):
                if q!=v:
                    if v in Rp or t>5 or (v in C and w>=2) or ((u or a) and q not in S):continue
                for x in blocked-{v,q}:
                    for y in blocked-{v,q}:
                        drops=P-D-{x,y,v,q}
                        if len(drops)>1 or not keep<={x,y}:continue
                        if drops and (drops&U or u and drops&legal[0]):continue
                        counts['bridge' if q!=v else 'simple']+=1
                        if q!=v:counts['hits',int(v in C)]+=1
                        return
        raise ValueError(key)
assert __debug__
rec((4,3,3,1,0,0,0),(set(),)*8,False)
assert counts['rows']==len(book)
print(data.name,dict(counts))
