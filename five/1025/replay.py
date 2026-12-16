from pathlib import Path
from collections import Counter
import sys
k_size = int(sys.argv[1])
assert k_size in (3, 6)
from itertools import product
if not __debug__:raise SystemExit('Enable assertions')
book={}
for line in Path(__file__).with_name("pol.txt" if k_size == 6 else "search3.txt").read_text().splitlines():
    *key,j,c=map(int,line.split())
    assert len(key)==6+k_size and tuple(key) not in book
    book[tuple(key)]=j,c
cnt=Counter()
seen=set()
P=set(range(k_size))
def visit(H,L,bob):
    u,a,e,d,h,t=H
    U,A,E,B,F,C,S,T=L
    D=B|F
    legal=[P-D-S-T,P-F-S,P-F-T,P-U-C,P-U-A-E-C,P-D,P-U-A,P-U-E]
    if bob:
        values={i:sum(2**k for k,x in enumerate(L) if i in x) for i in P}
        order=sorted(P,key=values.get)
        key=H+tuple(sorted(values.values()))
        cnt['calls']+=1
        if key in seen:return
        seen.add(key)
    if any(H[i] and not legal[i] for i in (0,3,4)):
        cnt['block']+=1
        return
    assert t<8
    def step(k,x):
        R=list(H)
        if k<5:R[k]-=1
        else:R[5]+=1
        assert min(R)>=0
        visit(tuple(R),L[:k]+(L[k]|{x},)+L[k+1:],not bob)
    if not bob:
        visit((*H[:5],t+1),L,True)
        for k,ch in enumerate(legal):
            if k<5 and H[k]==0:continue
            for x in ch:step(k,x)
    elif key in book:
        j,c=book[key]
        assert j in [1,2,4,8,16,32,64,128] and 0<=c<k_size
        k=j.bit_length()-1
        x=order[c]
        assert x in legal[k] and (k or x in U)
        cnt['rows']+=1
        step(k,x)
    else:
        if len(P-D)<2 or any(H[j] and len(legal[j])==1 and not legal[j]&D for j in (3,4)):
            cnt['early']+=1
            return
        assert k_size == 6 and not h and len(F)==1
        pool=(P-U-A-E-D)&(C if d else P)&(S if a else P)&(T if e else P)
        for v,q in product(pool,repeat=2):
            if v!=q and u and q not in S|T:continue
            for p in (P-U-{v,q})&(D|S|T if u else P):
                rest=P-D-{v,q,p}
                if len(rest)<=2:
                    cnt['one' if v==q else 'two']+=1
                    cnt['t',t]+=1
                    return
        raise ValueError((H,L,key))
visit((4,1,1,2,1,0),(set(),)*8,False)
assert cnt['rows']==len(book)
print('Policy replay',k_size,dict(cnt))
