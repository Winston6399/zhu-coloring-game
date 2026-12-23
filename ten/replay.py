from pathlib import Path
from collections import Counter
import sys
arg = sys.argv[1]
bookfile = {'3':'search3.txt','4':'four.txt','6':'pol.txt','join':'join.txt'}[arg]
extra = int(arg == 'join')
k_size = 6 if extra else int(arg)
from itertools import product
if not __debug__:raise SystemExit('Enable assertions')
book={}
for line in Path(__file__).with_name(bookfile).read_text().splitlines():
    *key,j,c=map(int,line.split())
    if not extra:key.insert(6,0)
    assert len(key)==7+k_size and tuple(key) not in book
    book[tuple(key)]=j,c
cnt=Counter()
seen=set()
P=set(range(k_size))
def visit(H,L,bob,twice=frozenset()):
    u,a,e,d,h,t,w=H
    U,A,E,B,F,C,S,T,J=L
    D=B|F
    legal=[P-D-S-T,P-F-S,P-F-T,P-U-C,P-U-A-E-C,P-D,P-U-A,P-U-E,P-J]
    if bob:
        values={i:256*(i in twice and i not in U|A|E|B|F)+sum((512 if k==8 else 2**k) for k,x in enumerate(L) if i in x) for i in P}
        order=sorted(P,key=values.get)
        key=H+tuple(sorted(values.values()))
        cnt['calls']+=1
        if key in seen:return
        seen.add(key)
    if any(H[i] and not legal[i] for i in (0,3,4)):
        cnt['block']+=1
        return
    assert t<7
    def step(k,x):
        R=list(H)
        if k<5:R[k]-=1
        elif k==8:R[6]-=1
        else:R[5]+=1
        assert min(R)>=0
        visit(tuple(R),L[:k]+(L[k]|{x},)+L[k+1:],not bob,twice|{x} if k==5 and x in C else twice)
    if not bob:
        visit((*H[:5],t+1,w),L,True,twice)
        for k,ch in enumerate(legal):
            if (k<5 and H[k]==0) or (k==8 and not w):continue
            for x in ch:step(k,x)
    elif key in book:
        j,c=book[key]
        assert j in [1,2,4,8,16,32,64,128] and 0<=c<k_size
        k=j.bit_length()-1
        x=order[c]
        assert k<5 or t<6
        assert x in legal[k] and (k or x in U-J)
        cnt['rows']+=1
        step(k,x)
    else:
        if len(P-D)<2 or any(H[j] and len(legal[j])==1 and not legal[j]&D for j in (3,4)):
            cnt['early']+=1
            return
        if not u and len(P-D)<=3:
            for v,p in product(P-U-E,P-U):
                if len(P-D-{v,p})<=1:
                    cnt['oneT']+=1
                    return
        assert not h and len(F)==1
        pool=(P-U-A-E-D)&(C if d else P)&(T if e else P)
        if t==6:pool=pool-twice
        for v in pool:
            for p in (P-U-{v})&(D|S|T if u else P):
                if len(P-D-{v,p})<=2:
                    cnt['tree']+=1
                    cnt['t',t]+=1
                    if v not in S and a:cnt['unsealedA']+=1
                    return
        raise ValueError((H,L,key))
visit((4,1,1,2,1,0,4*extra),(set(),)*9,False)
assert cnt['rows']==len(book)
print('Policy replay',k_size,dict(cnt))
