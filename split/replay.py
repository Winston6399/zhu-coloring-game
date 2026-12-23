"""Replay a sorted policy using colour sets and an independently defined terminal test."""
from pathlib import Path
from collections import Counter
from sys import argv
if not __debug__: raise SystemExit("Run with assertions")
bname=argv[1]
extra=4 if bname=='join' else 0
size={'pol':6,'join':6,'s3':3,'s4':4}[bname]
book={}
for line in Path(__file__).with_name(bname+'.txt').open():
    *q,j,c=map(int,line.split())
    assert len(q)==8+size and tuple(q) not in book
    book[tuple(q)]=j,c
P=set(range(size))
stats=Counter()
seen=set()
def visit(H,L,bob):
    u,a,e,d,h,t,used,w=H
    U,A,E,B,F,C,S,T,J=L
    D=B|F
    possible=(P-D-S-T,P-F-S,P-F-T,P-U-C,P-U-A-E-C,P-D,P-U-A,P-U-E,P-J)
    if any(H[i] and not possible[i] for i in (0,3,4)):
        stats['blocked']+=1
        return
    assert 0<=t<=6
    def put(k,x):
        R=list(H)
        if k<5:R[k]-=1
        elif k==8:R[7]-=1
        else:R[5]+=1
        if bob and k==7:R[6]=1
        assert min(R)>=0
        visit(tuple(R),L[:k]+(L[k]|{x},)+L[k+1:],not bob)
    if not bob:
        visit((*H[:5],t+1,used,w),L,True)
        for k,ch in enumerate(possible):
            if k<5 and H[k]==0 or k==8 and w==0:continue
            for x in ch:put(k,x)
        return
    V=[sum(1<<i for i,Y in enumerate(L[:8]) if x in Y)+512*(x in J) for x in P]
    key=H+tuple(sorted(V))
    if key in seen:return
    seen.add(key)
    if key in book:
        j,c=book[key]
        assert j in [1,2,4,8,16,32,128] and 0<=c<size
        k=j.bit_length()-1
        x=sorted(P,key=V.__getitem__)[c]
        assert x in possible[k] and (k or (x in U and x not in J))
        if k>=5:assert t<6
        stats['rows']+=1
        put(k,x)
        return
    if any(H[k] and len(possible[k])==1 and not possible[k]&D for k in (3,4)):
        stats['force']+=1
        return
    if len(P-D)<=1:
        stats['trivial']+=1
        return
    if not u and any(len(P-D-{v,p})<=1 for v in P-U-E for p in P-U):
        stats['edge']+=1
        return
    assert t-used<=5
    if size==6 and not u and len(U)==1 and len(D)==2:
        assert len(P-D-U-A)>=2 and len(P-D-U-E)>=2
        stats['split',t,used]+=1
        return
    assert not h
    for v in P-D-U-A-E:
        if d and v not in C or e and v not in T: continue
        for p in P-U-{v}:
            if u and p not in D|S|T: continue
            if len(P-D-{v,p})<=2:
                stats['same',t,used]+=1
                return
    raise AssertionError((H,L))
visit((4,1,1,2,1,0,0,extra),(set(),)*9,False)
assert len(book)==stats['rows']
print(bname, 'policy rows',len(book),'reached',len(seen), 'by exit',dict(sum((Counter({k[0] if type(k)==tuple else k:v}) for k,v in stats.items()),Counter())))
