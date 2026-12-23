"""Independent replay with named sets, including the old triple and adaptive root."""
from pathlib import Path
from collections import Counter
from sys import argv
if not __debug__: raise SystemExit("Assertions required")
name=argv[1]
k=6 if name=='join' else int(name[1:])
book={}
for line in Path(__file__).with_name(name+'.txt').open():
    *q,j,c=map(int,line.split())
    assert len(q)==10+k and tuple(q) not in book
    book[tuple(q)]=j,c
P=set(range(k))
stats=Counter()
seen=set()
def visit(H,L,bob):
    u,a,e,d,h,t,used,hy,age,w=H
    U,A,E,B,F,C,S,T,R,J,Z=L
    assert hy==len(Z)<=1 and len(R)<=1 and R<=S
    D=B|F
    possible=(P-D-S-T,P-F-S,P-F-T,P-U-C,P-U-A-E-C,P-D,P-U-A,P-U-E,set(),P-J,P-U-A-E)
    if any(H[i] and not possible[i] for i in (0,3,4)):
        stats['blocked']+=1
        return
    assert 0<=t<=6
    m=t-used-hy
    def put(i,x):
        H2=list(H)
        L2=list(L)
        if i<5:H2[i]-=1
        elif i==9:H2[9]-=1
        else:
            H2[5]+=1
            H2[8]=max(age-1,0)
        if i==10:
            H2[7]=1
            L2[6]=S|{x}
            L2[7]=T|{x}
        if bob and i==7:H2[6]=1
        if bob and i==6:
            assert not R and m<=4
            H2[8]=2
            L2[8]={x}
        assert min(H2)>=0
        if i!=11:L2[i]=L2[i]|{x}
        visit(tuple(H2),tuple(L2),not bob)
    if not bob:
        put(11,None)
        for i,ch in enumerate(possible):
            if i<5 and not H[i] or i==9 and not w or i==10 and hy:continue
            for x in ch:put(i,x)
        return
    V=[sum(1<<i for i,Y in enumerate(L) if x in Y) for x in P]
    key=H+tuple(sorted(V))
    if key in seen:return
    seen.add(key)
    if key in book:
        j,c=book[key]
        assert j in [1,2,4,8,16,32,64,128] and 0<=c<k
        i=j.bit_length()-1
        x=sorted(P,key=V.__getitem__)[c]
        assert x in possible[i] and (i or (x in U and (x not in J or u>=2)))
        if i>=5:assert t<6
        stats['rows']+=1
        put(i,x)
        return
    if any(H[i] and len(possible[i])==1 and not possible[i]&D for i in (3,4)):
        stats['force']+=1
        return
    if len(P-D)<=1:
        stats['trivial']+=1
        return
    if not u and any(len(P-D-{v,p})<=1 for v in P-U-E for p in P-U):
        stats['edge']+=1
        return
    if k==6 and not u and len(U)==1 and len(D)==2:
        for v in P-D-U-A:
            if m<=4 or age and v in R:
                assert len(P-D-U-{v})==2 and len(E)<=1
                stats['split' if m<=4 else 'split-prior']+=1
                return
    assert not h
    for v in P-D-U-A-E:
        if d and v not in C:continue
        fixed=any((not u or p in D|S|T) and len(P-D-{v,p})<=2 for p in P-U-{v})
        flex=sum(len(P-D-{v,p})<=2 for p in P-U-{v})>=2
        if fixed and (not e or v in T) and m<=4:
            stats['standard']+=1
            return
        if fixed or flex:
            if age and v in R:
                stats['prior-fixed' if fixed else 'prior-flex']+=1
                return
            if not Z and v not in C and (m<=2 or m<=5 and fixed and (not e or v in T)):
                stats['hybrid-early' if m<=2 else 'hybrid-late']+=1
                return
    raise AssertionError((H,L))
visit((4,1,1,2,1,0,0,0,0,4 if name=='join' else 0),(set(),)*11,False)
assert len(book)==stats['rows']
print(name,len(book),len(seen),dict(stats))
