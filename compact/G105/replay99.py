"""Independent policy check, including conservative coverage counts. Run from any cwd."""
from pathlib import Path
from collections import Counter
import sys
if not __debug__: raise SystemExit("Enable assertions")
if len(sys.argv)!=2 or sys.argv[1] not in ('q3.txt','q4.txt','q6.txt'):
    raise SystemExit('Pass q3.txt, q4.txt or q6.txt')
k=int(sys.argv[1][1])
book={}
for line in Path(__file__).with_name(sys.argv[1]).open():
    *q,j,c=map(int,line.split())
    assert len(q)==9+k and tuple(q) not in book
    book[tuple(q)]=j,c
P=set(range(k))
stats=Counter()
seen=set()
plain=[[9,9,9,9],[6,5,5,5],[5,2,2,2],[3,1,1,1],[1,1,0,0],[0]*4,[0]*4]
combo=[[9,9,9,9],[9,6,6,6],[9,5,2,2],[5,3,1,1],[5,1,1,0],[2,0,0,0],[0]*4]
# Verify the scalar bounds against every possible dirty-set size and
# every number of affected cycles, independently of the control search.
from itertools import product
def quality(x,y,q):
    ordinary=(4 if x==0 else int(x==1))
    if y<3 and q<2:ordinary+=1 if q else (2 if y==2 else 5)
    return ordinary
for m in range(7):
    for x,y in product(range(5),range(6)):
        if x+y>m:continue
        for i,j in product(range(x+1),range(y+1)):
            for p in range(min(i+j,3),4):
                assert quality(x,y,j)>=plain[m][p]
                if x>2 or i:assert quality(x,y,j)>=combo[m][p]
        for size in (2,3):
            a=size+2-m
            if a<0:continue
            for js in product(range(y+1),repeat=size):
                if x+sum(js)>m:continue
                if max(quality(x,y,j) for j in js)>a:continue
                assert size==3 and x<=2 and y+size>m
print('Single, double and triple bounds verified.')
# Rows store vacancies, move count, reserve, S and M occupancies,
# followed by the sorted colour masks, action and colour index.
def visit(H,L,R,bob):
    u,a,e,d,h,t,o,z,hy=H
    sn=z+hy
    U,A,E,B,F,C,S,T,C2,C3,Z,_,_,C4,W=L
    assert len(Z)<=1 and C4<=C3<=C2<=C
    D=B|F
    possible=(P-D-S-T-W,P-F-S,P-F-T,P-U-C,P-U-A-E-C,P-D,P-U-A,P-U-E,set(),set(),P-U-A-E)
    if any(H[i] and not possible[i] for i in (0,3,4)):
        stats['blocked']+=1
        return
    m=t-o-sn
    assert hy==len(Z)
    assert 0<=m<=t<=6 and z>=len(S-Z)
    def count(x):return (x in C)+(x in C2)+(x in C3)
    def stock(x,hy=False):
        allowance=z-(x in S-Z)
        return (combo if hy and not Z else plain)[m][count(x)]>allowance
    def put(i,x):
        H2=list(H)
        L2=list(L)
        Q=list(R)
        if i<5:H2[i]-=1
        elif i!=14:
            H2[5]+=1
            if i in (6,10):H2[7 if i==6 else 8]+=1
            else:Q=[max(0,v-1) for v in R]
        if i==10:
            L2[6]=S|{x}
            L2[7]=T|{x}
        if i==5:
            for role,old in [(8,C),(9,C2)]:
                if x in old:L2[role]=L[role]|{x}
        if bob and i==7:H2[6]=1
        if bob and i==6:
            assert x not in S and stock(x) and t<=4
            Q[x]=3 if m<=1 and not z else 2

        assert min(H2)>=0
        if i!=15:L2[i]=L2[i]|{x}
        visit(tuple(H2),tuple(L2),tuple(Q),not bob)
    if not bob:
        put(15,None)
        for i,ch in enumerate(possible):
            if i<5 and not H[i] or i==10 and Z:continue
            for x in ch:put(i,x)
        return
    V=[sum(1<<i for i,Y in enumerate(L) if x in Y)+2048*R[x] for x in P]
    key=H+tuple(sorted(V))
    if key in seen:return
    seen.add(key)
    if key in book and not W:
        j,c=book[key]
        assert j in [1,2,4,8,16,32,64,128,16384] and 0<=c<k
        i=j.bit_length()-1
        x=sorted(P,key=V.__getitem__)[c]
        if i==14:
            assert H==(3,0,0,0,0,3,0,0,0) and x in E&C-C2-U and C-E
            assert not any(R)
            stats['rows']+=1
            stats['corner']+=1
            put(i,x)
            return
        assert x in possible[i] and (i or x in U)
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
    def prev(v):return R[v]>0
    if not W and not u and len(U)==1 and len(D)==2:
        valid=P-D-U-A
        for v in valid:
            if stock(v) or prev(v):
                stats['split' if stock(v) else 'split-prior']+=1
                return
        if len(valid)>=2 and m+z<=4:
            stats['double']+=1
            return
        if len(valid-E)==3 and not Z and m+z<=5 and (not d+h or valid<=C):
            stats['triple']+=1
            return
    for v in P-D-U-A-E:
        if (d or h) and v not in C:continue
        fixed=any((not u or p in D|S|T|W) and len(P-D-{v,p})<=2 for p in P-U-{v})
        flex=sum(len(P-D-{v,p})<=2 for p in P-U-{v})>=2
        if fixed or flex:
            if prev(v):
                stats['prior']+=1
                return
            if not Z and v not in C and m<=2:
                stats['hybrid']+=1
                return
        if fixed and (not e or v in T):
            if stock(v,True):
                stats['regular']+=1
                return
    raise AssertionError((H,L,R))
visit((4,1,1,2,1,0,0,0,0),(set(),)*15,(0,)*k,False)
assert len(book)==stats['rows']
print(len(book),len(seen),dict(stats))
