"""Check graph predicates and the new branch of the six-colour proof without policy lookup."""
from itertools import combinations,product
from pathlib import Path
if not __debug__: raise SystemExit('Enable assertions')
root=Path(__file__).parent
P=set(range(6))
def graph(n):
    group=lambda a,b: (a<5)==(b<5)
    units=range(10)
    empty=frozenset()
    labels=[('U',empty)]*4+[('A',empty),('E',empty),('B',empty),('B',empty),('b',empty)]
    for tag,width in [('S',3),('T',2)]:
        labels.extend((tag,set(t)) for t in combinations(units,width) if group(t[0],t[-1]))
        labels.append((tag,empty))
    for u in units:
        labels.append(('R',u))
        labels.extend(('C',(u,i)) for i in range(6))
    labels.extend([('J',empty)]*(n-121))
    def test(i,j):
        a,d=labels[i];b,f=labels[j]
        if b=='J':return i==0 or a=='J'
        if a=='U':return b in 'BbSTR'
        if a in 'AE':return b=='b' or a+b in ('AS','ET')
        if b!='C':return False
        if a in 'Bb':return True
        u,k=f
        if a=='C':return u==d[0] and (d[1]-k)%6 in (1,5)
        if a=='R':return d==u
        return u in d and k in ({1,3,4,5} if a=='S' else {1,2,3,5})
    assert len(labels)==n
    E={tuple(map(int,line.split())) for line in (root/(str(n)+'.edges')).read_text().splitlines()}
    assert E=={(i,j) for i,j in combinations(range(n),2) if test(i,j)}
    coloured=[0 if a in 'UAE' or a=='C' and d[1]%2==0 else 1 if a=='C' else 2 for a,d in labels]
    if n==125:coloured[121:]=[1,2,3,4]
    assert all(coloured[i]!=coloured[j] for i,j in E)
    D={0}
    while True:
        old=len(D)
        D|={i for i,j in E if j in D}|{j for i,j in E if i in D}
        if old==len(D):break
    assert len(D)==n
    print('checked',n,len(E))
graph(121);graph(125)
# Simultaneously allow Alice to add a colour to D and to fill E after the first S.
# D is a set of colours, and only three vertices may receive these colours.
X={0};start={1,2}
def future(D):return [D]+[D|{c} for c in P-D-X if len(D)<3]
def root_works(D,v,w):
    for p in P-X:
        R=P-D-{p}
        if len(R-{v})<=1 or w!=None and len(R-{w})<=1:return True
        if w!=None and R-{v,w}==X:return True
    return False
count=0
for a in P:
    for v in P-X-start-{a}:
        for d in future(start):
            if root_works(d,v,None):continue
            for e in P:
                W=P-X-d-{v,e}
                assert W
                for w in W:
                    for end in future(d):
                        assert root_works(end,v,w)
                        count+=1
print('tested',count,'two-satellite endings modulo colours')
