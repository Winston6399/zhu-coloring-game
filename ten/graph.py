from itertools import combinations
from pathlib import Path
V=set(range(10))
G=[range(5),range(5,10)]
sub=lambda m:[set(j) for g in G for j in combinations(g,m)]
S=sub(3)+[V-{i} for i in range(10)]
T=sub(2)
E=set()
def link(a,b):
    assert a!=b
    E.add(tuple(sorted([a,b])))
for i in range(4):
    for j in [6,7,8]:link(i,j)
for i in [4,5]:link(i,8)
for i in V:
    r=59+7*i
    for u in range(4):link(u,r)
    for j in range(6):
        x=r+1+j
        for k in [r,6,7,8,r+1+(j+1)%6]:link(x,k)
for h,g in enumerate(S+T,9):
    for u in [0,1,2,3,4 if h<39 else 5]:link(h,u)
    for i in g:
        for j in [1,3,5,4 if h<39 else 2]:link(h,60+7*i+j)
def check(n):
    print(n,len(E))
    assert Path(str(n)+'.edges').read_text()==(''.join(f'{i} {j}\n' for i,j in sorted(E)))
check(129)
for a,b in combinations([0,129,130,131,132],2):link(a,b)
check(133)
# Check the selection after hits on the ten regions (ordinary satellites charged to min)
for f in range(1024):
    clean={i for i in V if (f>>i)&1==0}
    if len(clean)<4:continue
    assert any(t<=clean for t in T)
    if len(clean)>=5:assert any(s<=clean for s in S[:20])
    else:
        for v in V-clean:
            wide=V-{v}
            assert wide in S
            for a in clean:assert any(t<=clean-{a} for t in T)
print("region checks passed")
