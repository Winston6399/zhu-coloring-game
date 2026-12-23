from itertools import combinations
from pathlib import Path
V=set(range(10))
G=[range(5),range(5,10)]
sub=lambda m:[set(j) for g in G for j in combinations(g,m)]
S=sub(3)+[set()]
T=sub(2)+[set()]
E=set()
def link(a,b):
    assert a!=b
    E.add(tuple(sorted([a,b])))
for i in range(4):
    for j in [6,7,8]:link(i,j)
for i in [4,5]:link(i,8)
for i in V:
    r=51+7*i
    for u in range(4):link(u,r)
    for j in range(6):
        x=r+1+j
        for k in [r,6,7,8,r+1+(j+1)%6]:link(x,k)
for h,g in enumerate(S+T,9):
    for u in [0,1,2,3,4 if h<30 else 5]:link(h,u)
    for i in g:
        for j in [1,3,5,4 if h<30 else 2]:link(h,52+7*i+j)
def write(n):
    print(n,len(E))
    Path(__file__).with_name(str(n)+'.edges').write_text(''.join(f'{i} {j}\n' for i,j in sorted(E)))
write(121)
for a,b in combinations([0,121,122,123,124],2):link(a,b)
write(125)
assert (len(S),len(T))==(21,21)
for f in range(1024):
    clean={i for i in V if not(f>>i&1)}
    if len(clean)>=3:assert any(t and t<=clean for t in T)
    if len(clean)>=5:
        q=next(s for s in S if s and s<=clean)
        for i in V:
            assert any(t and t<=q-{i} for t in T)
print('All 1024 regions verified')
