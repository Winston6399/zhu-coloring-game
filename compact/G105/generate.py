from itertools import combinations
from pathlib import Path
V=set(range(9))
G=[range(4),range(4,9)]
sub=lambda m:[set(j) for g in G for j in combinations(g,m)]
S=[set(t) for g,k in zip(G,[3,4]) for t in combinations(g,k)]
T=sub(2)+[set()]
E=set()
def link(a,b):
    assert a!=b
    E.add(tuple(sorted([a,b])))
for i in range(4):
    for j in [6,7,8]:link(i,j)
for i in [4,5]:link(i,8)
for i in V:
    r=36+7*i
    for u in range(4):link(u,r)
    for j in range(6):
        x=r+1+j
        for k in [r,6,7,8,r+1+(j+1)%6]:link(x,k)
for h,g in enumerate(S+T,9):
    for u in [0,1,2,3,4 if h<18 else 5]:link(h,u)
    for i in g:
        for j in [1,3,5,4 if h<18 else 2]:link(h,37+7*i+j)
def write(n):
    print(n,len(E))
    Path(__file__).with_name(str(n)+'.edges').write_text(''.join(f'{i} {j}\n' for i,j in sorted(E)))
for u in range(6): link(35,u)
for i in range(4):
    for j in range(1,6):link(35,37+7*i+j)
for a,b in combinations(range(99,104),2):link(a,b)
for a in [6,7,8,99]:link(a,104)
write(105)
