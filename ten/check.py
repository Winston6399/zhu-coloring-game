from pathlib import Path
from itertools import combinations,product
if not __debug__:raise SystemExit('Enable assertions')
base=Path(__file__).resolve().parent
orig=base
E={tuple(map(int,l.split())) for l in (orig/'129.edges').read_text().splitlines()}
Q=[0,129,130,131,132]
E.update(combinations(Q,2))
assert len(E)==1374
N=[set() for _ in range(133)]
for i,j in E:
    assert 0<=i<j<=132
    N[i].add(j)
    N[j].add(i)
assert set.union(N[0],*(N[x] for x in N[0]))==set(range(133))
assert all(N[x]==set(Q)-{x} for x in Q[1:])
for i in range(1,4):assert N[i]==N[0]-set(Q)
C=[0]*133
for i in range(129):
    if i in (6,7,8) or 9<=i<59 or i>=59 and (i-59)%7==0:C[i]=1
    if i>=59 and (i-59)%7 in (2,4,6):C[i]=2
C[129:]=[1,2,3,4]
assert all(C[x]!=C[y] for x,y in E)
for k in (4,5,6):
    n=0
    for v in product(range(k+1),repeat=5):
        used=[c for c in v if c]
        if len(used)!=len(set(used)):continue
        n+=1
        if k==4:assert 0 in v
        if k>=5 and 0 in v[1:]:assert set(range(1,k+1))-set(used)
    print(k,n,'proper clique states')
out=''.join(f'{x} {y}\n' for x,y in sorted(E))
assert (base/'133.edges').read_text()==out
print('Order 133, size 1374. Connected. Chromatic number 5.')
