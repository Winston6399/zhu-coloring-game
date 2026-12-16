"""Local cross-check with explicit lists. Alice may pass on any turn."""
from functools import cache
if not __debug__:
    raise SystemExit("Enable Python assertions")
@cache
def force(L,bob):
    if -1 in L: return True
    if not any(L): return False
    if not bob and not force(L,True):return False
    for i,a in enumerate(L):
        for c in range(4):
            if a & (1<<c):
                M=list(L)
                M[i]=0
                for j in ((i-1)%6,(i+1)%6):
                    if M[j]: M[j]=M[j]&~(1<<c) or -1
                if force(tuple(M),not bob)==bob:return bob
    return not bob

for m in [3,4]:
    assert force(((1<<m)-1,3,3,3,3,3),False)
print("Both ring endings confirmed",force.cache_info())
for i in range(6):
    j=(i+3)%6
    for k in set(range(6))-{i,j}:
        nbrs={(k+1)%6,(k-1)%6}
        assert any(nbrs <= {x,(x+2)%6,(x+4)%6} and
                   all(u==x or (u-y)%6 in (1,5) for u in nbrs)
                   for x,y in [(i,j),(j,i)])
print("Opposite-pair geometry confirmed")

# Verify the cross-group incidence and every local projected reply.
from pathlib import Path
from itertools import combinations
adj=[set() for j in range(137)]
for row in Path("137.edges").read_text().splitlines():
    i,j=map(int,row.split())
    adj[i].add(j)
    adj[j].add(i)
roots=list(range(11,137,18))
bridges={i+j for i in roots for j in (15,16,17)}
def body(i):return set(range(i,i+15))
def paths(i):return set(range(i+2,i+7))|set(range(i+9,i+14))
tests=0
for a,b in combinations(roots,2):
    F={s for s in bridges if adj[s]==set(range(7))|paths(a)|paths(b)}
    assert len(F)==1
    g=F.pop()
    assert (a<=g<a+18 or b<=g<b+18)
    for j in body(a)|body(b)|{-1}:
        r=a if j not in body(a) else b
        assert j not in body(r) and g not in body(r)
        assert adj[r]==set(range(4))|(body(r)-{r,r+7,r+14})
        for z in body(r)-{r}|{-1}:
            c=r+8 if r+1<=z<=r+7 else r+1
            leaf=set(range(c,c+7))
            assert not {j,z,r,g}&leaf
            assert adj[c+6]==set(range(7))|set(range(c+1,c+6))
            assert adj[g]&leaf==set(range(c+1,c+6))
            tests+=1
print("Verified pair choices and local replies",tests)
