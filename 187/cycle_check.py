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
