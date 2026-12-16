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

# Check the new selection rule against even impossible Alice replies.
# It suffices to project replies outside the group to -1 and colours to
# {q,v,other}. The root was just used and is excluded from Alice's choices.
from pathlib import Path
adj=[set() for _ in range(179)]
for row in Path('179.edges').read_text().splitlines():
    i,j=map(int,row.split())
    adj[i].add(j)
    adj[j].add(i)
tests=0
for root in range(11,179,24):
    regions=[set(range(i,i+7)) for i in range(root+3,root+24,7)]
    private=[max(s) for s in regions]
    common={root+1,root+2}
    roles=set(range(root+1,root+24))|{-1}
    for j in roles:
        for d in (1,2,3):
            for q,v in [(1,1),(1,2)]:
                if q==v:
                    rem=next(i for i in range(3) if j not in regions[i])
                    assert j==-1 or j not in adj[private[rem]]-set(range(7))
                    tests+=1
                    continue
                first,last=(v,q) if d==q else (q,v)
                g=min(common-{j})
                assert d!=first and root not in adj[g]
                for z in roles-{g,j}|{-1}:
                    rem=next(i for i in range(3) if not {j,z}&regions[i])
                    sv=private[rem]
                    rim=sorted(regions[rem]-{sv})
                    assert not adj[sv]&{root,g,j,z}
                    assert (adj[sv]&set(rim))==(adj[g]&set(rim))==set(rim[1:])
                    assert first!=last
                    tests+=1
print("Shared-satellite response projections",tests)
