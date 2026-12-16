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

# Read actual incidence from the edge list. Test every group mask, excluded
# group, and occupancy subset, independently of the Lean vector calculation.
from pathlib import Path
from itertools import combinations
adj=[set() for j in range(123)]
for row in Path("123.edges").read_text().splitlines():
    i,j=map(int,row.split())
    adj[i].add(j)
    adj[j].add(i)
roots=set(range(11,123,16))
bridges={i+15 for i in roots}
def body(i):return set(range(i,i+15))
def paths(i):return set(range(i+2,i+7))|set(range(i+9,i+14))
def subsets(S):
    for n in range(len(S)+1):
        for choice in combinations(S,n):
            yield set(choice)
blocks={}
for z in bridges:
    target={a for a in roots if adj[z]&body(a)}
    assert len(target)==4 and adj[z]==set(range(7)).union(*(paths(a) for a in target))
    blocks[z]=target
assert len({frozenset(b) for b in blocks.values()})==7
tests=0
for used in subsets(roots):
    if len(used)>5:continue
    fresh=roots-used
    for exclude in used|{-1}:
        eligible={j for j,v in blocks.items() if exclude not in v and len(v&fresh)>=2}
        for filled in subsets(bridges):
            if len(filled)+len(used)>5 or exclude!=-1 and len(filled)>=3:continue
            assert eligible-filled
            tests+=1
print("Verified satellite availability",tests)
tests=0
for j,groups in blocks.items():
    for a,b in combinations(groups,2):
        for response in body(a)|body(b)|{-1}:
            r=a if response not in body(a) else b
            assert adj[r]==set(range(4))|(body(r)-{r,r+7,r+14})
            for z in body(r)-{r}|{-1}:
                c=r+8 if r+1<=z<=r+7 else r+1
                leaf=set(range(c,c+7))
                assert not {j,response,r,z}&leaf
                assert adj[c+6]==set(range(7))|set(range(c+1,c+6))
                assert adj[j]&leaf==set(range(c+1,c+6))
                tests+=1
print("Verified choices and projected replies",tests)
