"""Independent finite-state checks. Named positions use arithmetic modulo six."""
from functools import cache
from itertools import combinations_with_replacement
if not __debug__:raise SystemExit("Enable assertions")
I=range(6)
def paired(m):
    return all(not (m>>i&1) or any(m>>((i+j)%6)&1 for j in (2,3,4)) for i in I)
# Fresh wildcard moves are always available to Bob. Base moves only for Alice.
# In a static game, every player gets the specified lists.
@cache
def alice(r,bob,masks):
    if all(r):return True
    if masks is None and bob and not alice(r,False,None):return False
    if masks is None:offers=(63,63,63) if bob else (63,63)
    else:offers=(63,63)+masks
    anymove=False
    for i,c in enumerate(r):
        if c:continue
        for x,m in enumerate(offers,1):
            if not m>>i&1:continue
            if not (masks is None and x==3) and x in (r[i-1],r[(i+1)%6]):continue
            anymove=True
            t=r[:i]+(x,)+r[i+1:]
            if alice(t,not bob,masks)!=bob:return not bob
    return anymove and bob

empty=(0,)*6
good=[m for m in range(64) if paired(m)]
assert len(good)==46
for m in range(64):
    assert alice(empty,True,(m,))==paired(m)
    alice.cache_clear()
cases=0
for i in I:
    for x in (1,2,3):
        for j in I:
            if (x<3 and (j-i)%6!=3) or (x==3 and (j-i)%6 not in (2,3,4)):continue
            r=[0]*6
            r[i]=x
            r[j]=x if x==3 else 3-x
            assert alice(tuple(r),True,None)
            cases+=1
assert cases==30
print('Single supports',64,'paired',len(good),'two-move positions',cases,flush=True)
for u,v in combinations_with_replacement(good,2):
    assert alice(empty,True,(u,v))
    alice.cache_clear()
print('Two-support sample verified',len(good)*(len(good)+1)//2)
# Adding a third universal colour can mask a singleton trap.
assert alice(empty,True,(1,63)) and not alice(empty,True,(1,))
print('Fixed-list nonconverse checked')
# Separate test for the cycle-length argument and the C4 case.
for n in range(7,301):
    for j in range(1,n):
        cand=[(m,k) for m,k in [(1,2),(n-1,n-2)] if (j-k)%n not in [0,1,n-1]]
        assert cand
        m,k=cand[0]
        assert {0,k}=={(m+1)%n,(m-1)%n}
for c in [1,2,3]:
    d=2 if c==2 else 1
    assert 3-d not in [c,d]
assert not any(all(((s>>i)^(s>>((i+1)%n)))&1 for i in range(n))
               for n in [3,5] for s in range(1<<n))
print('Small cases and threat choices up to length 300 verified')
