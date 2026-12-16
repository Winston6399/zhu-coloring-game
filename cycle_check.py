"""Independent, direct checks of local statements with labelled colours."""
from itertools import product
from functools import lru_cache
def leaf():
    # 0,1,2 = alpha,beta,v. The satellite has just played v at positions 1..5.
    @lru_cache(None)
    def solve(r,exterior,bob):
        if -1 not in r:return False
        moves=[]
        for j,c in enumerate(r):
            if c!=-1:continue
            allowed=set(range(2 if j else 3))-{r[j-1],r[(j+1)%6]}
            if not allowed:return True
            for a in allowed:moves.append(r[:j]+(a,)+r[j+1:])
        if exterior and solve(r,exterior-1,not bob)==bob:return bob
        return any(solve(w,exterior,not bob) for w in moves) if bob else all(solve(w,exterior,not bob) for w in moves)
    # All possible exterior counts on the 235 graph. Iteration keeps recursion shallow.
    for n in range(229):
        assert solve((-1,)*6,n,False)
    print('post-satellite wins for every exterior count 0..228',solve.cache_info())
def safe_after_pair():
    # 0,1 are protected. 2..4 represent arbitrary other available colours.
    tested=0
    for tail in product(range(-1,5),repeat=4):
        r=(0,tail[0],tail[1],1,tail[2],tail[3])
        if any(r[j]==r[j-1]!=-1 for j in range(6)):continue
        for i,x in enumerate(r):
            if x==-1:assert i%2 not in (r[i-1],r[(i+1)%6])
        tested+=1
    print('legal partial extensions of antipodal pair',tested)
if __name__=='__main__':
    leaf()
    safe_after_pair()
