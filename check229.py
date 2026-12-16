"""Check the complete three-, four-, five- or seven-colour control policy. Standard Python, no solver.
Each row gives 6 counters, K sorted masks, an action and a zero-based rank.
"""
from pathlib import Path
import sys
if not __debug__:raise SystemExit("Assertions must be enabled")
K=int(sys.argv[1])
assert K in (3,4,5,7)
file=Path(__file__).with_name('c7-0.txt' if K==7 else f'exact{K}.txt')
book={}
for line in file.read_text().splitlines():
    *key,role,index=map(int,line.split())
    assert len(key)==K+6 and tuple(key) not in book and 0<=index<K
    book[tuple(key)]=(role,index)
visited=set()
stats=dict(finish=0,monochrome=0,edges=0,decisions=0,blocked_Bob=0,blocked_Alice=0,exits=0)
def visit(r,X,bob):
    u,a,d,h,t,g=r
    U,A,B,F,C,S=X
    palette=set(range(K))
    D=B|F
    legal=[palette-D-S,palette-F-S,palette-U-C,palette-U-A-C,palette-D,palette-A-U]
    if bob:
        stats['edges']+=1
        tags={c:sum(w for w,Z in zip((1,2,4,8,16,64),X) if c in Z) for c in palette}
        order=sorted(palette,key=tags.get)
        key=r+tuple(sorted(tags.values()))
        if key in visited:return
        visited.add(key)
    if any(r[j] and not legal[j] for j in (0,2,3)):
        stats['blocked_Bob' if bob else 'blocked_Alice']+=1
        return
    def move(j,c):
        assert c in legal[j]
        R=list(r)
        if j<4:
            assert R[j]>0
            R[j]-=1
        elif bob and j==4:
            assert t<7
            R[4]+=1
        elif bob:
            assert j==5 and t<=7 and t+g<4*max(1,t)
            R[5 if t else 4]+=1
        else:R[4]+=1
        visit(tuple(R),X[:j]+(X[j]|{c},)+X[j+1:],not bob)
    if not bob:
        visit((u,a,d,h,t+1,g),X,True) # pass, including all untracked moves
        for j in range(6):
            if (j<4 and r[j]==0) or (j==5 and U):continue
            for c in legal[j]:move(j,c)
    elif key in book:
        code,i=book[key]
        j={1:0,2:1,4:2,8:3,16:4,32:5}[code]
        c=order[i]
        if j==0:assert c in U
        if j==1 and U:assert c in U|A
        stats['decisions']+=1
        move(j,c)
    else:
        assert t<7
        if len(palette-D)<=1:
            stats['monochrome']+=1
            return
        for j in (2,3):
            if r[j] and len(legal[j])==1 and legal[j].isdisjoint(D):
                stats['finish']+=1
                return
        assert not h and len(F)==1 and not F&(C|U|A)
        assert 2<=len(palette-D)<=5
        # Existential certificate for the final two or three colours.
        for v in palette-D-A-U:
            reserve=(a or u) and v not in S
            if reserve and t+g>=4*max(1,t):continue
            if (max(t,1)+1 if reserve else t)>=7:continue
            keep=legal[0]-{v} if u else U
            pool=(palette-D) if not d else (U|C)-D
            if v in pool and keep<=pool-{v} and len(keep)<=min(2,len(palette-D)-1) and len(pool)>=min(3,len(palette-D)):
                stats['exits']+=1
                return
        raise ValueError(('unjustified exit',key))
visit((4,3,3,1,0,0),(set(),)*6,False)
assert stats['decisions']==len(book)
print(stats)
