"""Set-based replay of a five-colour second-player certificate. Standard library only."""
import sys
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import combinations
ROLES="UAEQbCXYZxyzR"
def mark(n):
    assert 0 <= n < 2**len(ROLES)
    return frozenset(r for i,r in enumerate(ROLES) if n//(2**i)%2)
def number(s):
    return sum(2**ROLES.index(r) for r in s)
def key(cnt,cs):
    return tuple(cnt),tuple(sorted(cs,key=number))
masks=(240,204,43)
neighbours={r:{i for i in range(8) if m>>i&1} for r,m in zip("XYZ",masks)}
assert all(len(m)==4 for m in neighbours.values())
assert all(len(a|b)>=6 for a,b in combinations(neighbours.values(),2))
assert not set.intersection(*neighbours.values())
avoid=dict(U="QbXYZR",A="bXYZ",E="bXYZ",Q="UC",b="UAEC",C="Qb",R="U",X="UAE",Y="UAE",Z="UAE")
def move(s,j,i):
    cnt,cs=s
    a=list(cnt); col=list(cs)
    if j in "UAEQb" and j:
        a[ROLES.index(j)]-=1
    elif not j or j[0] in "CR":
        a[5]+=1
    col[i]=col[i]|frozenset(j)
    return key(a,col)
def alice(s):
    cnt,cs=s
    yield move(s,"",0)
    for j in "UAEQbCXYZ":
        if j in "UAEQb" and not cnt[ROLES.index(j)]: continue
        if j in "XYZ" and any(j in c for c in cs): continue
        for i,c in enumerate(cs):
            if i and c==cs[i-1]: continue
            if not c.isdisjoint(avoid[j]): continue
            if j=="C":
                for p in (["xyz"] if "C" in c else ["xy","xz","yz"]):
                    yield move(s,"C"+p,i)
            else:
                yield move(s,j,i)
def blocked(s):
    cnt,cs=s
    return any(cnt[ROLES.index(j)] and all(not c.isdisjoint(avoid[j]) for c in cs) for j in "UQb")
def finish(s):
    if blocked(s): return "blocked"
    cnt,cs=s
    t=cnt[5]
    if t>=8: return None
    free=[i for i,c in enumerate(cs) if c.isdisjoint("Qb")]
    for j in "Qb":
        avail=[i for i,c in enumerate(cs) if c.isdisjoint(avoid[j])]
        if cnt[ROLES.index(j)] and len(avail)==1 and avail[0] in free: return "last"
    root=[i for i in free if "U" not in cs[i]]
    if len(free)<=2 and root: return "edge"
    for i in free:
        reach=set().union(*(neighbours[r] for r in "XYZ" if r in cs[i]))
        if len(reach)<=t: continue
        if len(free)==3: return "path"
        if len(free)==4 and "C" in cs[i] and set(root)-{i}: return "ring"
    return None
def bob(s,act):
    cnt,cs=s
    j,i=act
    assert 0<=i<5 and j in "QCXYZR" and cs[i].isdisjoint(avoid[j])
    if j=="Q": assert cnt[3]
    if j in "CR": assert cnt[5]<8
    if j in "XYZ":
        assert not any(j in c for c in cs) and j.lower() not in cs[i]
    return move(s,j,i)
def local():
    # positions 1..5 may take A,B. Position zero has an additional colour V.
    @lru_cache(None)
    def force(r,turn,budget):
        legal=[]
        for i,x in enumerate(r):
            if x!='-': continue
            options=set("AB" if i else "ABV")-{r[i-1],r[(i+1)%6]}
            if not options: return True
            legal.extend(r[:i]+a+r[i+1:] for a in options)
        if not legal or not budget: return False
        if turn: return any(force(u,False,budget-1) for u in legal)
        return all(force(u,True,budget-1) for u in legal+[r])
    for ring in ["------","V-----"]:
        print(ring,"depth",next(n for n in range(1,7) if force(ring,False,n)))
def run(file):
    table={}
    for line in Path(file).read_text(encoding="utf8").splitlines():
        if "win" in line: continue
        row=list(map(int,line.split()))
        assert len(row)==13 and row[6:11]==sorted(row[6:11])
        state=key(row[:6],[mark(x) for x in row[6:11]])
        assert state not in table
        j,=mark(row[11])
        table[state]=j,row[12]
    checked=set(); term=Counter(); edges=0
    def visit(state):
        nonlocal edges
        if state in checked: return
        checked.add(state)
        if state not in table:
            t=finish(state)
            assert t, state
            term[t]+=1
            return
        a=bob(state,table[state])
        if blocked(a): term["after"]+=1;return
        assert a[0][5]<8
        for r in alice(a):
            edges+=1
            visit(r)
    for r in alice(((4,1,1,2,1,0),(frozenset(),)*5)): visit(r)
    assert set(table)<=checked
    print("policy",len(table),"reachable Bob states",len(checked),"reply arcs",edges)
    print("exits",sorted(term.items()))
    print("actions",sorted(Counter(j for j,i in table.values()).items()))
if __name__=='__main__':
    assert __debug__
    local()
    run(sys.argv[1] if len(sys.argv)>1 else 'policy.txt')
