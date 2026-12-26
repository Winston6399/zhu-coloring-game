"""Set-based replay of a five-colour second-player certificate. Standard library only."""
import sys
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import combinations
ROLES="UAEQbCXYZxyzRLs"
def mark(n):
    assert 0 <= n < 2**len(ROLES)
    return frozenset(r for i,r in enumerate(ROLES) if n//(2**i)%2)
def number(s):
    return sum(2**ROLES.index(r) for r in s)
def key(cnt,cs):
    return tuple(cnt),tuple(sorted(cs,key=number))
avoid=dict(U="QbXYZRs",A="bXYZs",E="bXYZ",Q="UC",b="UAEC",C="Qb",R="U",X="UAE",Y="UAE",Z="UAE",s="UAQLb")
def move(s,j,i):
    cnt,cs=s
    a=list(cnt); col=list(cs)
    if j in "UAEQb" and j:
        a[ROLES.index(j)]-=1
    elif not j or j[0] in "CRs":
        a[5]+=1
    if j=="Cxyz":a[6]=2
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
                    yield move(s,"C"+p+"L",i)
                if cnt[6] and "C" not in c:yield move(s,"Cxyz",i)
            else:
                yield move(s,j,i)
def blocked(s):
    cnt,cs=s
    return (cnt[5]<7 and sum(c.isdisjoint("Qbs") for c in cs)<=1) or any(cnt[ROLES.index(j)] and all(not c.isdisjoint(avoid[j]) for c in cs) for j in "UQb")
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
    avail=[i for i,c in enumerate(cs) if c.isdisjoint("Qbs")]
    if t<7 and len(avail)==2 and any("U" not in cs[i] for i in avail):return "edge"
    if len(free)==2 and root: return "edge"
    for i in free:
        v=cs[i]
        if cnt[6] and t<=4+int(cnt[6]==2) and {"s","C"}<=v and "E" not in v:
            if len(free)==3:return "T-path"
            if len(free)==4 and any(not cs[j].isdisjoint("RXYZs") for j in set(root)-{i}):return "T-ring"
        reach=6 if "X" in v and not v.isdisjoint("YZ") else 4 if not v.isdisjoint("XYZ") else 0
        if reach<=t:continue
        if len(free)==3: return "path"
        if len(free)==4 and "C" in cs[i] and set(root)-{i}: return "ring"
    return None
def bob(s,act):
    cnt,cs=s
    j,i=act
    assert 0<=i<5 and j in "QCXYZRs" and cs[i].isdisjoint(avoid[j])
    if j=="Q": assert cnt[3]
    if j=="s": assert cnt[6]==2 and cnt[5]<4
    if j in "CR": assert cnt[5]<8
    if j=="C":j="CL"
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
def run(file,on):
    table={}
    for line in Path(file).read_text(encoding="utf8").splitlines():
        assert line.strip()
        row=list(map(int,line.split()))
        assert len(row)==14 and row[7:12]==sorted(row[7:12])
        state=key(row[:7],[mark(x) for x in row[7:12]])
        assert state not in table
        j,=mark(row[12])-{"L"}
        assert row[12]==number("CL" if j=="C" else j)
        table[state]=j,row[13]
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
    for r in alice(((4,1,1,2,1,0,on),(frozenset(),)*5)): visit(r)
    assert set(table)<=checked
    print("policy",len(table),"reachable Bob states",len(checked),"reply arcs",edges)
    print("exits",sorted(term.items()))
    print("actions",sorted(Counter(j for j,i in table.values()).items()))
def resource():
    groups=set(range(8))
    for n in range(7):
        for d in combinations(groups,n):
            clean=groups-set(d)
            assert clean
            if n<=5:
                assert any((a<4)==(b<4) for a,b in combinations(clean,2))
            if n<4:
                assert all(clean.intersection(z) for z in combinations(groups,4))
            for a,b in combinations(d,2): assert clean<=groups-{a,b}
    for masks in [(240,15,15),(15,51,197),(15,51,195)]:
        H=[{i for i in groups if m>>i&1} for m in masks]
        assert min(map(len,H))>=4 and all(len(H[0]|h)>=6 for h in H[1:])
        for a in set.intersection(*H):
            available=groups-set.intersection(*H)
            assert len(available)>=4
            for j in available:assert all({a,j}&h for h in H)

if __name__=='__main__':
    assert __debug__
    resource()
    local()
    for i,keyname in enumerate(["policy","armed"]):
        print(keyname)
        run(sys.argv[i+1] if len(sys.argv)>i+1 else keyname+'.txt',i)
