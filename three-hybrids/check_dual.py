"""Independent check of the unrestricted three-hybrid lower bound. Stdlib only."""
from itertools import combinations_with_replacement
from pathlib import Path
from functools import lru_cache
from coverage import U, X, Y, P, F, subsets, works, short, weight, signature
from collections import Counter
def points(v):
    assert 0<=v<256
    return frozenset(a for a in U if v&(1<<a))
def cases():
    # Eight possible membership words. A class has four words with repetitions.
    halves=list(combinations_with_replacement(range(8),4))
    ans=set()
    for a,b in combinations_with_replacement(halves,2):
        t=a+b
        h=tuple(frozenset(i for i in U if word&t[i]) for word in (1,2,4))
        if min(map(len,h)) in (2,3) and max(map(len,h))<=4:ans.add(signature(h))
    return ans
allS=[s for k in range(9) for s in subsets(U,k)]
@lru_cache(None)
def pay(p,i):
    if not i:
        return [(s,weight(p,s)) for s in short if not p&s]+[(U-p,174)]
    return [(s,1) for s in allS if not p&s and works(s&i)]
def read():
    got=set()
    types=Counter()
    entries=0
    for line in Path(__file__).with_name("dual.txt").read_text(encoding="ascii").splitlines():
        code,limit,*bills=map(int,line.split())
        assert 0<=code<1<<24 and limit>=0
        h=[points((code>>i)%256) for i in (16,8,0)]
        sig=signature(h)
        assert sig not in got
        got.add(sig)
        total=0
        fees=Counter()
        composite=False
        for t in bills:
            assert t>0
            entries+=1
            scale=t//65536
            i,p=points(t//256%256),points(t%256)
            assert scale>0 and p in P
            if i:
                assert i in F and not p&i
                assert all(p&s or len(s&i)<2 for s in h)
                total+=scale
            else:
                assert all(p&s for s in h)
                total+=174*scale
                composite=True
            for s,f in pay(p,i):fees[s]+=scale*f
        assert total>12*limit and max(fees.values())<=limit
        types[composite]+=1
    assert got==cases() and len(got)==1679
    print('mixed-size orbits',len(got),'tickets',entries,'using aggregated prices',types[True])
def boundary():
    # When all sizes are at least 4, at most 14 ordinary supports imply
    # either three four-sets, or two four-sets and a five-set.
    avoid={s:frozenset(p for p in P if p.isdisjoint(s)) for s in allS if len(s)>=4}
    assert all(len(v)<=6 if len(s)==4 else len(v)<=3 if len(s)==5 else len(v)<=1
               for s,v in avoid.items())
    count=0
    for z in subsets(U,5):
        for x,y in combinations_with_replacement(F,2):
            if len(avoid[x]|avoid[y]|avoid[z])<14:continue
            count+=1
            assert len(x|y)>=6 and len(x|z)>=6
            for a in x&y&z:
                assert any(a in h for h in subsets(z,4))
    H=list(map(points,[19,100,136]))
    S=list(map(points,[15,61,94,121,122,167,181,190,199,214,221,235,240]))
    assert sorted(map(len,H))==[2,3,3] and len(S)==13
    assert all(any(not p&h and len(i&h)>=2 for h in H) or
               any(not p&s and works(i&s) for s in S)
               for p in P for i in F if not p&i)
    print('4,4,5 triples within pair bound',count,'mixed 13-support witness passes')
def main():
    assert __debug__
    read()
    boundary()
    for m in allS:
        if len(m)<4:continue
        assert sum(not p&m for p in P)<=(6 if len(m)==4 else 3)
        for h in subsets(m,4):
            assert all(len(h&i)>=2 for p in P if not m&p for i in F if not p&i)
if __name__=='__main__':main()
