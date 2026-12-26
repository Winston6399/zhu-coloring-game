"""Standalone set checker. No import from the search, LP or Lean generator."""
if not __debug__:raise SystemExit('assertions must remain enabled')
from itertools import combinations as C, product
from pathlib import Path
from fractions import Fraction
import json
from collections import defaultdict
U=frozenset(range(8))
X=frozenset(range(4))
Y=U-X
def choose(g,k):return list(map(frozenset,C(g,k)))
def block(t):return frozenset(x for x in U if (t//2**x)%2)
blocks=[block(i) for i in range(256)]
conf=[(x|y,p) for x,y in product(choose(X,2),choose(Y,2)) for p in choose(U-x-y,2)]
assert len(set(conf))==len(conf)==216
def regular(s,i,p):
    if s&p:return False
    return all(any(len((s&i&g)-{x})>=2 for g in (X,Y)) for x in U)
def hybrid(m,i,p):return not m&p and len(m&i)>=2
def check():
    pure=choose(X,2)+choose(Y,2)
    paid=defaultdict(dict)
    for i,p in conf:
        for s in blocks:
            if regular(s,i,p):paid[i,p][s]=1
    for p in pure:
        I=[i for i,q in conf if q==p]
        assert len(I)==6
        partial=[]
        for s in blocks:
            c=frozenset(i for i in I if s in paid[i,p])
            if c:paid[frozenset(),p][s]=3 if len(c)==6 else 1
            if len(c)<6:partial.append(c)
        assert all(len(c|d)<6 for c,d in product(set(partial),repeat=2))
    table=json.loads(Path('dual.json').read_text())
    mins={}
    for m in blocks:
        x,y=sorted((X,Y),key=lambda g:-len(g&m))
        kind=5*len(x&m)+len(y&m)
        scale,prices=table[str(kind)]
        cells=(m&x,x-m,m&y,y-m)
        assert scale>0 and all(type(v)==int and v>0 for v in prices.values())
        load={s:0 for s in blocks}
        required=0
        for (i,p),fee in paid.items():
            idx=sum(5**j*len(g&z) for j,(z,g) in enumerate(product([i,p],cells)))
            v=prices.get(str(idx),0)
            if v==0:continue
            if i:assert not hybrid(m,i,p)
            else:assert all(not hybrid(m,a,p) for a,b in conf if p==b)
            required+=(1 if i else 3)*v
            for s,cost in fee.items():load[s]+=cost*v
        assert max(load.values())<=scale and required>20*scale
        val=Fraction(required,scale)
        assert val==mins.setdefault(kind,val)
    print('All 256 hybrid masks and 65536 pairs of masks passed.')
    print('lower certificates',', '.join(f'{k//5}+{k%5}={v}' for k,v in sorted(mins.items())))
    ss=[250,199,249,103,238,61,173,107,109,245,167,157,252,190,126,222,93,171,205,203,246]
    assert len(set(ss))==len(ss)==21
    assert all(hybrid(block(19),i,p) or any(regular(block(s),i,p) for s in ss) for i,p in conf)
    print('21 ordinary supports plus M=19 cover all 216 patterns.')
    print('max capacities',max(sum(s in paid[c] for c in conf) for s in blocks),max(sum(hybrid(m,*c) for c in conf) for m in blocks))
if __name__=='__main__':check()
