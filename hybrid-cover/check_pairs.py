"""No LP imports. Operates on sets, with orbit signatures from cell sizes."""
from itertools import combinations as C, product, combinations_with_replacement as pairs
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise SystemExit('assertions must remain enabled')
def sub(g,k):return set(map(frozenset,C(g,k)))
U=frozenset(range(8))
X=frozenset(range(4))
Y=U-X
def decode(t):
    assert 0<=t<256
    return frozenset(i for i in U if t//2**i%2)
blocks=list(map(decode,range(256)))
broad={(i,p) for i in sub(U,4) for p in sub(U-i,2)}
balanced={(i,p) for i,p in broad if len(i&X)==2}
assert (len(balanced),len(broad))==(216,420)
def direct(m,i,p):return m.isdisjoint(p) and len(m&i)>=2
def ordinary(s,i,p):return not s&p and all(any(len((s&i&g)-{x})>=2 for g in (X,Y)) for x in U)
def sig(a,b):
    def half(g,r,t):return tuple(Counter((i in r,i in t) for i in g)[k] for k in product([False,True],repeat=2))
    return min(tuple(sorted((half(X,r,t),half(Y,r,t)))) for r,t in ((a,b),(b,a)))
def read_tables(path):
    s=Path(path).read_text(encoding='utf-8-sig')
    def read(text):
        table={}
        for index,cap,d in re.findall(r'\((\d+),(\d+),0x([a-f0-9]+)\)',text):
            m,n=divmod(int(index),256)
            a,b=decode(m),decode(n)
            t=sig(a,b)
            assert t not in table
            table[t]=(a,b,int(cap),int(d,16))
        return table
    raw=s.split('def primary : List Cert := [')[1].split('def supplement : List Cert := [')
    more=s.split('def extraSingle : List Cert := [')[1].split(']')[0]
    return read(raw[0]),read(raw[1].split(']')[0]),read(more)
def check(path):
    # Every mask reduces to size 2..4. Every reduced signature is listed.
    short={s for s in blocks if 2<=len(s)<=4}
    for s in blocks:
        a=decode(3) if len(s)<2 else frozenset(sorted(s)[:4])
        assert a in short and all(direct(a,*q) for q in broad if direct(s,*q))
    expected={sig(m,n) for m,n in pairs(short,2)}
    pre,add,more=read_tables(path)
    assert set(pre)==expected and len(pre)==102 and len(add)==3 and set(add)<=expected
    ordinary_rows={q:{s:1 for s in blocks if ordinary(s,*q)} for q in broad}
    pure={}
    for p in sub(X,2)|sub(Y,2):
        rows={q for q in balanced if q[1]==p}
        assert len(rows)==6
        partial=set()
        fees={}
        for s in blocks:
            hits=frozenset(q for q in rows if s in ordinary_rows[q])
            if hits:fees[s]=3 if hits==rows else 1
            if hits!=rows:partial.add(hits)
        assert all(x|y!=rows for x,y in product(partial,repeat=2))
        pure[p]=fees,rows
    def verify(entry,states,threshold):
        a,b,cap,d=entry
        load=Counter()
        need=0;length=0
        while d:
            d,z=divmod(d,2**32)
            w,mask=divmod(z,65536)
            j,k=divmod(mask,256)
            i,p=decode(k),decode(j)
            assert w
            if i:
                assert (i,p) in states
                fees,ctx=ordinary_rows[i,p],{(i,p)}
                need+=w
            else:
                fees,ctx=pure[p]
                need+=3*w
            assert not any(direct(m,*q) for q in ctx for m in (a,b))
            for s,c in fees.items():load[s]+=w*c
            length+=1
        assert length<=200 and max(load.values())<=cap and need>threshold*cap
    for t in pre:
        verify(pre[t],balanced,14)
        verify(add.get(t,pre[t]),broad,15)
    print(len(expected),'orbit signatures verified, both lower certificates checked.')
    eq={sig(s,s) for s in short}
    assert len(eq)==7 and set(more)<=eq and len(more)==2
    for k in eq:
        verify(more.get(k,pre[k]),broad,21)
    print('One direct block, full layer, lower bound 22 verified.')
    mixed={q for q in balanced if q[1]&X and q[1]&Y}
    assert len(mixed)==144
    cap=0
    for s in blocks:
        points=2*sum(s in ordinary_rows[q] for q in mixed)
        for p,(fee,group) in pure.items():
            hits=sum(s in ordinary_rows[q] for q in group)
            points+=(9*fee.get(s,0)+hits+1)//2
        cap=max(cap,points)
    assert len(pure)==12 and cap==18 and 2*len(mixed)+17*len(pure)>27*cap
    assert all(any(len(s)==6 for s in ordinary_rows[q]) for q in broad)
    print('Zero direct blocks, rounding inequality and all-six witness checked.')
    def test(m,n,ss,expected):
        a,b=decode(m),decode(n)
        misses={q for q in broad if not (direct(a,*q) or direct(b,*q) or any(decode(s) in ordinary_rows[q] for s in ss))}
        print(m,n,len(ss),'misses (balanced, all):',len(balanced&misses),len(misses))
        assert len(ss)==len(set(ss)) and not balanced&misses and len(misses)==expected
    test(19,13,[203,126,246,167,222,245,107,103,190,171,252,249,250,199,238],27)
    test(35,21,[249,126,238,246,91,252,199,155,109,250,222,173,190,205,203],26)
    test(15,240,[255-2**i-2**j for i,j in product(X,Y)],0)
    test(15,15,[255-2**i-2**j for i,j in product(X,Y)]+[243,245,246,249,250,252],0)
    tri=[240,204,43]
    rem=[190,126,189,125,219,231,215,183,119,159,95]
    assert len(set(rem))==11
    assert all(any(direct(decode(m),*q) for m in tri) or
               any(decode(s) in ordinary_rows[q] for s in rem) for q in broad)
    print('Three direct blocks with eleven ordinary blocks cover all 420 patterns.')
if __name__=='__main__':check('HybridPair.lean')
