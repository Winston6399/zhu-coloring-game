"""Optional certificate finder. Print records to stdout. Verification needs no solver."""
from itertools import combinations, combinations_with_replacement as C, permutations
from functools import lru_cache
import highspy as hs
import numpy as np

def sets(g,k):
    for ss in combinations([i for i in range(g.bit_length()) if (g>>i)&1],k):
        yield sum(1<<i for i in ss)
@lru_cache(None)
def states():
    return np.asarray([(255^d,q) for d in sets(255,4) for q in sets(d,2)],dtype=np.int32).T.copy()
@lru_cache(None)
def good():
    return np.asarray([sum(max(0,(q&c).bit_count()-1) for c in (15,240)) for q in range(256)],dtype=np.uint8)

def canonical(t):
    def rebuild(h):
        a,b=[sorted([(x>>i&1,y>>i&1,z>>i&1)for i in g],reverse=True) for x,y,z in [h] for g in [range(4),range(4,8)]]
        for v in (a+b,b+a):
            yield tuple(sum(r[i]<<j for j,r in enumerate(v)) for i in range(3))
    return min(c for h in permutations(t) for c in rebuild(h))


def smallcases():
    ans=set()
    for a,b in C(list(C(range(8),4)),2):
        t=a+b
        h=tuple(sum(((m>>j)&1)<<i for i,m in enumerate(t)) for j in range(3))
        if min(map(int.bit_count,h)) in (2,3) and max(map(int.bit_count,h))<=4:
            ans.add(canonical(h))
    return sorted(ans)

def tariff(s,p):
    if s&p:return 0
    if s.bit_count()==6:return 174
    z=255^s
    j=min((z&15).bit_count(),(z&240).bit_count())
    c=0 if not(p&15 and p&240) else 1
    w=[(52,0),(54,51),(26,0),(12,21),(42,18),(12,21)]
    return w[{3:0,4:2,5:4}[z.bit_count()]+j][c]
def data(t):
    I,P=states()
    keep=np.ones(len(I),dtype=bool)
    for a in t: keep&=((P&a)!=0)|(np.bitwise_count(I&a)<2)
    I=I[keep];P=P[keep]
    sp=good();S,=np.nonzero((sp>=2)&(np.bitwise_count(np.arange(256,dtype=np.int32))<=6))
    A=(P[:,None]&S[None,:]==0)&(sp[I[:,None]&S[None,:]]>=2)
    return list(map(tuple,zip(map(int,I),map(int,P)))),list(map(int,S)),A
def lp(A,score):
    nr,nc=A.shape
    h=hs.Highs();h.silent();h.setOptionValue('threads',1)
    h.addVars(nr,np.zeros(nr),np.ones(nr))
    h.changeColsCost(nr,np.arange(nr,dtype=np.int32),score)
    G=A.T.copy();ig=np.flatnonzero(G.ravel()).astype(np.int32)
    h.addRows(nc,np.full(nc,-hs.kHighsInf),np.ones(nc),len(ig),np.cumsum(np.r_[0,(G!=0).sum(axis=1)],dtype=np.int32),ig%nr,G.ravel()[ig].astype(float))
    h.setMaximize();h.run()
    return h.getObjectiveValue(),np.array(h.getSolution().col_value)
def try0(t,force=False):
    pats,S,A=data(t)
    pure=[p for p in sets(255,2) if all(p&m for m in t)]
    if force:
        B=np.asarray([[tariff(s,p)/174 for s in S] for p in pure])
        if len(B):A=np.vstack([A,B]);pats+=[(0,p)for p in pure]
    n,x=lp(A,np.ones(len(A)))
    return n,x,pats,S,A
def getcert(t):
    for force in [False,True]:
        n,x,pats,S,A=try0(t,force)
        if n<=12.0001:continue
        score=np.array([1 if i else 174 for i,p in pats],dtype=np.int64)
        costs=np.rint(A*score[:,None]).astype(np.int64)
        for d in (1,2,3,4,5,6,8,10,12,16,32,48,64,128,256,512,1024,2048,4096,8192,16384,32768):
            w=np.rint(d*x/score).astype(np.int64)
            total=int(score@w);cap=int((w@costs).max())
            if total>12*cap:
                out=[int(k)*65536+i*256+p for (i,p),k in zip(pats,w) if k]
                return (t,cap,total,out)
    raise AssertionError(t)
def key(t):return (t[0]*256+t[1])*256+t[2]

if __name__=='__main__':
    for h in smallcases():
        t,cap,total,terms=getcert(h)
        print(key(t),cap,*terms)
