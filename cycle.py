"""Cycle family. Generator and independent adjacency predicate. No external imports."""
from pathlib import Path
from itertools import combinations,product
def build(k,n):
    labels=[]
    edges=set()
    def vertices(tag,m):
        ids=list(range(len(labels),len(labels)+m))
        labels.extend(f'{tag}.{j}' for j in range(m))
        return ids
    def add(x,y):
        e=tuple(sorted((x,y)))
        assert x!=y and e not in edges
        edges.add(e)
    def join(L,R):
        for i,j in product(L,R):add(i,j)
    U,A,B,b,e,K=(vertices(tag,m) for tag,m in zip('UABbeK',[4,k-3,k-3,1,1,k]))
    join(U,B+b)
    join(A,b)
    join(e,U if k==6 else B+b)
    join(e,K[:1])
    for x,y in combinations(K,2):add(x,y)
    for t in range(n):
        T=vertices('T'+str(t),3)
        join(U,T)
        for l in range(4):
            r=vertices(f'R{t}.{l}',6)
            s=vertices(f'S{t}.{l}',1)
            for i in range(6):add(r[i],r[(i+1)%6])
            join(r,B+b+[T[0],T[1+l//2]])
            join(s,U+A+r[1:])
    return labels,sorted(edges)
def audit(k,n,L,E):
    def adj(x,y):
        a,*s=x.split('.')
        b,*t=y.split('.')
        if a=='K':return b=='K' or b=='e' and s==['0']
        if a=='U':return b[0] in 'STBb' or b=='e' and k==6
        if a=='A':return b[0] in 'Sb'
        if a in ('B','b'):return b[0]=='R' or b=='e' and k==5
        if b[0]!='R' or a[1:]!=b[1:]:return False
        if a[0]=='T':return int(s[0]) in (0,1+int(t[0])//2)
        if a[0]=='S':return s[0]==t[0] and int(t[1])!=0
        return a==b and s[0]==t[0] and abs(int(s[1])-int(t[1])) in (1,5)
    assert E==[(u,v) for u,v in combinations(range(len(L)),2) if adj(L[u],L[v]) or adj(L[v],L[u])]
    assert len(set(L))==len(L)==3*k+31*n
    assert len(E)==4*(k-2)+(k-3)+(4 if k==6 else k-2)+1+k*(k-1)//2+n*(12+4*(6+6*k+5+k+1))
    seen={0}
    while True:
        points={i for pair in E if seen.intersection(pair) for i in pair}
        if points<=seen:break
        seen.update(points)
    assert len(seen)==len(L)
    print('checked',len(L),len(E))
def save(k,n,name):
    L,E=build(k,n)
    audit(k,n,L,E)
    Path(name+'.edges').write_text(''.join(f'{x} {y}\n' for x,y in E))
    Path(name+'.labels').write_text(''.join(x+'\n' for x in L))
if __name__=='__main__':
    save(6,7,'235')
    save(5,6,'candidate201')
