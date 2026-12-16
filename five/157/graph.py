from pathlib import Path
from itertools import combinations
def generate():
    V=set(range(157))
    edge=set()
    def link(a,b):
        assert a!=b and {a,b}<=V
        edge.add((min(a,b),max(a,b)))
    for i in range(4):
        for j in (6,7,8):link(i,j)
    for i in (4,5):link(i,8)
    def sat(j,g,miss):
        for l in range(2):
            for i in range(6):
                if i not in (0,miss):
                    link(j,39+15*g+7*l+i)
    for j,(g,h) in enumerate(combinations(range(8),2),9):
        for u in range(5):link(u,j)
        sat(j,g,2)
        sat(j,h,2)
    for g in range(8):
        off=37+15*g
        for u in (0,1,2,3,5):link(u,off)
        sat(off,g,4)
        for l in range(2):
            r=off+1+l*7
            for u in range(4):link(r,u)
            for i in range(6):
                x=r+1+i
                link(x,r+1+(i+1)%6)
                for h in (r,6,7,8):link(h,x)
    assert len(edge)==1250
    return ''.join(f'{x} {y}\n' for x,y in sorted(edge))

if __name__=="__main__":
    assert __debug__ and generate()==Path(__file__).with_name('157.edges').read_text()
    print('Order 157 size 1250')
