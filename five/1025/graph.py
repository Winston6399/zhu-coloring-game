from pathlib import Path
from itertools import combinations
def generate():
    V=set(range(1025))
    edge=set()
    def link(a,b):
        assert a!=b and {a,b}<=V
        edge.add((min(a,b),max(a,b)))
    for i in range(4):
        for j in (6,7,8):link(i,j)
    for i in (4,5):link(i,8)
    for g in range(8):
        offset=9+127*g
        for j in range(15):
            z=offset+j
            for u in range(4):link(z,u)
            dep=(j+1).bit_length()-1
            link(z,4+dep%2)
        for l in range(16):
            r=offset+15+l*7
            for u in range(4):link(r,u)
            for i in range(6):
                x=r+1+i
                link(x,r+1+(i+1)%6)
                for h in (r,6,7,8):link(h,x)
                for d in range(4):
                    if i not in (0,2+2*(d%2)):link(x,offset+2**d-1+(l>>(4-d)))
    assert len(edge)==7014
    return ''.join(f'{x} {y}\n' for x,y in sorted(edge))

if __name__=="__main__":
    assert __debug__ and generate()==Path(__file__).with_name('1025.edges').read_text()
    print('Order 1025 size 7014')
