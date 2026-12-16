from pathlib import Path
from itertools import combinations
def generate():
    pairs=set()
    def join(a,b):
        for x in a:
            for y in b:
                assert x!=y
                pairs.add((min(x,y),max(x,y)))
    join(range(4),range(7,11))
    join(range(4,7),[10])
    def root(a):return 11+18*a
    for a in range(7):
        r=root(a)
        join(range(4),[r])
        for c in (r+1,r+8):
            join(range(7),[c+6])
            join([r,7,8,9,10],range(c,c+6))
            join([c+6],range(c+1,c+6))
            for j in range(6):join([c+j],[c+(j+1)%6])
    for a,b in combinations(range(7),2):
        if b-a>3:a,b=b,a
        bridge=root(a)+14+(b-a)%7
        join(range(7),[bridge])
        for g in [a,b]:
            for c in [root(g)+1,root(g)+8]:join([bridge],range(c+1,c+6))
    return ''.join(f'{x} {y}\n' for x,y in sorted(pairs))
if __name__=='__main__':
    s=generate()
    assert Path(__file__).with_name('137.edges').read_text()==s
    print(137,len(s.splitlines()))
