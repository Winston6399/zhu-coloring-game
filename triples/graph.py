from pathlib import Path
from itertools import combinations, product
def gen(extra=False):
 e=set()
 def link(X,Y):
    for x,y in product(X,Y):
        assert x!=y
        e.add(tuple(sorted((x,y))))
 link(range(4),[6,7,8])
 link([4,5],[8])
 for a in range(11):
    r=64+a*7
    link(range(4),[r])
    link([6,7,8,r],range(r+1,r+7))
    for j in range(6):link([r+1+j],[r+1+(j+1)%6])
 w=9
 for length,guard,skip in [(3,4,2),(2,5,4)]:
    for section in (range(6),range(6,11)):
        for block in combinations(section,length):
            link([w],[0,1,2,3,guard])
            for a in block:link([w],[65+7*a+j for j in range(1,6) if j!=skip])
            w+=1
 assert w==64
 if extra:e.update(combinations([0,141,142,143,144],2))
 return ''.join(f'{a} {b}\n' for a,b in sorted(e))
if __name__=='__main__':
 for k in [141,145]:
    data=gen(k==145)
    assert data==Path(__file__).with_name(str(k)+'.edges').read_text()
    print(k,len(data.splitlines()))
