from pathlib import Path
from itertools import combinations

def generate():
    E=set()
    def link(a,b):
        for i in a:
            for j in b:
                assert i!=j
                E.add((min(i,j),max(i,j)))
    link(range(4),range(7,11))
    link(range(4,7),[10])
    for a in range(9):
        r=11+7*a
        link(range(4),[r])
        link([r,7,8,9,10],range(r+1,r+7))
        for i in range(6):link([r+1+i],[r+1+(i+1)%6])
    link(range(7),range(74,107))
    groups=set(range(9))
    pairs=list(combinations(range(4),2))+list(combinations(range(4,9),2))
    for z,f in enumerate(pairs,74):
        for i in f:link([z],range(13+7*i,18+7*i))
    excluded=[{i} for i in range(9)]+[{0,1},{2,3},{4,5},{6,7},{7,8}]
    for z,skip in enumerate(excluded,90):
        for i in groups-skip:link([z],range(13+7*i,18+7*i))
    return ''.join(f'{x} {y}\n' for x,y in sorted(E))

if __name__=='__main__':
    s=generate()
    assert Path(__file__).with_name('107.edges').read_text()==s
    print(107,len(s.splitlines()))
