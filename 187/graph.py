from pathlib import Path
def generate():
    pairs=set()
    def join(a,b):
        for x in a:
            for y in b:
                assert x!=y
                pairs.add((min(x,y),max(x,y)))
    join(range(4),range(7,12))
    join(range(4,7),[10])
    for a in range(12,187,25):
        join(range(4),[a])
        join(range(7),range(a+1,a+4))
        for i in range(3):
            c=a+4+7*i
            join(range(7),[c+6])
            join([a,7,8,9,10],range(c,c+6))
            join([c+6]+[a+1+j for j in range(3) if j!=i],range(c+1,c+6))
            for j in range(6):join([c+j],[c+(j+1)%6])
    return ''.join(f'{x} {y}\n' for x,y in sorted(pairs))
if __name__=='__main__':
    s=generate()
    assert Path(__file__).with_name('187.edges').read_text()==s
    print(187,len(s.splitlines()))
