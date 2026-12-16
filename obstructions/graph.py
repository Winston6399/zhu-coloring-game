from pathlib import Path
G=[set() for i in range(99)]
def join(P,Q):
    for i in P:
        for j in Q:G[i].add(j);G[j].add(i)
join(range(4),range(6,9))
join(range(4,6),[8])
for i in range(9,99,15):
    join(range(4),[i])
    for j in [i+1,i+8]:
        join(range(j,j+6),[6,7,8,i])
        join([j+6],[*range(6),*range(j+1,j+6)])
        for r in range(6):join([j+r],[j+(r+1)%6])
E=[(x,y) for x in range(99) for y in sorted(G[x]) if x<y]
assert len(E)==530
assert E==[tuple(map(int,row.split())) for row in Path(__file__).with_name("99.edges").read_text().splitlines()]
print("99 vertices, 530 edges, exact edge-list match")
