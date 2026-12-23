"""Square-lemma audit. Each of nine edges gets any partial bijection of 2 labels.
No 7**9 array. At most 7**6 row pairs. Each set has a hard limit of
50,000 encodings, on top of a 343**2 compatibility cap. Assuming 512
bytes per key/compatibility entry gives <120 MB, plus the interpreter.
"""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import comb, factorial

cap=50000
assert (cap*2+343**2)*512 < 900_000_000
# Code 0 denotes an unused image. Positions indexed by the input (right) slot.
edges=[e for e in product(range(3),repeat=2) if not (e[0]==e[1]!=0)]
assert len(edges)==7
def reverse(f):
    return tuple(f.index(v)+1 if v in f else 0 for v in (1,2))
def mult(x,y):
    return tuple(x[t-1] if t else 0 for t in y)
def capinsert(h,t):
    assert len(h)<cap
    h.add(t)

# A: directly test both orientations of every square. First group rows by
# right-endpoint products. Then test every pair of rows for the other orientation.
rows=list(product(edges,repeat=3))
groups=defaultdict(list)
for i,r in enumerate(rows):
    groups[tuple(mult(reverse(r[j]),r[k]) for j,k in combinations(range(3),2))].append(i)
direct=set()
counts=Counter()
for sides,idx in groups.items():
    rank=sum(v!=0 for v in sides[0])
    ok={}
    for i in idx:
        ok[i]={j for j in idx if len({mult(x,reverse(y)) for x,y in zip(rows[i],rows[j])})==1}
    for i in idx:
        for j in ok[i]:
            for k in ok[i]&ok[j]:
                capinsert(direct,(i,j,k))
                counts[rank]+=1

# B: generate from private matchings and coherent vertex frames, independently
# of the preceding square tests. Every triple of rows gets the same encoding.
index={r:i for i,r in enumerate(rows)}
def pack(wires):
    blocks=[[[0,0] for j in range(3)] for i in range(3)]
    for (i,a),(j,b) in wires:
        assert blocks[i][j][b]==0
        blocks[i][j][b]=a+1
    return tuple(index[tuple(map(tuple,row))] for row in blocks)
def matchings(left,right):
    for h in range(len(left)+1):
        for u in combinations(left,h):
            for v in permutations(right,h):
                yield list(zip(u,v))
def framed(bits):
    return [((i,bits[i]),(j,bits[3+j])) for i,j in product(range(3),repeat=2)]
slots=list(product(range(3),range(2)))
generated=set()
for wires in matchings(slots,slots):
    capinsert(generated,pack(wires))
for bits in product(range(2),repeat=6):
    common=framed(bits)
    free_left=[(i,1-bits[i]) for i in range(3)]
    free_right=[(j,1-bits[j+3]) for j in range(3)]
    for wires in matchings(free_left,free_right):
        capinsert(generated,pack(common+wires))
    if bits[0]==0:
        capinsert(generated,pack(common+framed(tuple(1-b for b in bits))))
assert direct==generated
def partial(n):
    return sum(comb(n,k)**2*factorial(k) for k in range(n+1))
assert counts=={0:partial(6),1:64*partial(3),2:32}
print('input assignments',7**9,'accepted',len(direct),'by common rank',dict(counts))
print('direct square tests and independent matching/frame construction agree exactly')
