"""Generate the rule for a given finite complex and a based edge loop.

The input 'faces' lists the nonempty faces (iterables of hashable vertices).
The loop lists face indices, including the repeated base index at the end.
Return the layer of each name, the premises, the target and the two paths.
An atom (i,k,j) means i independent of k given j; None means no conditioning.
"""
from itertools import combinations, product
from collections import Counter

def rule(faces, loop, moving=True, conditional=False):
    faces = [frozenset(x) for x in faces]
    assert faces and len(set(faces)) == len(faces) and all(faces)
    available = set(faces)
    assert all(f - {x} in available for f in faces if len(f)>1 for x in f)
    assert loop and loop[0] == loop[-1]
    loop = list(loop) + [loop[0]] * max(0,3-len(loop))
    m, f = len(loop)-1, len(faces)
    assert all(0 <= a < f for a in loop)
    adj = lambda a,b: faces[a] <= faces[b] or faces[b] <= faces[a]
    assert all(adj(a,b) for a,b in zip(loop,loop[1:]))
    count = 6*f*(m+1)
    if count*2048 > 900_000_000:
        raise MemoryError("too many graph vertices for this replay")
    degree = [sum(adj(a,b) for b in range(f)) for a in range(f)]
    triples = 0
    for t in range(m+1):
        for d in degree:
            k = (6 if t in (0,m) else 9)*d
            triples += 6*k*(k-1)//2
    if (triples+8*m+20)*768+count*2048 > 900_000_000:
        raise MemoryError("too many triples for this replay")
    # Each graph name is (layer, side, type, copy).
    level = {v:v[0] for v in product(range(m+1),range(2),range(f),range(3))}
    premises = []
    for v in level:
        t,side,a,_ = v
        neighbors = [(h,1-side,b,c) for h in range(max(0,t-1), min(m,t+1)+1)
                     for b in range(f) if adj(a,b) for c in range(3)]
        premises.extend((i,k,v) for i,k in combinations(neighbors,2))
    assert len(premises) == triples
    u = (0,0,loop[0],0)
    A,B = [u],[u]
    for t in range(1,m+1):
        a,b = loop[t-1:t+1]
        larger = a if faces[b] <= faces[a] else b
        A.extend([(t-1,1,loop[0],0),(t,0,loop[0],0)])
        B.extend([(t-1,1,larger,1),(t,0,b,int(t<m))])
    assert len(set(A+B)) == 4*m
    def start(h):
        return 'L'+str(h) if moving else 'L'
    level[start(0)] = 0
    for h in range(1,2*m+1):
        L = start(h)
        if moving:
            level[L] = h//2
            for old in dict.fromkeys((A[h-1],B[h-1])):
                premises.append((L,old,start(h-1)))
        premises.append((L,A[h],A[h-1]))
        if h < 2*m:
            premises.append((L,B[h],B[h-1]))
    b,v = B[-2:]
    level['R'] = level['Z'] = m
    premises.extend([(L,'R',v),(b,'R',v),(b,'Z','R'),(L,'Z',b)])
    if conditional:
        level.update(D=m,E=m,J=m)
        premises.extend([(L,'R','D'),(L,'D','E'),(L,'E','R'),(L,'J','Z')])
    else:
        premises.append((L,'R',None))
    return level, premises, (L,'Z','J' if conditional else None), A, B

def check(faces, loop, moving, conditional):
    levels, premises, target, A, B = rule(faces,loop,moving,conditional)
    seen = set()
    occ = Counter()
    for i,k,j in premises:
        key = frozenset([i,k] if j is None else [i,k,j])
        assert key not in seen and len(key)==2+(j is not None)
        seen.add(key)
        occ.update(key)
        if moving:
            layers = [levels[u] for u in key]
            assert max(layers)-min(layers)<=2
    assert (frozenset(target) in seen) == conditional
    assert set(levels) == set(occ)
    assert A[0]==B[0] and A[-1]==B[-1]
    return len(levels),len(premises),max(occ.values())

if __name__=='__main__':
    circle = [(0,),(0,1),(1,),(1,2),(2,),(2,0)]
    loop = [0,1,2,3,4,5,0]
    for moving,conditional,expected in [(False,False,(255,74224)),(True,True,(270,74250))]:
        result = check(circle,loop,moving,conditional)
        assert result[:2] == expected
        print('circle, moving',moving,'conditional only',conditional,
              'names, all premises, max occurrences in premises',result)
    for loop in [[0],[0,0],[0,1,0],[0,1,2,1,0]]:
        for moving,conditional in product([False,True],repeat=2):
            check([(0,),(0,1),(1,)],loop,moving,conditional)
    print('16 padded or backtracking variants passed')
