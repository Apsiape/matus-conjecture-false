"""Check all 6^7 cells of a two-branch fragment, with and without triple terms.

There are no graph-square premises in this local example. The paths have
different transports by design. The separate replay.py checks the full graph.
All arithmetic uses integer numerators with one common denominator.
"""
from collections import Counter
from itertools import product

L, U, A, B, V, R, Z = range(7)
q, d = 6, 1024
states = range(q)
assert q**7 * 128 < 900_000_000
# Pair kernels are stored as d^degree times the density increment.
def kernel(shift=0, unit=None):
    return tuple(3*(-1)**(x+y) if ((x//2, y//2) == unit if unit is not None
                 else x//2 == (y//2+shift) % 3) else 0
                 for x,y in product(states,repeat=2))

eye = kernel()
x, y = kernel(unit=(0,1)), kernel(unit=(0,0))
pairs = {(L,U):(1,x), (U,A):(1,eye), (A,V):(1,eye), (U,B):(1,eye),
         (B,V):(1,kernel(1)), (V,R):(1,y), (R,Z):(1,y)}
tests = [(L,U,A), (L,A,V), (L,U,B), (L,V,R), (B,V,R), (B,R,Z), (L,B,Z)]
triples = {}
for i,j,k in tests:
    a,f = pairs[i,j]
    b,g = pairs[j,k]
    raw = [sum(f[q*s+t]*g[q*t+u] for t in states) for s,u in product(states,repeat=2)]
    assert all(n % q == 0 for n in raw)
    h = [n//q for n in raw]
    assert (i,k) not in pairs and a+b <= 5
    pairs[i,k] = (a+b,h)
    triples[i,j,k] = [d**(5-a-b)*(f[q*s+t]*g[q*t+u] - h[q*s+u])
                      for s,t,u in product(states,repeat=3)]
assert not any(pairs[L,R][1])
assert pairs[L,Z] == (5,list(y))
scaled = [(i,k,[n*d**(5-a) for n in f]) for (i,k),(a,f) in pairs.items()]

def check(correct):
    marg = [Counter() for _ in tests]
    lr, lz = Counter(), Counter()
    one = [Counter() for _ in range(7)]
    total, lo, hi = 0, 2*d**5, 0
    for v in product(states,repeat=7):
        n = d**5 + sum(f[q*v[i]+v[k]] for i,k,f in scaled)
        if correct:
            n += sum(g[q*q*v[i]+q*v[j]+v[k]] for (i,j,k),g in triples.items())
        lo,hi = min(lo,n),max(hi,n)
        total += n
        for i,s in enumerate(v):
            one[i][s] += n
        for m,(i,j,k) in zip(marg,tests):
            m[v[i],v[j],v[k]] += n
        lr[v[L],v[R]] += n
        lz[v[L],v[Z]] += n
    assert lo > 0 and total == q**7 * d**5
    assert all(set(m.values()) == {total//q} for m in one)
    assert set(lr.values()) == {total//q**2}
    assert lz[0,0] == q**5*(d**5+3)
    bad = []
    for t,m in zip(tests,marg):
        if any(m[s,b,u]*m[0,b,0] != m[s,b,0]*m[0,b,u]
               for s,b,u in product(states,repeat=3)):
            bad.append(t)
    assert len(bad) == (0 if correct else 6)
    print('triple terms',correct,'cells',q**7,'numerator range',lo,hi,
          'failed conditional premises',len(bad),'of',len(tests),'marginal premise true, target false')

if __name__ == '__main__':
    check(True)
    check(False)
