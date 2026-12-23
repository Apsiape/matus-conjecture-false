"""Exact checks in the real cyclotomic field.

Arithmetic: the ring Z[c], c = 2cos(2*pi/p), with integer coordinates in the power
basis 1, c, ..., c^(d-1) and reduction by the minimal polynomial of c.
For p = 5 the minimal polynomial is c^2 + c - 1; for p = 7 it is c^3 + c^2 - 2c - 1.
Weights are scaled by the integer 16 * p^6 so every cell weight is
(4 + c_{k1}) * (4 + c_{k2}) with c_m = 2cos(2*pi*m/p) (a Chebyshev polynomial in c).

Mode 'disjoint' (p = 5): builds all 4(5 + 2(p-1)) attributes and the full disjoint
premise list of the paper, tests each CI
statement A _|_ B | C by comparing P(a,b,c)P(c) with P(a,c)P(b,c) for every a,b
supported in the context c (absent cells included), and tests the target.
Mode 'logical' (p = 7): the logical instance on letters (no duplication), with
determinations tested as functional dependence on the support.
"""

from itertools import product
from collections import defaultdict

def minpoly(p):
    # coefficients of the monic minimal polynomial of 2cos(2pi/p), low degree first, without leading 1
    if p == 5: return [-1, 1]          # c^2 = 1 - c
    if p == 7: return [-1, -2, 1]      # c^3 = 1 + 2c - c^2
    raise ValueError

class Ring:
    def __init__(self, p):
        self.p = p
        self.m = minpoly(p)
        self.d = len(self.m)
    def red(self, poly):
        poly = list(poly)
        d = self.d
        while len(poly) > d:
            top = poly.pop()
            # c^k = c^(k-d) * c^d and c^d = -sum m_i c^i
            k = len(poly) - d
            for i, mi in enumerate(self.m):
                poly[k + i] -= top * mi
        poly += [0] * (d - len(poly))
        return tuple(poly)
    def mul(self, a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return self.red(out)
    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))
    def const(self, n):
        return tuple([n] + [0] * (self.d - 1))
    def cvec(self):
        return self.red([0, 1])
    def cheb(self, m):
        # 2cos(2 pi m/p) = P_m(c), P_0 = 2, P_1 = c, P_{k+1} = c P_k - P_{k-1}
        m %= self.p
        P = [self.const(2), self.cvec()]
        for k in range(1, m):
            P.append(tuple(x - y for x, y in zip(self.mul(self.cvec(), P[k]), P[k - 1])))
        return P[m]
def letters_of_copy(p):
    L = ['X', 'Y', 'Z', 'R', 'Q'] + ['D%d' % j for j in range(1, p)] + ['S%d' % j for j in range(1, p)]
    return L

def value(name, x, y, z, p):
    if name == 'X': return x
    if name == 'Y': return y
    if name == 'Z': return z
    if name == 'R': return (x + z) % p
    if name == 'Q': return (y + z) % p
    j = int(name[1:])
    if name[0] == 'D': return (x + j * y) % p
    if name[0] == 'S': return (x + j * y + z) % p
    raise ValueError

def logical_spec(p):
    """Return (independences, determinations, target) over letters 'i:NAME', from the text."""
    ind = []   # (list A, list B, list C)
    det = []   # (D, E, F) meaning D,E -> F
    for i in (1, 2):
        n = lambda s: '%d:%s' % (i, s)
        ind.append(([n('X')], [n('Y')], []))
        ind.append(([n('X'), n('Y')], [n('Z')], []))
        lats = [('X', 'Y', 'D1'), ('Y', 'Z', 'Q'), ('X', 'Z', 'R'),
                ('D1', 'Z', 'S1'), ('X', 'Q', 'S1'), ('R', 'Y', 'S1')]
        for j in range(2, p):
            lats.append(('D%d' % (j - 1), 'Q', 'S%d' % j))
            det.append((n('S%d' % (j - 1)), n('Y'), n('S%d' % j)))
            lats.append(('X', 'Y', 'D%d' % j))
            det.append((n('S%d' % j), n('Z'), n('D%d' % j)))
        det.append((n('D%d' % (p - 1)), n('Q'), n('R')))
        for (a, b, c) in lats:
            a, b, c = n(a), n(b), n(c)
            ind += [([a], [b], []), ([a], [c], []), ([b], [c], [])]
            det += [(a, b, c), (a, c, b), (b, c, a)]
    ind.append((['1:X', '2:X'], ['1:Y', '2:Y'], []))
    for j in range(1, (p - 1) // 2 + 1):
        if j != 2:
            ind.append((['1:D%d' % j], ['2:D%d' % j], []))
    target = (['1:D2'], ['2:D2'], [])
    return ind, det, target

def build_rows(p, ring):
    names = ['%d:%s' % (i, s) for i in (1, 2) for s in letters_of_copy(p)]
    w4 = {m: ring.add(ring.const(4), ring.cheb(m)) for m in range(p)}
    rows = []
    for x1, x2, y1, y2, z1, z2 in product(range(p), repeat=6):
        vals = [value(s, x1, y1, z1, p) for s in letters_of_copy(p)] + \
               [value(s, x2, y2, z2, p) for s in letters_of_copy(p)]
        wt = ring.mul(w4[(x1 - x2) % p], w4[(2 * (y1 - y2)) % p])
        rows.append((tuple(vals), wt))
    return names, rows

def ci_holds(rows, idx, A, B, C, ring):
    ia = [idx[a] for a in A]; ib = [idx[b] for b in B]; ic = [idx[c] for c in C]
    zero = ring.const(0)
    pabc = defaultdict(lambda: zero); pac = defaultdict(lambda: zero)
    pbc = defaultdict(lambda: zero); pc = defaultdict(lambda: zero)
    for v, w in rows:
        a = tuple(v[k] for k in ia); b = tuple(v[k] for k in ib); c = tuple(v[k] for k in ic)
        pabc[a, b, c] = ring.add(pabc[a, b, c], w)
        pac[a, c] = ring.add(pac[a, c], w)
        pbc[b, c] = ring.add(pbc[b, c], w)
        pc[c] = ring.add(pc[c], w)
    as_by_c = defaultdict(list); bs_by_c = defaultdict(list)
    for (a, c) in pac: as_by_c[c].append(a)
    for (b, c) in pbc: bs_by_c[c].append(b)
    for c in pc:
        for a in as_by_c[c]:
            for b in bs_by_c[c]:
                lhs = ring.mul(pabc.get((a, b, c), zero), pc[c])
                rhs = ring.mul(pac[a, c], pbc[b, c])
                if lhs != rhs:
                    return False
    return True

def fd_holds(rows, idx, D, E, F):
    seen = {}
    for v, w in rows:
        key = (v[idx[D]], v[idx[E]])
        if seen.setdefault(key, v[idx[F]]) != v[idx[F]]:
            return False
    return True

def main(mode):
    p = 5 if mode == 'disjoint' else 7
    ring = Ring(p)
    assert p ** 6 * 4096 < 900_000_000
    names, rows = build_rows(p, ring)
    total = ring.const(0)
    for v, w in rows: total = ring.add(total, w)
    assert total == ring.const(16 * p ** 6), total
    # Each factor 4 + 2 cos(theta) is at least 2.
    irr = sum(1 for v, w in rows if any(w[1:]))
    print('p', p, 'rows', len(rows), 'total weight', total, 'cells with irrational weight', irr)
    ind, det, target = logical_spec(p)
    if mode == 'logical':
        idx = {s: k for k, s in enumerate(names)}
        for (A, B, C) in ind:
            assert ci_holds(rows, idx, A, B, C, ring), (A, B, C)
        for (D, E, F) in det:
            assert fd_holds(rows, idx, D, E, F), (D, E, F)
        assert not ci_holds(rows, idx, *target, ring)
        print('logical instance p=%d: %d independences and %d determinations hold; target fails'
              % (p, len(ind), len(det)))
        return
    # disjoint translation: duplicate every letter into two attributes
    attrs = [s + '#0' for s in names] + [s + '#1' for s in names]
    idx = {a: k for k, a in enumerate(attrs)}
    rows2 = [(v + v, w) for v, w in rows]
    prem = []
    for s in names:
        rest = [a for a in attrs if a not in (s + '#0', s + '#1')]
        prem.append(([s + '#0'], rest, [s + '#1']))
        prem.append(([s + '#1'], rest, [s + '#0']))
    for (A, B, C) in ind:
        prem.append(([a + '#0' for a in A], [b + '#0' for b in B], [c + '#0' for c in C]))
    for (D, E, F) in det:
        prem.append(([F + '#0'], [F + '#1'], [D + '#0', E + '#0']))
    for (A, B, C) in prem:
        assert len(set(A + B + C)) == len(A + B + C), 'non-disjoint statement'
    tgt = ([target[0][0] + '#0'], [target[1][0] + '#0'], [])
    bad = [s for s in prem if not ci_holds(rows2, idx, *s, ring)]
    assert not bad, bad[:3]
    assert not ci_holds(rows2, idx, *tgt, ring)
    print('disjoint instance p=5: %d attributes, %d premises (all disjoint) hold; target fails'
          % (len(attrs), len(prem)))
    # the D2 output table and the D1 output table, as power-basis vectors / 16 p^6
    zero = ring.const(0)
    for j in (1, 2):
        t = defaultdict(lambda: zero)
        for v, w in rows:
            key = (v[idx['1:D%d#0' % j]], v[idx['2:D%d#0' % j]])
            t[key] = ring.add(t[key], w)
        diag = t[(0, 0)]
        assert diag == ring.const(10000 if j == 1 else 11250)
        print('output j=%d: cell (0,0) = %s / %d' % (j, diag, 16 * p ** 6))

if __name__ == '__main__':
    main('disjoint')
    main('logical')
