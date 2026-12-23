"""Functional dependencies and independence atoms.

Relational semantics (Hannula-Kontinen-Link pp. 10-11): U -> V iff equal U-values force
equal V-values; U _|_ V (unary, disjoint) iff the projection on (U,V) is the product of
the projections on U and on V.  Premises: X_|_Y, XY->W, W->X, W->Y, W_|_Z; L(X,Y,A_s),
L(Y,Z,B_s), L(X,Z,C_s) for every symbol; the WHOLE triple L(A_s,B_t,C_u) for t*s=u.
Target A_e -> A_w.

Witnesses:
 (1) the text's: V = F_2^(Q) with Q acting by left translation of coordinates (regular),
     rows V^3, W=(x,y), A_s = y - P_s x, B_s = z - P_s y, C_s = z - P_s x;
 (2) a nonabelian variant: Omega = H = S3 acting on
     itself regularly, Q = S3 acting by conjugation automorphisms phi_g,
     A_s(x,y) = y phi_s(x)^-1, B_s(y,z) = z phi_s(y)^-1, C_s(x,z) = z phi_s(x)^-1, rows H^3.
     The text's 'relation -> group' extraction is then replayed literally on (2):
     the label sets of A_s, B_s, C_s are read off as sets of bijections, identified via one
     member of A_e and one of B_e, and the coset / normalizer structure in Proposition 12.4 is
     tested; and the target is shown to fail exactly when phi_w != id.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product, permutations
from array import array
from reduction_common import equation_system, evaluate, Fq, perm_mul, perm_inv

def premises(symbols, eqs):
    fds, ias = [], []
    def L(U, V, W):
        ias.extend([(U, V), (U, W), (V, W)])
        fds.extend([((U, V), W), ((U, W), V), ((V, W), U)])
    ias.append(('X', 'Y')); fds += [(('X', 'Y'), 'W'), (('W',), 'X'), (('W',), 'Y')]; ias.append(('W', 'Z'))
    for s in symbols:
        L('X', 'Y', 'A:' + s); L('Y', 'Z', 'B:' + s); L('X', 'Z', 'C:' + s)
    for t, s, u in eqs:
        L('A:' + s, 'B:' + t, 'C:' + u)
    return fds, ias

def fd_ok(cols, lhs, rhs):
    seen = {}
    for key, v in zip(zip(*[cols[a] for a in lhs]), cols[rhs]):
        if seen.setdefault(key, v) != v: return False
    return True

def ia_ok(cols, U, V):
    pairs = set(zip(cols[U], cols[V]))
    return len(pairs) == len(set(cols[U])) * len(set(cols[V]))

def check(cols, symbols, eqs, label):
    fds, ias = premises(symbols, eqs)
    bad = [f for f in fds if not fd_ok(cols, *f)] + [i for i in ias if not ia_ok(cols, *i)]
    tgt = fd_ok(cols, ('A:e',), 'A:w')
    print('%-46s rows %6d  FDs %3d (lhs<=2)  unary IAs %3d  failing %d  target A_e->A_w holds: %s'
          % (label, len(cols['X']), len(fds), len(ias), len(bad), tgt), flush=True)
    return bad, tgt

def witness_regular(symbols, val, order):
    m = len(order)
    F = Fq(2, m)
    # left translation on coordinates indexed by the group elements in 'order'
    pos = {g: i for i, g in enumerate(order)}
    act = {s: tuple(pos[perm_mul(val[s], h)] for h in order) for s in symbols}
    cols = {k: array('H') for k in ['X', 'Y', 'Z', 'W'] + ['%s:%s' % (L, s) for s in symbols for L in 'ABC']}
    N = F.size
    assert N**3 * (2 * len(cols) + 512) < 900_000_000 and N*N < 65536
    for x, y, z in product(range(N), repeat=3):
        vx, vy, vz = F.vecs[x], F.vecs[y], F.vecs[z]
        cols['X'].append(x); cols['Y'].append(y); cols['Z'].append(z); cols['W'].append(x * N + y)
        for s in symbols:
            g = act[s]
            cols['A:' + s].append(F.enc(F.sub(vy, F.act(g, vx))))
            cols['B:' + s].append(F.enc(F.sub(vz, F.act(g, vy))))
            cols['C:' + s].append(F.enc(F.sub(vz, F.act(g, vx))))
    return cols

def witness_nonabelian(symbols, val):
    H = sorted(permutations(range(3)))
    idx = {h: i for i, h in enumerate(H)}
    phi = {s: (lambda g: (lambda h: perm_mul(perm_mul(g, h), perm_inv(g))))(val[s]) for s in symbols}
    cols = {k: [] for k in ['X', 'Y', 'Z', 'W'] + ['%s:%s' % (L, s) for s in symbols for L in 'ABC']}
    for x, y, z in product(H, repeat=3):
        cols['X'].append(idx[x]); cols['Y'].append(idx[y]); cols['Z'].append(idx[z])
        cols['W'].append(idx[x] * 6 + idx[y])
        for s in symbols:
            f = phi[s]
            cols['A:' + s].append(idx[perm_mul(y, perm_inv(f(x)))])
            cols['B:' + s].append(idx[perm_mul(z, perm_inv(f(y)))])
            cols['C:' + s].append(idx[perm_mul(z, perm_inv(f(x)))])
    return cols

def extraction(cols, symbols, eqs):
    """Replay 'From a relation to a group' on a finite relation."""
    def maps(L, U, V):
        out = {}
        for u, v, lab in zip(cols[U], cols[V], cols[L]):
            out.setdefault(lab, {})[u] = v
        n = len(set(cols[U]))
        res = set()
        for lab, d in out.items():
            assert len(d) == n and len(set(d.values())) == n      # graph of a bijection
            res.add(tuple(d[i] for i in range(n)))
        return res
    A = {s: maps('A:' + s, 'X', 'Y') for s in symbols}
    B = {s: maps('B:' + s, 'Y', 'Z') for s in symbols}
    Cm = {s: maps('C:' + s, 'X', 'Z') for s in symbols}
    comp = lambda b, a: tuple(b[a[i]] for i in range(len(a)))
    for t, s, u in eqs:       # (21): b A_s = C_u = B_t a for every b, a
        for b in B[t]: assert {comp(b, a) for a in A[s]} == Cm[u]
        for a in A[s]: assert {comp(b, a) for b in B[t]} == Cm[u]
    alpha = next(iter(A['e'])); beta = next(iter(B['e']))
    ai, bi = perm_inv(alpha), perm_inv(beta)
    # identify Y with X via alpha^-1 and Z with Y via beta^-1
    relA = {s: {comp(ai, a) for a in A[s]} for s in symbols}
    relB = {s: {comp(ai, comp(bi, comp(b, alpha))) for b in B[s]} for s in symbols}
    relC = {s: {comp(ai, comp(bi, c)) for c in Cm[s]} for s in symbols}
    Hs = relA['e']
    assert Hs == relB['e'] == relC['e']
    one = tuple(range(len(alpha)))
    assert one in Hs and all(perm_mul(g, h) in Hs for g in Hs for h in Hs)
    for s in symbols:
        assert relA[s] == relB[s] == relC[s]
        for g in relA[s]:
            assert {perm_mul(g, h) for h in Hs} == relA[s] == {perm_mul(h, g) for h in Hs}
    cosets = {s: frozenset(relA[s]) for s in symbols}
    nontriv = sorted(s for s in symbols if cosets[s] != cosets['e'])
    return len(Hs), len(set(cosets.values())), cosets['w'] == cosets['e'], nontriv

if __name__ == '__main__':
    gens = ['a', 'b']; rels = [['a', 'a'], ['b', 'b'], ['a', 'b'] * 3]
    imgs = {'a': (1, 0, 2), 'b': (0, 2, 1)}
    order = sorted(permutations(range(3)))
    for wname, word in [('ab', ['a', 'b']), ('(ab)^3 (trivial)', ['a', 'b'] * 3),
                        ('b~a~ba', ['b~', 'a~', 'b', 'a'])]:
        symbols, eqs, _ = equation_system(gens, rels, word)
        val = evaluate(symbols, eqs, gens, imgs, rels, word)
        survives = val['w'] != (0, 1, 2)
        cols = witness_nonabelian(symbols, val)
        bad, tgt = check(cols, symbols, eqs, 'S3, w=%s, nonabelian H=S3 witness' % wname)
        assert not bad and tgt == (not survives)
        h, k, triv, _ = extraction(cols, symbols, eqs)
        print('   extraction: |H| = %d, %d distinct cosets among symbols, F_w = H: %s (word survives: %s)'
              % (h, k, triv, survives))
        assert triv == (not survives)
        if survives:
            cols = witness_regular(symbols, val, order)
            bad, tgt = check(cols, symbols, eqs, 'S3, w=%s, text witness V=F_2^S3 (regular)' % wname)
            assert not bad and not tgt
    # mutation control: break one Latin column and confirm the checker notices
    symbols, eqs, _ = equation_system(gens, rels, ['a', 'b'])
    val = evaluate(symbols, eqs, gens, imgs, rels, ['a', 'b'])
    cols = witness_nonabelian(symbols, val)
    cols['C:w'] = list(cols['C:w']); cols['C:w'][0] = (cols['C:w'][0] + 1) % 6
    bad, _ = check(cols, symbols, eqs, 'mutation control (one cell of C_w changed)')
    assert len(bad) == 12
