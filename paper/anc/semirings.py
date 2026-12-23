"""Disjoint conditional independence over semirings.

For each case, compile the instance, build a witness
from a finite group Q in which the word survives, over V = F_q^m with Q permuting
coordinates faithfully (q = 2 as in the text, and q = 3 as a variant with a three-valued T),
all weights 1, and test every premise and the target with integer counts:
  A _|_ B | C  iff  r(a,b,c) r(c) = r(a,c) r(b,c) for all a, b supported in context c.
Also checks: every statement is disjoint, max arity 4 and at most 2 conditioning
attributes, and the path decomposition described at the end of the semiring proof (fixed bag plus
consecutive word-prefix symbols) for words of growing length.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
from collections import Counter, defaultdict
from reduction_common import equation_system, evaluate, Fq, perm_mul

def compile_instance(symbols, eqs):
    prem = []
    att = lambda L, i: '%s#%d' % (L, i)
    def M(D, L):
        prem.append(([att(D, 0)], list(L), [att(D, 1)]))
        prem.append(([att(D, 1)], list(L), [att(D, 0)]))
    def prod2(D, E):
        prem.append(([att(D, 0)], [att(E, 0)], []))
    def det(D, E, F):
        prem.append(([att(F, 0)], [att(F, 1)], [att(D, 0), att(E, 0)]))
        M(D, [att(E, 0), att(F, 0)])
        M(E, [att(D, 0), att(F, 0)])
    prod2('X', 'Y'); prem.append(([att('X', 0), att('Y', 0)], [att('Z', 0)], []))
    for s in symbols:
        for (P, U, W) in (('A', 'X', 'Y'), ('B', 'Y', 'Z'), ('C', 'X', 'Z')):
            L = '%s:%s' % (P, s)
            prod2(U, W); prod2(U, L); prod2(W, L)
            det(U, W, L); det(U, L, W); det(W, L, U)
    for t, s, u in eqs:
        det('A:' + s, 'B:' + t, 'C:' + u)
    M('A:w', ['T'])
    prem.append(([att('A:e', 0)], ['T'], []))
    target = ([att('A:w', 0)], ['T'], [])
    return prem, target

def ci_counts(cols, A, B, C):
    ka = list(zip(*[cols[a] for a in A])); kb = list(zip(*[cols[b] for b in B]))
    kc = list(zip(*[cols[c] for c in C])) if C else [()] * len(ka)
    abc = Counter(zip(ka, kb, kc)); ac = Counter(zip(ka, kc)); bc = Counter(zip(kb, kc)); c_ = Counter(kc)
    as_by = defaultdict(list); bs_by = defaultdict(list)
    for (a, c) in ac: as_by[c].append(a)
    for (b, c) in bc: bs_by[c].append(b)
    for c in c_:
        for a in as_by[c]:
            for b in bs_by[c]:
                if abc.get((a, b, c), 0) * c_[c] != ac[a, c] * bc[b, c]:
                    return False
    return True

def witness(symbols, val, q, m):
    assert q**(3*m) * (64 * len(symbols) + 4096) < 900_000_000
    F = Fq(q, m)
    w = val['w']
    moved = [i for i in range(m) if w[i] != i]
    assert moved, 'word does not survive under this action'
    j0 = moved[0]
    # l = coordinate functional e_{j0}: l((I - P_w) v) = v_{j0} - v_{w^{-1}(j0)} is nonzero
    cols = defaultdict(list)
    P = {s: val[s] for s in symbols}
    for x, y, z in product(F.vecs, repeat=3):
        cols['X'].append(F.enc(x)); cols['Y'].append(F.enc(y)); cols['Z'].append(F.enc(z))
        for s in symbols:
            g = P[s]
            cols['A:' + s].append(F.enc(F.sub(y, F.act(g, x))))
            cols['B:' + s].append(F.enc(F.sub(z, F.act(g, y))))
            cols['C:' + s].append(F.enc(F.sub(z, F.act(g, x))))
        aw = F.sub(y, F.act(w, x))
        cols['T'].append(aw[j0])
    out = {}
    for L, c in cols.items():
        if L == 'T': out['T'] = c
        else:
            out[L + '#0'] = c; out[L + '#1'] = c      # literal duplication
    return out, len(cols['X'])

def run_case(name, gens, relators, word, images, q, m):
    symbols, eqs, _ = equation_system(gens, relators, word)
    val = evaluate(symbols, eqs, gens, images, relators, word)
    prem, target = compile_instance(symbols, eqs)
    for A, B, C in prem + [target]:
        assert len(set(A + B + C)) == len(A + B + C)
    arity = max(len(A + B + C) for A, B, C in prem)
    cond = max(len(C) for A, B, C in prem)
    cols, nrows = witness(symbols, val, q, m)
    bad = [s for s in prem if not ci_counts(cols, *s)]
    tgt = ci_counts(cols, *target)
    print('%-34s q=%d rows %6d symbols %2d eqs %2d premises %4d (max arity %d, max cond %d): '
          'failing premises %d, target holds: %s'
          % (name, q, nrows, len(symbols), len(eqs), len(prem), arity, cond, len(bad), tgt), flush=True)
    assert arity <= 4 and cond <= 2 and not bad and not tgt

def pathwidth_check(gens, relators):
    sizes = []
    for k in range(1, 11):
        word = ['a', 'b'] * k + ['a']
        symbols, eqs, wps = equation_system(gens, relators, word)
        prem, target = compile_instance(symbols, eqs)
        attrs_of = lambda s: {'%s:%s#%d' % (P, s, i) for P in 'ABC' for i in (0, 1)}
        fixed = {'%s#%d' % (L, i) for L in 'XYZ' for i in (0, 1)} | {'T'}
        for s in symbols:
            if s not in wps: fixed |= attrs_of(s)
        bags = []
        if not wps: bags = [fixed]
        else:
            bags.append(fixed | attrs_of(wps[0]))
            for i in range(len(wps) - 1):
                bags.append(fixed | attrs_of(wps[i]) | attrs_of(wps[i + 1]))
            bags.append(fixed | attrs_of(wps[-1]))
        for A, B, C in prem + [target]:
            st = set(A + B + C)
            assert any(st <= b for b in bags), st
        allatt = set().union(*bags)
        for a in allatt:
            idx = [i for i, b in enumerate(bags) if a in b]
            assert idx == list(range(idx[0], idx[-1] + 1))
        sizes.append(max(len(b) for b in bags))
    print('path decomposition for words (ab)^k a, k=1..10: every constraint inside one bag, '
          'occurrences consecutive; max bag sizes', sizes)
    assert len(set(sizes[1:])) == 1

if __name__ == '__main__':
    S3 = dict(gens=['a', 'b'], relators=[['a', 'a'], ['b', 'b'], ['a', 'b'] * 3])
    imgs = {'a': (1, 0, 2), 'b': (0, 2, 1)}
    Z3 = dict(gens=['a'], relators=[['a'] * 3])
    # Z3 regular: coordinates indexed by Z3, a acts as translation by 1 (the text's V = F_2^Q)
    run_case('Z3=<a|a^3>, w=a, regular F_2^Q', word=['a'], images={'a': (1, 2, 0)}, q=2, m=3, **Z3)
    run_case('Z3=<a|a^3>, w=aa, regular F_3^Q', word=['a', 'a'], images={'a': (1, 2, 0)}, q=3, m=3, **Z3)
    run_case('S3=<a,b|a2,b2,(ab)3>, w=ab', word=['a', 'b'], images=imgs, q=2, m=3, **S3)
    run_case('S3, w=b~a~ba (commutator)', word=['b~', 'a~', 'b', 'a'], images=imgs, q=2, m=3, **S3)
    run_case('S3, w=ab, F_3 variant', word=['a', 'b'], images=imgs, q=3, m=3, **S3)
    pathwidth_check(**S3)
    sy, eq, _ = equation_system(S3['gens'], S3['relators'], [])
    assert evaluate(sy, eq, S3['gens'], imgs, S3['relators'], [])['w'] == (0,1,2)
    print('S3, empty word: output is the identity')
