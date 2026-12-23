"""Four-element semiring and the contraction rule.

K = {0 < d < h < 1}: addition = maximum, 0 absorbing, 1 unit, h*h = h*d = d*d = d.
The multiplication table is typed in from the text (not derived from exponents).
Checks: every semiring axiom by brute force, positivity, idempotence, failure of
multiplicative cancellation; the printed contraction countermodel; Boolean
validity of contraction on all 255 nonempty binary B-relations over A,B,C; and the
exhaustive count of contraction violations over all K-relations on {0,1}^3.
"""
from itertools import product

E = ['0', 'd', 'h', '1']
rank = {x: i for i, x in enumerate(E)}
def add(a, b): return a if rank[a] >= rank[b] else b
MUL = {}
for x in E:
    MUL['0', x] = MUL[x, '0'] = '0'
    MUL['1', x] = MUL[x, '1'] = x
for x, y in [('h', 'h'), ('h', 'd'), ('d', 'h'), ('d', 'd')]:
    MUL[x, y] = 'd'
def mul(a, b): return MUL[a, b]

def semiring_axioms():
    for a, b, c in product(E, repeat=3):
        assert add(add(a, b), c) == add(a, add(b, c)) and add(a, b) == add(b, a)
        assert mul(mul(a, b), c) == mul(a, mul(b, c)) and mul(a, b) == mul(b, a)
        assert mul(a, add(b, c)) == add(mul(a, b), mul(a, c))
    for a in E:
        assert add(a, '0') == a and mul(a, '1') == a and mul(a, '0') == '0' and add(a, a) == a
    for a, b in product(E, repeat=2):
        if add(a, b) == '0': assert a == b == '0'          # oplus-positive
        if mul(a, b) == '0': assert a == '0' or b == '0'   # no zero divisors
    assert mul('h', 'h') == mul('h', 'd') and 'h' != 'd'   # not mult. cancellative
    print('K: semiring axioms, idempotent addition, positivity verified; hh = hd, so not cancellative')

def ksum(xs, zero='0', plus=add):
    s = zero
    for x in xs: s = plus(s, x)
    return s

def marg(R, keep):
    out = {}
    for t, w in R.items():
        k = tuple(t[i] for i in keep)
        out[k] = add(out.get(k, '0'), w)
    return out

def ci(R, A, B, C, dom=(0, 1)):
    """R |= A _|_ B | C (lists of positions), Hannula Def. 6, over all tuples."""
    rABC = marg(R, A + B + C); rAC = marg(R, A + C); rBC = marg(R, B + C); rC = marg(R, C)
    for t in product(dom, repeat=3):
        a = tuple(t[i] for i in A); b = tuple(t[i] for i in B); c = tuple(t[i] for i in C)
        lhs = mul(rAC.get(a + c, '0'), rBC.get(b + c, '0'))
        # order of keys in rABC is A+B+C
        rhs = mul(rABC.get(a + b + c, '0'), rC.get(c, '0'))
        if lhs != rhs: return False
    return True

A, B, C = [0], [1], [2]
def contraction_case(R):
    p1 = ci(R, A, B, [])
    p2 = ci(R, A, C, B)
    concl = ci(R, A, B + C, [])
    return p1, p2, concl

def printed_countermodel():
    R = {}
    for a, c in product((0, 1), repeat=2):
        R[(a, 0, c)] = '1'
        R[(a, 1, c)] = 'h' if a == c else 'd'
    p1, p2, concl = contraction_case(R)
    assert p1 and p2 and not concl
    m = marg(R, [0]); mb = marg(R, [1]); mbc = marg(R, [1, 2])
    print('countermodel: A-marginals', m, 'B-marginals', mb, 'r(B=1,C=1) =', mbc[(1, 1)],
          'cell (0,1,1) =', R[(0, 1, 1)], '-> premises hold, A _|_ BC fails')

def exhaustive():
    for label, vals in [('Boolean {0,1}', ('0', '1')), ('all of K', E), ('nonzero only', ('d', 'h', '1'))]:
        both = viol = nonempty = 0
        for ws in product(vals, repeat=8):
            if all(w == '0' for w in ws): continue
            nonempty += 1
            R = {t: w for t, w in zip(product((0, 1), repeat=3), ws) if w != '0'}
            p1, p2, concl = contraction_case(R)
            if p1 and p2:
                both += 1
                viol += (not concl)
        print('%-14s nonempty %6d  both premises %5d  violations %3d' % (label, nonempty, both, viol))
        assert viol == {'Boolean {0,1}': 0, 'all of K': 84, 'nonzero only': 60}[label]

if __name__ == '__main__':
    semiring_axioms()
    printed_countermodel()
    exhaustive()
