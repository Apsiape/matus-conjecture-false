"""Shared group operations for the weighted and unweighted tests.
  symbols: e, every generator g, a formal inverse g~, prefix symbols for each relator and
  for the input word, and the output symbol w;
  equations (t, s, u) meaning t*s = u:
    e*s = s and s*e = s for every symbol s;  g*g~ = e and g~*g = e;
    successive prefix products for each relator ending in e, and for the word ending in w
    (a word of length 1 uses x1*e = w, the empty word uses e*e = w).
Groups are given concretely as permutation groups; P_g permutes coordinates,
(P_g v)_j = v_{g^{-1}(j)}, so P_g P_h = P_{gh} with (gh)(i) = g(h(i)).
"""

def perm_mul(g, h):
    return tuple(g[h[i]] for i in range(len(h)))

def perm_inv(g):
    out = [0] * len(g)
    for i, gi in enumerate(g): out[gi] = i
    return tuple(out)

def equation_system(gens, relators, word):
    """gens: list of names; relators, word: lists of letters (name or name+'~')."""
    symbols = ['e']
    for g in gens: symbols += [g, g + '~']
    eqs = []
    counter = [0]
    def chain(letters, target, tag):
        if len(letters) == 0:
            eqs.append(('e', 'e', target)); return
        if len(letters) == 1:
            eqs.append((letters[0], 'e', target)); return
        cur = letters[0]
        for i in range(1, len(letters) - 1):
            counter[0] += 1
            new = '%s%d' % (tag, counter[0])
            symbols.append(new)
            eqs.append((cur, letters[i], new))
            cur = new
        eqs.append((cur, letters[-1], target))
    for r in relators: chain(r, 'e', 'r')
    symbols.append('w')
    word_syms_start = len(symbols)
    chain(word, 'w', 'p')
    word_prefix_symbols = symbols[word_syms_start:]
    for g in gens:
        eqs.append((g, g + '~', 'e')); eqs.append((g + '~', g, 'e'))
    for s in symbols:
        eqs.append(('e', s, s)); eqs.append((s, 'e', s))
    return symbols, eqs, word_prefix_symbols

def evaluate(symbols, eqs, gens, images, relators, word):
    """Evaluation of every symbol in the permutation group; asserts all equations hold."""
    n = len(next(iter(images.values())))
    one = tuple(range(n))
    val = {'e': one}
    for g in gens:
        val[g] = images[g]; val[g + '~'] = perm_inv(images[g])
    # assign prefix symbols by replaying the equations in order of creation
    changed = True
    while changed:
        changed = False
        for t, s, u in eqs:
            if t in val and s in val and u not in val:
                val[u] = perm_mul(val[t], val[s]); changed = True
    assert set(val) == set(symbols), set(symbols) - set(val)
    for t, s, u in eqs:
        assert perm_mul(val[t], val[s]) == val[u], (t, s, u)
    return val

class Fq:
    """Vectors of F_q^m encoded as integers base q."""
    def __init__(self, q, m):
        self.q, self.m = q, m
        self.size = q ** m
        self.vecs = [self.dec(i) for i in range(self.size)]
    def dec(self, i):
        out = []
        for _ in range(self.m):
            out.append(i % self.q); i //= self.q
        return tuple(out)
    def enc(self, v):
        i = 0
        for c in reversed(v): i = i * self.q + c % self.q
        return i
    def act(self, g, v):
        out = [0] * self.m
        for i, vi in enumerate(v): out[g[i]] = vi
        return tuple(out)
    def sub(self, a, b):
        return tuple((x - y) % self.q for x, y in zip(a, b))
