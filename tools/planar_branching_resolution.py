#!/usr/bin/env python3
"""Finite checks for notes/reviews/planar-operad-squier-branchings-check-2026-12-22.md.

A linear planar rewriting system is a list of rules (l, r) between planar trees.
A tree is '*' (a leaf; alone, the identity) or (label, child, ...). Leaves match by position.

For a tree T, the script builds the cells (U, S) with U a reduct of T (or T) and S a set
of moves at U. Cells with connected covering S are generators; all others are products.
The boundary of a generator is: the given zero faces, and a return chain found by linear
algebra among cells whose source is a proper reduct. Products use the Leibniz rule.
It then checks, for the down-closed set below T:
  * every zero-face boundary closes up among proper reducts (needed for the return);
  * boundary squared is zero, and the reduced homology vanishes mod p;
  * the fundamental group is trivial, with pair fillers given by actual reduction paths.
Negative controls: leaving out the critical pairs, or the critical triples, or the
squares of nested disjoint moves, must be detected.
"""
import itertools
import random
import sys


def size(t):
    return 0 if t == '*' else 1 + sum(map(size, t[1:]))


def leaves(t, p=()):
    if t == '*':
        return [p]
    return [q for i, c in enumerate(t[1:]) for q in leaves(c, p + (i,))]


def verts(t, p=()):
    if t == '*':
        return []
    return [p] + [q for i, c in enumerate(t[1:]) for q in verts(c, p + (i,))]


def at(t, p):
    for i in p:
        t = t[i + 1]
    return t


def put(t, p, u):
    if not p:
        return u
    i = p[0] + 1
    return t[:i] + (put(t[i], p[1:], u),) + t[i + 1:]


def fill(t, subs):
    it = iter(subs)

    def go(t):
        return next(it) if t == '*' else (t[0],) + tuple(go(c) for c in t[1:])
    return go(t)


def match(l, t):
    if l == '*':
        return True
    return t != '*' and l[0] == t[0] and all(match(a, b) for a, b in zip(l[1:], t[1:]))


def perm_sign(seq):
    return (-1) ** sum(a > b for a, b in itertools.combinations(seq, 2))


_index = {}


def idx(cell):
    """Any fixed total order on cells, for pivots."""
    return _index.setdefault(cell, len(_index))


def rank_mod(rows, p):
    piv = {}
    for r in rows:
        r = {k: v % p for k, v in r.items() if v % p}
        while r:
            k = min(r, key=idx)
            if k not in piv:
                c = pow(r[k], -1, p)
                piv[k] = {a: b * c % p for a, b in r.items()}
                break
            c = r[k]
            for a, b in piv[k].items():
                v = (r.get(a, 0) - c * b) % p
                if v:
                    r[a] = v
                else:
                    r.pop(a, None)
    return len(piv)


class Bad(Exception):
    pass


class System:
    def __init__(self, rules, p=10007, drop=(), nested=True):
        self.rules, self.p, self.drop, self.nested = rules, p, drop, nested
        self.memo_b, self.memo_m, self.memo_d = {}, {}, {}
        self.sup = [verts(l) for l, _ in rules]
        assert all(s for s in self.sup)
        assert all(len(leaves(l)) == len(leaves(r)) for l, r in rules)

    def moves(self, t):
        if t not in self.memo_m:
            self.memo_m[t] = sorted((v, i) for v in verts(t)
                                    for i, (l, _) in enumerate(self.rules) if match(l, at(t, v)))
        return self.memo_m[t]

    def support(self, m):
        return {m[0] + q for q in self.sup[m[1]]}

    def step(self, t, m):
        l, r = self.rules[m[1]]
        sub = at(t, m[0])
        return put(t, m[0], fill(r, [at(sub, q) for q in leaves(l)]))

    def down(self, t):
        """t and all its reducts."""
        if t not in self.memo_d:
            out = {t}
            for m in self.moves(t):
                out |= self.down(self.step(t, m))
            self.memo_d[t] = out
        return self.memo_d[t]

    def nf(self, t):
        while self.moves(t):
            t = self.step(t, self.moves(t)[0])
        return t

    def components(self, S):
        comps = []
        for m in S:
            s, ms = self.support(m), [m]
            rest = []
            for u, us in comps:
                if u & s:
                    s, ms = s | u, ms + us
                else:
                    rest.append((u, us))
            comps = rest + [(s, ms)]
        return sorted((sorted(u), sorted(ms)) for u, ms in comps)

    def kept(self, S):
        """For the negative controls: is the cell present?"""
        comps = self.components(S)
        if any(len(ms) in self.drop for _, ms in comps):
            return False
        if not self.nested and len(comps) > 1:
            roots = [u[0] for u, _ in comps]
            return not any(a != b and b[:len(a)] == a for a in roots for b in roots)
        return True

    def cells(self, t):
        ms = self.moves(t)
        for k in range(len(ms) + 1):
            for S in itertools.combinations(ms, k):
                if self.kept(S):
                    yield (t, S)

    def cut(self, t, u):
        """The factor of t on the connected vertex set u, and where its holes are."""
        root, us, holes = u[0], set(u), []

        def go(p):
            if p not in us:
                holes.append(p)
                return '*'
            s = at(t, p)
            return (s[0],) + tuple(go(p + (i,)) for i in range(len(s) - 1))
        return go(root), root, holes

    def graft(self, t, root, holes, u, moved, others):
        """Replace the factor by u. Moves of u, and the other moves, are relocated."""
        t2 = put(t, root, fill(u, [at(t, h) for h in holes]))
        lv = leaves(u)

        def loc(m):
            for h, q in zip(holes, lv):
                if m[0][:len(h)] == h:
                    return (root + q + m[0][len(h):], m[1])
            return m
        return t2, [(root + q, i) for q, i in moved], [loc(m) for m in others]

    def boundary(self, cell):
        if cell in self.memo_b:
            return self.memo_b[cell]
        t, S = cell
        comps, out, before = self.components(S), {}, 0
        order = [m for _, ms in comps for m in ms]
        eps = perm_sign(order)
        for j, (u, ms) in enumerate(comps):
            f, root, holes = self.cut(t, u)
            local = tuple((m[0][len(root):], m[1]) for m in ms)
            pre = [m for _, x in comps[:j] for m in x]
            post = [m for _, x in comps[j + 1:] for m in x]
            for (v, T), c in self.critical(f, local).items():
                t2, a, b = self.graft(t, root, holes, v, T, pre + post)
                seq = b[:len(pre)] + a + b[len(pre):]
                assert set(seq) <= set(self.moves(t2)) and len(set(seq)) == len(seq)
                k = (t2, tuple(sorted(seq)))
                out[k] = (out.get(k, 0) + eps * (-1) ** before * c * perm_sign(seq)) % self.p
            before += len(ms)
        out = {k: v for k, v in out.items() if v}
        self.memo_b[cell] = out
        return out

    def bd(self, chain):
        out = {}
        for k, c in chain.items():
            for h, e in self.boundary(k).items():
                out[h] = (out.get(h, 0) + c * e) % self.p
        return {h: c for h, c in out.items() if c}

    def critical(self, f, S):
        key = ('crit', f, S)
        if key in self.memo_b:
            return self.memo_b[key]
        if len(S) == 1:
            out = {(self.step(f, S[0]), ()): 1, (f, ()): -1 % self.p}
        else:
            z = {(f, S[:k] + S[k + 1:]): (-1) ** (k + 1) % self.p for k in range(len(S))}
            dz = self.bd(z)
            if any(c[0] == f for c in dz):
                raise Bad('zero faces do not close up among proper reducts')
            w = self.solve([c for v in self.down(f) if v != f for c in self.cells(v)
                            if len(c[1]) == len(S) - 1], {k: -v % self.p for k, v in dz.items()})
            out = dict(z)
            out.update(w)
        self.memo_b[key] = out
        return out

    def solve(self, cols, target):
        p, piv = self.p, {}

        def red(v, tr):
            while v:
                k = min(v, key=idx)
                if k not in piv:
                    return v, tr
                pv, pt = piv[k]
                c = v[k]
                for src, dst, s in ((pv, v, -c), (pt, tr, -c)):
                    for a, b in src.items():
                        x = (dst.get(a, 0) + s * b) % p
                        if x:
                            dst[a] = x
                        else:
                            dst.pop(a, None)
            return v, tr
        for c in cols:
            v, tr = red(dict(self.boundary(c)), {c: 1})
            if v:
                k = min(v, key=idx)
                i = pow(v[k], -1, p)
                piv[k] = ({a: b * i % p for a, b in v.items()}, {a: b * i % p for a, b in tr.items()})
        v, tr = red(dict(target), {})
        if v:
            raise Bad('no return chain')
        return {a: -b % p for a, b in tr.items()}

    def homology(self, t):
        """Reduced Betti numbers mod p of the cells with source t or below."""
        byd = {}
        for v in self.down(t):
            for c in self.cells(v):
                byd.setdefault(len(c[1]), []).append(c)
        for cs in byd.values():
            for c in cs:
                if self.bd(self.boundary(c)):
                    raise Bad('boundary squared')
        top = max(byd)
        rk = [0] * (top + 2)
        for d in range(1, top + 1):
            rk[d] = rank_mod([self.boundary(c) for c in byd.get(d, [])], self.p)
        h = [len(byd.get(d, [])) - rk[d] - rk[d + 1] for d in range(top + 1)]
        h[0] -= 1
        return h, sum(map(len, byd.values()))

    # fundamental group, with literal reduction paths as pair fillers
    def path(self, t):
        w = []
        while self.moves(t):
            m = self.moves(t)[-1]
            w.append(((t, m), 1))
            t = self.step(t, m)
        return w

    def pi1_trivial(self, t):
        V = self.down(t)
        tree = {(v, self.moves(v)[-1]) for v in V if self.moves(v)}
        rel = []
        for v in V:
            for c in self.cells(v):
                if len(c[1]) != 2:
                    continue
                a, b = c[1]
                ua, ub = self.step(v, a), self.step(v, b)
                comps = self.components(c[1])
                if len(comps) == 2:                     # disjoint: the literal square
                    def res(m, n):
                        u = self.support(m)
                        f, root, holes = self.cut(v, sorted(u))
                        return self.graft(v, root, holes, self.rules[m[1]][1], [], [n])[2][0]
                    pa, pb = [((ua, res(a, b)), 1)], [((ub, res(b, a)), 1)]
                    assert self.step(ua, res(a, b)) == self.step(ub, res(b, a))
                else:                                   # critical: normalise inside the factor
                    u, _ = comps[0]
                    f, root, holes = self.cut(v, u)

                    def inside(m):
                        g = self.step(f, (m[0][len(root):], m[1]))
                        out = []
                        for (x, n), _ in self.path(g):
                            tt, mv, _ = self.graft(v, root, holes, x, [n], [])
                            out.append(((tt, mv[0]), 1))
                        return out
                    pa, pb = inside(a), inside(b)
                w = [((v, a), 1)] + pa + [(e, -1) for e, _ in reversed(pb)] + [((v, b), -1)]
                rel.append([x for x in w if x[0] not in tree])
        gens = {(v, m) for v in V for m in self.moves(v)} - tree
        return trivial_group(gens, rel)


def reduce_word(w):
    out = []
    for x in w:
        if out and out[-1][0] == x[0] and out[-1][1] == -x[1]:
            out.pop()
        else:
            out.append(x)
    while len(out) > 1 and out[0][0] == out[-1][0] and out[0][1] == -out[-1][1]:
        out = out[1:-1]
    return out


def trivial_group(gens, rels):
    """Greedy Tietze elimination. True certifies triviality; False only means not shown."""
    gens, rels = set(gens), [reduce_word(r) for r in rels]
    while gens:
        best = None
        for r in rels:
            cnt = {}
            for g, _ in r:
                cnt[g] = cnt.get(g, 0) + 1
            once = [g for g in cnt if cnt[g] == 1]
            if once and (best is None or len(r) < len(best[0])):
                best = (r, once[0])
                if len(r) == 1:
                    break
        if best is None:
            return False
        r, g = best
        i = [x[0] for x in r].index(g)
        rest = r[i + 1:] + r[:i]                        # g^e = rest^-1
        inv = [(a, -e) for a, e in reversed(rest)]
        val = inv if r[i][1] == 1 else [(a, e) for a, e in rest]
        vinv = [(a, -e) for a, e in reversed(val)]
        new = []
        for q in rels:
            if q is r:
                continue
            if any(a == g for a, _ in q):
                q = reduce_word([y for x in q for y in
                                 ((val if x[1] == 1 else vinv) if x[0] == g else [x])])
            if q:
                new.append(q)
        gens.discard(g)
        rels = new
    return True


def critical_pairs(rules):
    """All critical pairs, as (tree, move, move)."""
    out = []

    def unify(a, b):
        if a == '*':
            return b
        if b == '*':
            return a
        if a[0] != b[0]:
            return None
        cs = [unify(x, y) for x, y in zip(a[1:], b[1:])]
        return None if any(c is None for c in cs) else (a[0],) + tuple(cs)
    for i, (l, _) in enumerate(rules):
        for q in verts(l):
            for j, (k, _) in enumerate(rules):
                if q == () and j <= i:
                    continue
                u = unify(at(l, q), k)
                if u is not None:
                    out.append((put(l, q, u), ((), i), (q, j)))
    return out


def word(s):
    t = '*'
    for c in reversed(s):
        t = (c, t)
    return t


def random_tree(rng, sig, n):
    """A random tree with n vertices."""
    if n == 0:
        return '*'
    ok = [f for f, a in sig.items() if a or n == 1]
    f = rng.choice(ok)
    if not sig[f]:
        return (f,)
    parts = [0] * sig[f]
    for _ in range(n - 1):
        parts[rng.randrange(sig[f])] += 1
    return (f,) + tuple(random_tree(rng, sig, k) for k in parts)


def named():
    x = '*'
    m, e = (lambda a, b: ('m', a, b)), ('e',)
    W = word
    yield 'aa->a', [(W('aa'), W('a'))], [W('a' * n) for n in range(2, 7)]
    yield 'aa->1', [(W('aa'), x)], [W('a' * n) for n in range(2, 7)]
    yield 'aaa->1 (non-Anick triples)', [(W('aaa'), x)], [W('a' * n) for n in range(3, 8)]
    yield 'abc overlapping identities', [(W('ab'), x), (W('ba'), x)], [W('ababab'), W('baab'), W('abbaab')]
    yield 'two rules, one left side', [(W('a'), W('b')), (W('a'), W('c')), (W('b'), W('e')), (W('c'), W('e'))], \
        [W('a'), W('aa'), W('aba')]
    yield 'repeated rule', [(W('a'), W('b')), (W('a'), W('b'))], [W('a'), W('aa')]
    monoid = [(m(m(x, x), x), m(x, m(x, x))), (m(e, x), x), (m(x, e), x)]
    yield 'monoids', monoid, [
        m(m(x, x), m(x, x)), m(m(m(x, x), x), x), m(m(m(m(x, x), x), x), x), m(m(e, x), e), m(e, e),
        m(m(e, e), e), m(m(x, e), x), m(m(m(x, e), x), x), m(m(m(e, e), x), e), m(m(m(e, x), e), m(x, e))]
    yield 'orthogonal nested', [(('f', x), ('p', x)), (('g', x), x)], \
        [W('fg'), W('gfg'), W('fgfg'), W('gggf')]
    c = ('c',)
    yield 'orthogonal nullary', [(('h', c, x), x), (('k', x, x), ('q', x, x)), (('d',), c)], \
        [('h', c, ('h', c, ('k', ('d',), x))), ('h', ('d',), ('k', ('h', c, x), ('d',))), ('k', ('d',), ('k', ('d',), c))]
    yield 'nullary overlap', [(c, ('d',)), (('h', c, x), x), (('h', ('d',), x), x)], \
        [('h', c, x), ('h', c, ('h', c, c)), ('h', ('h', c, c), x)]


def randoms(rng, orthogonal, count):
    sig = {'c': 0, 'd': 0, 'a': 1, 'b': 1, 'm': 2}
    found = 0
    while found < count:
        rules = []
        for _ in range(rng.choice([1, 2, 3])):
            l = random_tree(rng, sig, rng.choice([1, 2, 2, 3]))
            n = len(leaves(l))
            for _ in range(60):
                r = random_tree(rng, sig, rng.randrange(size(l)))
                if len(leaves(r)) == n:
                    rules.append((l, r))
                    break
        if not rules:
            continue
        cps, S = critical_pairs(rules), System(rules)
        if bool(cps) == orthogonal:
            continue
        if any(S.nf(S.step(t, a)) != S.nf(S.step(t, b)) for t, a, b in cps):
            continue
        ts = []
        for _ in range(200):
            t = random_tree(rng, sig, rng.choice([4, 5, 6, 7]))
            if 2 <= len(S.moves(t)) <= 6 and t not in ts:
                ts.append(t)
            if len(ts) == 4:
                break
        if ts:
            found += 1
            yield rules, ts


def run(rules, ts, primes=(2, 10007)):
    cells = 0
    for p in primes:
        S = System(rules, p)
        for t in ts:
            assert len({S.nf(u) for u in S.down(t)}) == 1
            h, n = S.homology(t)
            assert not any(h), (rules, t, p, h)
            cells += n
    for t in ts:
        assert S.pi1_trivial(t), ('pi1 not shown trivial', rules, t)
    return cells, max(len(S.moves(u)) for t in ts for u in S.down(t)), \
        max([len(k[2]) for k in S.memo_b if k[0] == 'crit'])


def detected(rules, t, **kw):
    try:
        return any(System(rules, **kw).homology(t)[0])
    except Bad:
        return True


def main():
    for name, rules, ts in named():
        print('%-32s cells %6d  max moves %d  largest critical set %d' % ((name,) + run(rules, ts)))
    rng = random.Random(20261222)
    for orth in (True, False):
        tot, ident, null, big, n = 0, 0, 0, 0, 0
        for rules, ts in randoms(rng, orth, 60):
            c, _, k = run(rules, ts)
            n, tot, big = n + 1, tot + c, max(big, k)
            ident += any(r == '*' for _, r in rules)
            null += any('c' in str(l) or 'd' in str(l) for l, _ in rules)
        print('random %-14s systems %d (identity right side %d, nullary %d) cells %d largest critical set %d'
              % ('orthogonal' if orth else 'overlapping', n, ident, null, tot, big))
    W, x = word, '*'
    assert detected([(W('aa'), W('a'))], W('aaa'), drop=(2,))
    assert detected([(W('aa'), W('a'))], W('aaaa'), drop=(3,))
    assert detected([(('f', x), ('p', x)), (('g', x), x)], W('fg'), nested=False)
    print('negative controls detected; all checks passed')


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    main()
