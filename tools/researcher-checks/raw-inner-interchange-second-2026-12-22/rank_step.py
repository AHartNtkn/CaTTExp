"""Finite test of the rank-r free algebra used in the repaired rank step (review, section 3).

Rank-r arrows over fixed lower data: temporal rows of variables, boxes F(a, b), one-component
boxes L(a) (whiskering by an identity arrow), and events W_f(a) with W_f(1) = 1.
Objects are terms over a finite set, folded by a map, so that different component seams can
have equal products.  Checked:
 1. cuts of an arrow correspond one to one to order ideals of its events (R3.2 with L, W);
 2. a row all of whose events lie in one box determines the components (R3.4 overlaps);
 3. normalisation commutes with substitution, including f := 1 (W_f becomes L) and
    variables sent to identities or to rows.
Run: python3 -B rank_step.py   (about a minute, in parallel)
"""
from itertools import product
from multiprocessing import Pool, cpu_count


class Alg:
    """fold identifies objects; one: names of arrows f that are identity arrows."""

    def __init__(self, fold, one=()):
        self.fold, self.one = fold, one

    def ob(self, x):
        return self.fold.get(x, x)

    def var(self, n, s, t):
        return (self.ob(s), self.ob(t), (('v', n, self.ob(s), self.ob(t)),))

    def id(self, x):
        return (self.ob(x), self.ob(x), ())

    def seq(self, a, b):
        assert a[1] == b[0]
        x, y = a[2], b[2]
        if x and y and x[-1][0] == y[0][0] in ('F', 'L') and \
                all(p[1] == q[0] for p, q in zip(x[-1][1:], y[0][1:])):
            m = (x[-1][0],) + tuple(self.seq(p, q) for p, q in zip(x[-1][1:], y[0][1:]))
            return (a[0], b[1], x[:-1] + (m,) + y[1:])
        return (a[0], b[1], x + y)

    def F(self, a, b):
        s, t = (self.ob(('F', a[e], b[e])) for e in (0, 1))
        return (s, t, (('F', a, b),) if a[2] or b[2] else ())

    def L(self, a):
        s, t = (self.ob(('L', a[e])) for e in (0, 1))
        return (s, t, (('L', a),) if a[2] else ())

    def W(self, f, a):
        if f in self.one:
            return self.L(a)
        s, t = (self.ob(('W', f, a[e])) for e in (0, 1))
        return (s, t, (('W', f, a),) if a[2] else ())

    # events and cuts
    def size(self, a):
        return sum(1 if x[0] in 'vW' else sum(map(self.size, x[1:])) for x in a[2])

    def ideals(self, a):
        """Number of order ideals: rows are ordinal sums, boxes disjoint unions."""
        n = 1
        for x in a[2]:
            k = 2 if x[0] in 'vW' else 1
            if x[0] in 'FL':
                for c in x[1:]:
                    k *= self.ideals(c)
            n += k - 1
        return n


def arrows(A, obs, depth, width):
    """All rows up to the given depth and width, with every object pair for the variables."""
    base = [A.id(x) for x in obs] + [A.var(n, s, t) for n, s, t in
                                     (('a', obs[0], obs[1]), ('b', obs[1], obs[-1]), ('c', obs[0], obs[0]))]
    level = set(base)
    for _ in range(depth):
        new = set(level)
        new |= {A.L(a) for a in level} | {A.W(f, a) for f in 'fg' for a in level}
        small = [a for a in level if A.size(a) <= 1]
        new |= {A.F(a, b) for a in small for b in small}
        new = {a for a in new if A.size(a) <= 2}
        level = rows(A, new, width, 2)
    return level


def rows(A, xs, width, most):
    out, cur = set(xs), set(xs)
    for _ in range(width - 1):
        nxt = set()
        for a in cur:
            for b in xs:
                if a[1] == b[0]:
                    c = A.seq(a, b)
                    if A.size(c) <= most:
                        nxt.add(c)
        out |= nxt
        cur = nxt
    return out


def rebuild(A, a, sub):
    r = A.id(sub['ob'](a[0]))
    for x in a[2]:
        if x[0] == 'v':
            y = sub[x[1]]
        elif x[0] == 'F':
            y = A.F(rebuild(A, x[1], sub), rebuild(A, x[2], sub))
        elif x[0] == 'L':
            y = A.L(rebuild(A, x[1], sub))
        else:
            y = A.W(x[1], rebuild(A, x[2], sub))
        r = A.seq(r, y)
    return r


def cuts_test(name, fold, one, depth=2, width=2):
    A = Alg(fold, one)
    xs = arrows(A, ('p', 'q') if not fold else tuple(dict.fromkeys(A.ob(x) for x in 'pq')) * 2, depth, width)
    count, comps, boxes = {}, 0, 0
    source = {}
    for a in xs:
        source.setdefault(a[0], []).append(a)
    for a in xs:
        for b in source.get(a[1], ()):
            c = A.seq(a, b)
            assert A.size(c) == A.size(a) + A.size(b)
            comps += 1
            if A.size(c) <= 3:
                count.setdefault(c, set()).add((a, b))
            if len(c[2]) == 1 and c[2][0][0] in 'FL' and a[2] and b[2]:
                # total is one box: both halves are that box, with composable components
                x, y = a[2], b[2]
                assert len(x) == len(y) == 1 and x[0][0] == y[0][0] == c[2][0][0]
                boxes += 1
    assert all(len(ps) <= A.ideals(c) for c, ps in count.items())
    print(f'{name}: {len(xs)} arrows, {comps} composites, {boxes} inside one box')
    return A, xs, count


def split(A, a):
    """All cuts of a, constructed from ideals."""
    pre = A.id(a[0])
    items = a[2]

    def one(x):
        """cuts of a single factor, as pairs of arrows"""
        if x[0] == 'v':
            w = (x[2], x[3], (x,))
        elif x[0] == 'F':
            w = A.F(x[1], x[2])
            return [(A.F(p, r), A.F(q, s)) for p, q in split(A, x[1]) for r, s in split(A, x[2])]
        elif x[0] == 'L':
            return [(A.L(p), A.L(q)) for p, q in split(A, x[1])]
        else:
            w = A.W(x[1], x[2])
        return [(A.id(w[0]), w), (w, A.id(w[1]))]
    if not items:
        return [(a, a)]
    res = []
    for i, x in enumerate(items):
        for p, q in one(x):
            if i and not p[2]:
                continue                       # the same cut as the end of the previous factor
            l, r = pre, q
            l = A.seq(l, p)
            for y in items[i + 1:]:
                r = A.seq(r, whole(A, y))
            res.append((l, r))
        pre = A.seq(pre, whole(A, x))
    return res


def whole(A, x):
    return (x[2], x[3], (x,)) if x[0] == 'v' else A.F(x[1], x[2]) if x[0] == 'F' else \
        A.L(x[1]) if x[0] == 'L' else A.W(x[1], x[2])


FOLDS = {'free objects': {}, 'poles identified': {'q': 'p'},
         'products identified': {('F', 'p', 'q'): ('F', 'p', 'p'), ('L', 'q'): ('L', 'p'),
                                 ('W', 'f', 'q'): ('W', 'f', 'p')},
         'L identity on objects': {('L', 'p'): 'p', ('L', 'q'): 'q'}}


def cuts(name):
    fold = FOLDS[name]
    A, xs, count = cuts_test(name, fold, ())
    n = 0
    for a in xs:
        cs = split(A, a)
        assert len(cs) == len(set(cs)) == A.ideals(a), a
        assert all(A.seq(p, q) == a for p, q in cs)
        assert count.get(a, set()) <= set(cs), 'a cut that is not an ideal'
        n += len(cs)
    print(f'{name}: {n} constructed cuts: distinct, and equal in number to the ideals')


def substitution(_):
    # substitution, over free objects with L the identity on objects (as at rank 2)
    base = {('L', x): x for x in 'pq'}
    A = Alg(base)
    xs = [a for a in arrows(A, ('p', 'q'), 2, 2)]
    # f := 1 forces W_f on objects to agree with L
    tests = 0
    for one, keep in product(((), ('f',), ('f', 'g')), (True, False)):
        fold = dict(base)

        def ob(x, one=one, keep=keep, fold=fold):
            if isinstance(x, str):
                return x if keep else 'p'
            if x[0] == 'F':
                return ('F', ob(x[1]), ob(x[2]))
            if x[0] == 'L' or x[1] in one:
                return ob(x[-1])
            return ('W', x[1], ob(x[2]))
        B = Alg({}, one)
        B.ob = ob
        q = ob('q')
        va, vb, vc = B.var('a', 'p', q), B.var('b', q, q), B.var('c', 'p', 'p')
        images = [dict(a=va, b=vb, c=vc), dict(a=B.seq(vc, va), b=B.id('q'), c=B.L(vc)),
                  dict(a=va, b=B.seq(vb, vb), c=B.id('p'))]
        if not keep:
            images.append(dict(a=B.id('p'), b=B.seq(va, vc), c=B.id('p')))
        for sub in images:
            sub = dict(sub, ob=ob)
            img = {a: rebuild(B, a, sub) for a in xs}
            src = {}
            for a in xs:
                src.setdefault(a[0], []).append(a)
            for a in xs:
                for f in 'fg':
                    assert rebuild(B, A.W(f, a), sub) == B.W(f, img[a])
                assert rebuild(B, A.L(a), sub) == B.L(img[a])
                for b in src.get(a[1], ()):
                    assert rebuild(B, A.seq(a, b), sub) == B.seq(img[a], img[b])
                    tests += 1
    print(f'substitution (with f := 1 and variables sent to identities or rows): {tests} composites agree')


def job(name):
    (substitution if name is None else cuts)(name)


if __name__ == '__main__':
    with Pool(min(4, cpu_count())) as pool:
        for _ in pool.imap_unordered(job, [None, *FOLDS], 1):
            pass
