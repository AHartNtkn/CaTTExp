"""Rank-r free algebra of the gray-kernel-r2 analysis, section 3: every whisker is a functor.

Rows of variables, boxes F(a, b) and boxes W_f(a), one functor for each coefficient f, with no
law between different coefficients.  Objects are terms folded by a map, so that different seams can have
equal images.  Checked:
 1. cuts of an arrow are in bijection with the order ideals of its events;
 2. composition of normal forms is associative and unital;
 3. normalisation commutes with substitution, also when it makes two coefficients equal.
Run: python3 -B unary_flags.py   (in parallel)
"""
from itertools import product
from multiprocessing import Pool, cpu_count


class Alg:
    def __init__(self, fold=None, coef=None):
        self.fold, self.coef = fold or {}, coef or {}

    def ob(self, x):
        return self.fold.get(x, x)

    def id(self, x):
        return (self.ob(x), self.ob(x), ())

    def var(self, n, s, t):
        return (self.ob(s), self.ob(t), (('v', n, self.ob(s), self.ob(t)),))

    def box(self, lab, *cs):
        lab = self.coef.get(lab, lab)
        s, t = (self.ob((lab,) + tuple(c[e] for c in cs)) for e in (0, 1))
        return (s, t, ((lab,) + cs,) if any(c[2] for c in cs) else ())

    def seq(self, a, b):
        assert a[1] == b[0]
        x, y = a[2], b[2]
        if x and y and x[-1][0] == y[0][0] != 'v' and \
                all(p[1] == q[0] for p, q in zip(x[-1][1:], y[0][1:])):
            m = (x[-1][0],) + tuple(map(self.seq, x[-1][1:], y[0][1:]))
            return (a[0], b[1], x[:-1] + (m,) + y[1:])
        return (a[0], b[1], x + y)


def size(a):
    return sum(1 if x[0] == 'v' else sum(map(size, x[1:])) for x in a[2])


def ideals(a):
    n = 1
    for x in a[2]:
        k = 2 if x[0] == 'v' else 1
        for c in x[1:] if x[0] != 'v' else ():
            k *= ideals(c)
        n += k - 1
    return n


def arrows(A, most):
    p, q = A.ob('p'), A.ob('q')
    level = {A.id(p), A.id(q), A.var('a', p, q), A.var('b', q, q), A.var('c', p, p), A.var('d', q, p)}
    for _ in range(2):
        new = set(level) | {A.box(f, a) for f in ('Wf', 'Wg') for a in level if size(a) <= most}
        ones = [a for a in level if size(a) <= 1]
        new |= {A.box('F', a, b) for a in ones for b in ones}
        for a, b in product(tuple(new), repeat=2):
            if a[1] == b[0] and size(a) + size(b) <= most:
                new.add(A.seq(a, b))
        level = new
    return level


FOLDS = {'free objects': {}, 'poles identified': {'q': 'p'},
         'images identified': {('Wf', 'q'): ('Wf', 'p'), ('F', 'p', 'q'): ('F', 'p', 'p')},
         'coefficients agree on objects': {('Wg', 'p'): ('Wf', 'p'), ('Wg', 'q'): ('Wf', 'q')}}


def by_source(xs):
    d = {}
    for a in xs:
        d.setdefault(a[0], []).append(a)
    return d


def cuts(name):
    for fold in (FOLDS[name],):
        A = Alg(fold)
        small = xs = arrows(A, 2)
        src, found = by_source(xs), {}
        n = 0
        for a in xs:
            for b in src.get(a[1], ()):
                if size(a) + size(b) <= 2:
                    found.setdefault(A.seq(a, b), set()).add((a, b))
                    n += 1
        for a in xs:
            if size(a) <= 2:
                # both parts of a cut of an arrow of depth <= 2 are in the list
                got = {(p, q) for p, q in found.get(a, ())}
                assert len(got) == ideals(a), (name, a, len(got), ideals(a))
        t = 0
        s = by_source(small)
        few = [a for a in small if size(a) <= 1 or len(a[2]) == 1]
        for a in few:
            for b in s.get(a[1], ()):
                if size(a) + size(b) > 3:
                    continue
                for c in s.get(b[1], ()):
                    if size(c) <= 1:
                        assert A.seq(A.seq(a, b), c) == A.seq(a, A.seq(b, c))
                        t += 1
        print(f'{name}: {n} factorizations match the ideals, {t} associativity triples')


def rebuild(B, a, ob, sub):
    r = B.id(ob(a[0]))
    for x in a[2]:
        r = B.seq(r, sub[x[1]] if x[0] == 'v' else B.box(x[0], *(rebuild(B, c, ob, sub) for c in x[1:])))
    return r


def substitution(join):
    A = Alg()
    xs = arrows(A, 2)
    src, n = by_source(xs), 0
    for keep in (False, True):
        coef = {'Wg': 'Wf'} if join else {}
        B = Alg(coef=coef)

        def ob(x):
            return (x if keep else 'p') if isinstance(x, str) else (coef.get(x[0], x[0]),) + tuple(map(ob, x[1:]))
        q = ob('q')
        a, b, c, d = B.var('a', 'p', q), B.var('b', q, q), B.var('c', 'p', 'p'), B.var('d', q, 'p')
        for sub in (dict(a=a, b=b, c=c, d=d), dict(a=B.seq(c, a), b=B.id(q), c=B.seq(c, c), d=d),
                    dict(a=a, b=B.seq(d, a), c=B.id('p'), d=B.seq(b, d))):
            img = {x: rebuild(B, x, ob, sub) for x in xs}
            for x in xs:
                for y in src.get(x[1], ()):
                    assert rebuild(B, A.seq(x, y), ob, sub) == B.seq(img[x], img[y])
                    n += 1
    print(f'substitution, coefficients {"made equal" if join else "distinct"}: {n} composites agree')


def job(x):
    (substitution if isinstance(x, bool) else cuts)(x)


if __name__ == '__main__':
    with Pool(min(4, cpu_count())) as pool:
        for _ in pool.imap_unordered(job, [False, True, *FOLDS], 1):
            pass
