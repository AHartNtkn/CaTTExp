"""Section 3 of the gray-kernel-r2 wide note, with words typed by conversion admitted in (i).

A step at the root of a two-edge route is an instance w[s] = w'[s] of (i), with s a KERNEL
substitution and w a word over a pasting context D.  The note excludes it when w is kernel-typed.
Here w may be typed by conversion over D.  Then every variable of D is an atom whose
faces are again atoms, so the image of a variable must be a kernel-typed subterm of the route.
All ways to read a route as such a w[s] are listed, and every seam of w is tested in the free
algebra.  Variables of D with equal images are identified, and D need not be pasting; both only
make more seams match.  Expected: no reading of any two-edge route.
Controls: single edges do have readings, and over the surface every route is well typed.
Run: python3 -B kernel_seams.py
"""
from functools import lru_cache
from itertools import product

ASSOC, DIM, FACE = False, {}, {}


def V(n):
    return ('v', n)


def P(k, x, y):
    return ('*', k, x, y)


@lru_cache(None)
def dim(t):
    return DIM[t[1]] if t[0] == 'v' else dim(t[1]) - t[2] if t[0] == '@' else max(dim(t[2]), dim(t[3]))


@lru_cache(None)
def face(t, e):
    """Face one dimension lower.  '@' marks a variable of D by its image."""
    if t[0] == 'v':
        return FACE[t[1]][e]
    if t[0] == '@':
        return ('@', face(t[1], e), 0)
    _, k, x, y = t
    p, q = dim(x), dim(y)
    if p == q == k + 1:
        return face((x, y)[e], e)
    return P(k, face(x, e) if p >= q else x, face(y, e) if q >= p else y)


def down(t, k, e):
    while dim(t) > k:
        t = face(t, e)
    return t


@lru_cache(None)
def canon(t):
    """Least element of the class of t under exchanges (all cuts) and, if ASSOC, A."""
    seen, todo = {t}, [t]
    while todo:
        for n in moves(todo.pop()):
            if n not in seen:
                seen.add(n)
                todo.append(n)
    return min(seen, key=repr)


def same(x, y):
    return dim(x) == dim(y) and (x == y or canon(x) == canon(y))


def moves(t):
    if t[0] != '*':
        return
    _, k, x, y = t
    for n in moves(x):
        yield P(k, n, y)
    for n in moves(y):
        yield P(k, x, n)
    if ASSOC:
        if x[0] == '*' and x[1] == k:
            yield P(k, x[2], P(k, x[3], y))
        if y[0] == '*' and y[1] == k:
            yield P(k, P(k, x, y[2]), y[3])
    if x[0] == y[0] == '*' and x[1] == y[1] < k:
        j, p, q, r, s = x[1], x[2], x[3], y[2], y[3]
        if min(dim(p), dim(s)) >= k and dim(q) == dim(r) == k and \
                same(q, down(s, k, 0)) and same(r, down(p, k, 1)):
            yield P(k, P(j, down(p, k, 0), s), P(j, p, down(s, k, 1)))
        if min(dim(q), dim(r)) >= k and dim(p) == dim(s) == k and \
                same(p, down(r, k, 0)) and same(s, down(q, k, 1)):
            yield P(k, P(j, r, down(q, k, 0)), P(j, down(r, k, 1), q))


def typed(t, eq):
    if t[0] != '*':
        return True
    _, k, x, y = t
    return typed(x, eq) and typed(y, eq) and eq(down(x, k, 1), down(y, k, 0))


def readings(t):
    """All words w over D with w[s] = t for a kernel substitution s."""
    if typed(t, lambda x, y: x == y):
        yield ('@', t, 0)
    if t[0] == '*':
        for x, y in product(readings(t[2]), readings(t[3])):
            yield P(t[1], x, y)


def globe(n, c, d):
    """A d-globe with two parallel tops n0, n1; faces n-k, n+k in dimension k < d."""
    for k in range(d):
        for e in '-+':
            DIM[f'{n}{e}{k}'] = k
            if k:
                FACE[f'{n}{e}{k}'] = (V(f'{n}-{k - 1}'), V(f'{n}+{k - 1}'))
    for i in '01':
        DIM[n + i] = d
        FACE[n + i] = (V(f'{n}-{d - 1}'), V(f'{n}+{d - 1}'))


def glue(n, m, a):
    """Identify the target a-face of n with the source a-face of m (globes are consecutive)."""
    for k in range(a + 1):
        for e in '-+':
            src = f'{n}{e}{k}' if k < a else f'{n}+{k}'
            if k < a or e == '-':
                ren[f'{m}{e}{k}'] = src


ren = {}


def setup(assoc, a, b, c):
    global ASSOC
    ASSOC = assoc
    for f in (dim, face, canon):
        f.cache_clear()
    DIM.clear(), FACE.clear(), ren.clear()
    d = c + 1
    globe('u', c, d)
    globe('v', c, d)
    if assoc:
        globe('g', c, c)
        DIM['g'], FACE['g'] = c, FACE.pop('g0')
        glue('u', 'g', a), glue('g', 'v', a)
    else:
        glue('u', 'v', a)
    fix = lambda n: fix(ren[n]) if n in ren else n
    for n, f in list(FACE.items()):
        FACE[n] = tuple(V(fix(x[1])) for x in f)
    sg = lambda n, k, e: V(fix(f'{n}{"-+"[e]}{k}'))
    u, v = [V('u0'), V('u1')], [V('v0'), V('v1')]
    m = lambda x, y: P(a, x, y)
    if assoc:
        g = V('g')
        xf = [m(w, g) for w in u]
        yf = [m(g, w) for w in v]
        movX = lambda e: P(a, V('X'), sg('v', c, e))
        movY = lambda e: P(a, sg('u', c, e), V('Y'))
        rest = lambda p, q: [m(m(p, g), q), m(p, m(g, q))]
    else:
        L = lambda e, z: m(z, sg('v', b, e))
        R = lambda e, z: m(sg('u', b, e), z)
        xf = [L(0, w) for w in u]
        yf = [R(0, w) for w in v]
        movX = lambda e: P(b, V('X'), R(1, sg('v', c, e)))
        movY = lambda e: P(b, V('Y'), L(1, sg('u', c, e)))
        rest = lambda p, q: [P(b, L(0, p), R(1, q)), P(b, R(0, q), L(1, p))]
    DIM.update(X=d + 1, Y=d + 1)
    FACE.update(X=tuple(xf), Y=tuple(yf))
    X = [[P(c, movX(0), r) for r in rest(sg('u', c, 1), v[l])] +
         [P(c, r, movX(1)) for r in rest(sg('u', c, 0), v[l])] for l in (0, 1)]
    Y = [[P(c, movY(0), r) for r in rest(u[i], sg('v', c, 1))] +
         [P(c, r, movY(1)) for r in rest(u[i], sg('v', c, 0))] for i in (0, 1)]
    return d, X, Y


def main():
    for name, assoc, a, b, c in (('A, I_1, I_2', True, 1, None, 2), ('A, I_1, I_3', True, 1, None, 3),
                                 ('I_1, I_2, I_3', False, 1, 2, 3), ('I_1, I_3, I_4', False, 1, 3, 4)):
        d, X, Y = setup(assoc, a, b, c)
        edges = X[0] + X[1] + Y[0] + Y[1]
        assert all(typed(e, same) for e in edges)
        own = sum(any(typed(w, same) for w in readings(e)) for e in edges)
        routes = [P(d, e, f) for e, f in list(product(X[0], Y[1])) + list(product(Y[0], X[1]))]
        assert all(typed(r, same) for r in routes)
        ws = [w for r in routes for w in readings(r)]
        ok = [w for w in ws if typed(w, same)]
        print(f'{name}: {own} of {len(edges)} edges readable; {len(routes)} routes, surface-typed; '
              f'{len(ws)} candidate words, {len(ok)} typed over a pasting context')
        assert own and not ok
        assert not any(typed(r, lambda x, y: x == y) for r in routes)


if __name__ == '__main__':
    main()
