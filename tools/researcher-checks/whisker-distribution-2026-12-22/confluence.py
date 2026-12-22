"""Finite confluence test for the reductions of notes/archive/reviews/whisker-distribution-check-2026-12-22.md §3.

Generators: leaves (cells with a source and target boundary at one cut i), actions h (words in
arrow pairs, acting on everything below), lists at cut i, constants 1_a.  Reductions:
  R1  act(h, act(h', t))        -> act(hh', t)
  R2  list(.., list(ts), ..)    -> spliced list                (same cut)
  R3  act(h, list(ts))          -> list(act(h, t) for t)       (h acts on the gaps too)
  R4  list(.., const(a), ..)    -> list with const(a) removed  (merged into its gap)
  R5  list([t])                 -> t ;  list of constants only -> const(a)
  R6  act(h, const(a))          -> const(h.a)                  (the convention h o 1_a = 1_{h.a})
Every well-typed term up to the size bound is reduced along every path; the test asserts that all
paths terminate and reach one normal form, and that the normal form is typed with the original
boundary.  A control shows that the overlap h p 1_a is not confluent without R6.  Run: python3 -B confluence.py
"""
from itertools import product

ACTS = ('f', 'g')


def act_b(h, b):            # h . (w, base)
    return (h + b[0], b[1])


def bnd(t):
    k = t[0]
    if k == 'leaf':
        return t[2], t[3]
    if k == 'const':
        return t[1], t[1]
    if k == 'act':
        s, e = bnd(t[2])
        return act_b(t[1], s), act_b(t[1], e)
    if k == 'list':
        return bnd(t[1][0])[0], bnd(t[1][-1])[1]


R6 = True


def steps(t):
    """All one-step reducts of t (at the root or inside)."""
    k = t[0]
    out = []
    if k == 'act':
        h, u = t[1], t[2]
        if u[0] == 'act':
            out.append(('act', h + u[1], u[2]))
        if u[0] == 'list':
            out.append(('list', tuple(('act', h, x) for x in u[1])))
        if u[0] == 'const' and R6:
            out.append(('const', act_b(h, u[1])))
        out += [('act', h, v) for v in steps(u)]
    if k == 'list':
        ts = t[1]
        if len(ts) == 1:
            out.append(ts[0])
        for j, x in enumerate(ts):
            if x[0] == 'list':
                out.append(('list', ts[:j] + x[1] + ts[j + 1:]))
            if x[0] == 'const':
                rest = ts[:j] + ts[j + 1:]
                out.append(('list', rest) if rest else x)
            out += [('list', ts[:j] + (v,) + ts[j + 1:]) for v in steps(x)]
    return out


def normal_forms(t, memo):
    if t in memo:
        return memo[t]
    nxt = steps(t)
    res = {t} if not nxt else set().union(*(normal_forms(v, memo) for v in nxt))
    memo[t] = frozenset(res)
    return memo[t]


def terms(size, src):
    """Well-typed terms of the given size with source boundary src, as (term, target)."""
    out = []
    if size == 1:
        for name, tgt in (('x', ('', 'b')), ('y', ('', 'c'))):
            if src == ('', 'a') and name == 'x' or src == ('', 'b') and name == 'y':
                out.append((('leaf', name, src, tgt), tgt))
        out.append((('const', src), src))
        return out
    # act(h, t): src must be h . src'
    for h in ACTS:
        if src[0].startswith(h):
            inner = (src[0][len(h):], src[1])
            for u, e in terms(size - 1, inner):
                out.append((('act', h, u), act_b(h, e)))
    # lists of length 1..3
    def lists(sz, s, n):
        if n == 0:
            if sz == 0:
                yield (), s
            return
        for k in range(1, sz + 1):
            for u, e in terms(k, s):
                for rest, e2 in lists(sz - k, e, n - 1):
                    yield (u,) + rest, e2
    for n in (1, 2, 3):
        for ts, e in lists(size - 1, src, n):
            out.append((('list', ts), e))
    return out


def main(maxsize=7):
    memo, count = {}, 0
    starts = [('', 'a'), ('', 'b'), ('f', 'a'), ('g', 'b'), ('fg', 'a'), ('gf', 'b')]
    for size in range(1, maxsize + 1):
        for s in starts:
            for t, e in terms(size, s):
                nf = normal_forms(t, memo)
                assert len(nf) == 1, (t, nf)
                (n,) = nf
                assert bnd(n) == (s, e), (t, n)
                count += 1
    print(f'{count} well-typed terms up to size {maxsize}: every reduction path reaches one normal form '
          f'with the same boundary')


def control():
    """Without R6 (the A,U proof's distinguished-cell convention, under which act(h, 1_a) is not
    1_{h.a}), the overlap h p 1_a has two normal forms."""
    global R6
    R6 = False
    t = ('act', 'f', ('list', (('leaf', 'x', ('', 'a'), ('', 'b')), ('const', ('', 'b')))))
    nf = normal_forms(t, {})
    assert len(nf) == 2, nf
    R6 = True
    print('control: without R6 the overlap h p 1_a has 2 normal forms')


if __name__ == '__main__':
    main()
    control()
