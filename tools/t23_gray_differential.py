"""Independent check of the Gray hom differential used in T23 (notes/unified-engine.md 5.3).

K = Q (x) D, Q = Sigma T. Degrees are hom degrees: |t| in T, and |y| = dim y >= 1 in D,
so x(x)y and y(x)y have hom degree |y| - 1 and t(x)y has |t| + |y|.
Hom words are tensors in path order, so d(u.w) = du.w + (-1)^|u| u.dw.

Known from the strict quotient (the global tensor formula): every coefficient of
d(t(x)y) except those of the two words with both factors of positive degree,
  L = (x(x)y).t   and   R = t.(y(x)y)     (|t| >= 1 and |y| >= 2).
These are unknowns b(t,y), c(t,y). The script solves d^2 = 0 for them over Q.
It then checks the parameter-on-the-left variant D (x) Q at an edge of D.
"""
from fractions import Fraction
from t23_hom_identity import globe, EXTRA


def solve(rows, nvars):
    """Rank and solution of an affine system; each row is (coefficients, right side)."""
    m = [[Fraction(r.get(j, 0)) for j in range(nvars)] + [Fraction(v)] for r, v in rows]
    rank, pivots = 0, []
    for col in range(nvars):
        piv = next((i for i in range(rank, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        m[rank] = [a / m[rank][col] for a in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][col]:
                m[i] = [a - m[i][col] * b for a, b in zip(m[i], m[rank])]
        pivots.append(col)
        rank += 1
    assert all(any(r[:-1]) or not r[-1] for r in m), "d^2 = 0 has no solution"
    return rank, [m[i][-1] for i in range(rank)], pivots


def coefficients(T, n):
    cells, dim, d = T
    D, ddim, dD = globe(n)
    ys = [y for y in D if ddim(y) >= 1]
    unknown = {}
    for t in cells:
        for y in ys:
            if dim(t) >= 1 and ddim(y) >= 2:
                unknown['L', t, y] = len(unknown)
                unknown['R', t, y] = len(unknown)

    def coef(side, t, y):
        """Affine form (dict of unknowns, constant)."""
        if (side, t, y) in unknown:
            return {unknown[side, t, y]: 1}, 0
        # global formula: dt = y - x if |t| = 0; dy = t0 - s0 if |y| = 1, with sign (-1)^(|t|+1)
        s = (-1) ** (dim(t) + 1)
        return {}, (s if side == 'L' else -s)

    rows = []
    for t in cells:
        for y in ys:
            total = {}

            def put(word, form, k):
                acc = total.setdefault(word, [{}, 0])
                for j, v in form[0].items():
                    acc[0][j] = acc[0].get(j, 0) + k * v
                acc[1] += k * form[1]

            s = (-1) ** (dim(t) + 1)
            for u, k in d(t).items():
                put(('L', u, y), coef('L', u, y), k)
                put(('R', u, y), coef('R', u, y), k)
            faces = [(z, k) for z, k in dD(y).items() if ddim(z) >= 1]
            for z, k in faces:
                put(('L', t, z), coef('L', t, z), s * k)
                put(('R', t, z), coef('R', t, z), s * k)
            for u, k in d(t).items():
                put(('L', u, y), coef('L', t, y), k * (-1) ** (ddim(y) - 1))
                put(('R', u, y), coef('R', t, y), k)
            for z, k in faces:
                put(('L', t, z), coef('L', t, y), k)
                put(('R', t, z), coef('R', t, y), k * (-1) ** dim(t))
            rows += [(form, -const) for form, const in total.values()]
    rank, values, pivots = solve(rows, len(unknown))
    assert rank == len(unknown), "coefficients are not determined"
    value = dict(zip(pivots, values))
    for (side, t, y), j in unknown.items():
        want = -(-1) ** (dim(t) * ddim(y)) if side == 'L' else (-1) ** dim(t)
        assert value[j] == want, (side, t, y, value[j], want)
    return len(unknown)


def left_parameter(T):
    """D (x) Q at an edge e, pulled back along pi, against the Tr side.

    d(e(x)t) = -e(x)dt + (e(x)x).t_{t0} - t_{s0}.(e(x)y). Finds signs l(t) with
    p_{e(x)t} = l(t) q_t(x)e a chain isomorphism; returns the sign for each |t|."""
    cells, dim, d = T
    signs = {}
    for t in cells:
        cone = {('p', t, 't0'): 1, ('p', t, 's0'): -1, ('w', t): -1}
        if dim(t) == 0:
            cone['x'] = 1
        s = (-1) ** dim(t)
        tr = {('p', t, 't0'): -s, ('p', t, 's0'): s, ('w', t): s}
        if dim(t) == 0:
            tr['x'] = -1
        ok = [l for l in (1, -1) if {k: l * v for k, v in tr.items()} == cone]
        assert len(ok) == 1
        signs[t] = ok[0]
        assert all(signs[t] == -signs[u] for u in d(t))   # from -e(x)dt against q_{dt}(x)e
    return {dim(t): signs[t] for t in cells}


if __name__ == "__main__":
    shapes = [globe(k) for k in range(5)] + list(EXTRA.values())
    count = sum(coefficients(T, n) for T in shapes for n in range(1, 6))
    print(f"{count} mixed coefficients, all determined by d^2 = 0, all equal to the stated signs")
    print("parameter on the left: p_(e(x)t) = l q_t(x)e with l by degree of t:",
          left_parameter(globe(4)))
