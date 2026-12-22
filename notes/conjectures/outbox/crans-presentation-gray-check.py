"""Generate Gray composition words and check them in directed complexes.

Run without arguments for the checks, or use e.g. 'left 2 1 0' or 'right 1 2 0'.
Rows are indexed by degree, with minus at index 0 and plus at index 1.
A word leaf is a pair of basis names. An internal node is (cut, children).
"""

from collections import Counter
from functools import cache
from itertools import product
import sys


def face(x, i, sign):
    return x[:i] + ((x[i][sign],) * 2,)


def pad(x, degree):
    assert len(x) <= degree + 1
    return x + ((Counter(), Counter()),) * (degree + 1 - len(x))


def compose(x, p, y):
    assert len(x) == len(y) and p < len(x) - 1
    assert face(x, p, 1) == face(y, p, 0)
    return x[:p] + ((x[p][0], y[p][1]),) + tuple(
        (a + c, b + d) for (a, b), (c, d) in zip(x[p+1:], y[p+1:])
    )


def pair(x, y):
    """The convolution, computed without decomposing any word."""
    rows = [(Counter(), Counter()) for _ in range(len(x) + len(y) - 1)]
    for i, j, sign in product(range(len(x)), range(len(y)), range(2)):
        for a, ca in x[i][sign].items():
            for b, cb in y[j][sign ^ (i % 2)].items():
                rows[i+j][sign][a, b] += ca * cb
    return tuple(rows)


def atoms(differential):
    """Build atoms independently by taking signed boundaries of basis chains."""
    def boundary(chain):
        result = Counter()
        for b, count in chain.items():
            result.update({a: c * count for a, c in differential[b].items()})
        return result

    result = {}
    for b in differential:
        rows = [(Counter([b]),) * 2]
        while True:
            d = boundary(rows[0][0])
            assert d == boundary(rows[0][1])
            if not +d and not -d:
                break
            rows.insert(0, (-d, +d))
        assert all(c.total() == 1 for c in rows[0])
        result[b] = tuple(rows)
    return result


def shape(n, name, p=None):
    """A globe or the two globes glued along the p-target and p-source."""
    def globe(base):
        return ([(f"s{i}{base}", i) for i in range(n)] + [(base, n)]
                + [(f"t{i}{base}", i) for i in reversed(range(n))])

    cells = globe(name)
    if p is not None:
        assert 0 <= p < n
        # Keep t_p of the first globe as the common seam.
        seam = 2*n - p
        cells[seam+1:seam+1] = globe(name + "'")[p+1:seam+1]
    names, dims = zip(*cells)
    differential = {}
    for k, (b, i) in enumerate(zip(names, dims)):
        if not i:
            differential[b] = {}
        else:
            s = next(j for j in reversed(range(k)) if dims[j] == i-1)
            t = dims.index(i-1, k+1)
            differential[b] = {names[s]: -1, names[t]: 1}
    basis = atoms(differential)
    top = basis[name]
    if p is not None:
        top = compose(top, p, basis[name + "'"])
    return differential, basis, top


def tensor_shape(left, right):
    """Leibniz differential in Steiner's signed lexicographic order."""
    differential = {}
    for a, da in left[0].items():
        parity = (-1) ** (len(left[1][a]) - 1)
        ordered = right[0] if parity == 1 else reversed(right[0])
        for b in ordered:
            differential[a, b] = {
                **{(u, b): c for u, c in da.items()},
                **{(a, v): parity*c for v, c in right[0][b].items()},
            }
    return differential, atoms(differential)


def word(x, basis):
    """Split one row at a time, passing the single higher atom to each child."""
    order = {b: i for i, b in enumerate(basis)}
    memo = {}

    def split(z, r, high):
        # Rows above r+1 are fixed by high.
        key = high, tuple((frozenset(a.items()), frozenset(b.items())) for a, b in z[:r+2])
        if key in memo:
            return memo[key]
        h = pad(basis[high] if high else (), len(z)-1)
        extra = z[r+1][0] - h[r+1][0]
        assert all(z[r+1][s] == h[r+1][s] + extra for s in range(2))
        pieces = list(extra.elements()) + ([high] if high else [])
        if r == -1:
            assert len(pieces) == 1
            return pieces[0]
        current, children = z[r][0], []
        for b in sorted(pieces, key=order.get):
            atom = pad(basis[b], len(z)-1)
            source, target = atom[r]
            assert source <= current
            after = current - source + target
            child = z[:r] + ((current, after),) + atom[r+1:]
            children.append(split(child, r-1, b))
            current = after
        assert current == z[r][1] and children
        memo[key] = children[0] if len(children) == 1 else (r, tuple(children))
        return memo[key]

    if len(x) > 1 and not x[-1][0]:
        return word(x[:-1], basis)
    return split(x, len(x)-2, None)


def evaluate(w, lookup, degree):
    @cache
    def visit(node):
        cut, children = node
        if isinstance(cut, str):
            return pad(lookup(node), degree)
        result = visit(children[0])
        for child in children[1:]:
            result = compose(result, cut, visit(child))
        return result
    return visit(w)


def render(w):
    cut, children = w
    if isinstance(cut, str):
        return f"κ({cut},{children})"
    return "(" + f" #{cut} ".join(map(render, children)) + ")"


def scheme(n, m, p, side):
    if min(n, m) < 0 or not 0 <= p < {"left": n, "right": m}[side]:
        raise ValueError("Use nonnegative dimensions and a cut below the composed dimension")
    left = shape(n, "a", p if side == "left" else None)
    right = shape(m, "b", p if side == "right" else None)
    basis = tensor_shape(left, right)[1]
    x = pair(left[2], right[2])
    w = word(x, basis)
    assert evaluate(w, basis.__getitem__, n+m) == x
    return w


def substitute(w, left, right, degree):
    return evaluate(w, lambda uv: pair(left[uv[0]], right[uv[1]]), degree)


def globe_labels(n, name, x):
    labels = {name: x}
    for i in range(n):
        for s, prefix in enumerate("st"):
            labels[prefix + str(i) + name] = face(x, i, s)
    return labels


def check(limit):
    boundaries = binaries = mixed = units = identities = 0
    for n, m in product(range(limit + 1), repeat=2):
        a, b = shape(n, "a"), shape(m, "b")
        basis = tensor_shape(a, b)[1]
        for (u, v), atom in basis.items():
            assert pair(a[1][u], b[1][v]) == atom
        for s in range(2) if n+m else ():
            x = face(basis["a", "b"], n+m-1, s)
            assert evaluate(word(x, basis), basis.__getitem__, n+m-1) == x
            boundaries += 1
        for i, j in [(n-1, m), (n, m-1)]:
            if min(i, j) < 0:
                continue
            x, y = shape(i, "a")[2], shape(j, "b")[2]
            assert pair(pad(x, n), pad(y, m)) == pad(pair(x, y), n+m)
            identities += 1
        left = [scheme(n, m, p, "left") for p in range(n)]
        right = [scheme(n, m, q, "right") for q in range(m)]
        binaries += len(left) + len(right)
        for p, q in product(range(n), range(m)):
            lhs, rhs = shape(n, "a", p), shape(m, "b", q)
            x = substitute(left[p], lhs[1], globe_labels(m, "b", rhs[2]), n+m)
            y = substitute(right[q], globe_labels(n, "a", lhs[2]), rhs[1], n+m)
            assert x == y == pair(lhs[2], rhs[2])
            mixed += 1
        for side, words, factor, name, d in (
            ("left", left, a, "a", n), ("right", right, b, "b", m)
        ):
            for p, w in enumerate(words):
                for s in range(2):
                    unit = pad(face(factor[2], p, s), d)
                    first, second = (factor[2], unit) if s else (unit, factor[2])
                    labels = globe_labels(d, name, first)
                    labels.update(globe_labels(d, name + "'", second))
                    lhs, rhs = (labels, b[1]) if side == "left" else (a[1], labels)
                    assert substitute(w, lhs, rhs, n+m) == basis["a", "b"]
                    units += 1

    # A square has composite faces. Substitute them in the (2,1) globe words.
    edge = shape(1, "e")
    square = tensor_shape(edge, edge)
    z = square[1]["e", "e"]
    interval = shape(1, "b")
    cube = tensor_shape(square, interval)[1][("e", "e"), "b"]
    g = tensor_shape(shape(2, "a"), interval)[1]
    for s in range(2):
        w = word(face(g["a", "b"], 2, s), g)
        assert substitute(w, globe_labels(2, "a", z), interval[1], 2) == face(cube, 2, s)
    print(f"Passed {boundaries} boundaries, {binaries} binary words, "
          f"{mixed} two-sided composites, {identities} identities, "
          f"{units} unit substitutions, 2 square faces.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if len(sys.argv) == 1:
        check(5)
    elif len(sys.argv) == 5 and sys.argv[1] in ("left", "right"):
        print(render(scheme(*map(int, sys.argv[2:]), sys.argv[1])))
    else:
        raise SystemExit("usage: crans-presentation-gray-check.py [left|right n m p]")
