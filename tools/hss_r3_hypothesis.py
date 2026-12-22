#!/usr/bin/env python3
"""Does Theorem HSS's hypothesis exclude the 25-variable context of
gray-catt-relative-coherence-steiner-r3?  Written from the declarations in that
answer, independently of its own check script.

The Gray hom H = F(Gamma)(x,z) is computed as tables (rows of chains).  Every
generator's actual face table is compared with its Steiner atom table.
"""
from collections import Counter


def add(*cs):
    out = Counter()
    for c in cs:
        for k, v in c.items():
            out[k] += v
    return Counter({k: v for k, v in out.items() if v})


def neg(c):
    return Counter({k: -v for k, v in c.items()})


class Cell:
    """rows[i] = (source chain, target chain); dim = len(rows) - 1."""
    def __init__(self, rows):
        self.rows = rows
        self.dim = len(rows) - 1

    def row(self, i):
        return self.rows[i] if i <= self.dim else (Counter(), Counter())

    def face(self, e):
        d = self.dim
        return Cell(self.rows[:d - 1] + [(self.rows[d - 1][e],) * 2])


def comp(k, *cells):
    x = cells[0]
    for y in cells[1:]:
        assert all(x.row(i) == y.row(i) for i in range(k)), "not composable"
        assert x.row(k)[1] == y.row(k)[0], "not composable"
        n = max(x.dim, y.dim)
        rows = [x.row(i) for i in range(k)] + [(x.row(k)[0], y.row(k)[1])]
        rows += [tuple(add(x.row(i)[e], y.row(i)[e]) for e in (0, 1)) for i in range(k + 1, n + 1)]
        x = Cell(rows)
    return x


gens = {}


def gen(name, s=None, t=None):
    top = (Counter({name: 1}),) * 2
    if s is None:
        c = Cell([top])
    else:
        assert s.dim == t.dim
        d = s.dim
        assert s.rows[:d] == t.rows[:d], "faces not parallel"
        c = Cell(s.rows[:d] + [(s.rows[d][0], t.rows[d][0]), top])
    gens[name] = c
    return c


def analyse(names):
    d = {}
    for n in names:
        c = gens[n]
        d[n] = add(c.rows[-2][1], neg(c.rows[-2][0])) if c.dim else Counter()
    bad, unital = {}, True
    for n in names:
        c = gens[n]
        row = [Counter({n: 1})] * 2
        rows = [tuple(row)]
        for _ in range(c.dim):
            new = []
            for e in (0, 1):
                b = add(*(Counter({k: v * m for k, v in d[g].items()}) for g, m in row[e].items()))
                new.append(Counter({k: abs(v) for k, v in b.items() if (v > 0) == (e == 1)}))
            row = new
            rows.append(tuple(row))
        rows.reverse()
        unital &= all(sum(r.values()) == 1 for r in rows[0])
        diff = [i for i in range(c.dim) if rows[i] != c.rows[i]]
        if diff:
            bad[n] = diff
    succ = {n: set() for n in names}
    for n in names:
        for g, v in d[n].items():
            (succ[g].add(n) if v < 0 else succ[n].add(g))
    state = {}

    def cyc(n):
        state[n] = 1
        for m in succ[n]:
            if state.get(m) == 1 or (m not in state and cyc(m)):
                return True
        state[n] = 2
        return False
    loopfree = not any(n not in state and cyc(n) for n in names)
    return unital, loopfree, bad


f, g, uv, uv_, u_v, u_v_ = (gen(n) for n in ("f", "g", "uv", "uv'", "u'v", "u'v'"))
xi, zeta = gen("xi", f, uv), gen("zeta", u_v_, g)
d_, e_ = gen("d", f, g), gen("e", f, g)
B0, A1 = gen("B0", uv, uv_), gen("A1", uv_, u_v_)
A0, B1 = gen("A0", uv, u_v), gen("B1", u_v, u_v_)
I = gen("I", comp(0, B0, A1), comp(0, A0, B1))
J = comp(0, xi, I, zeta)
S0, S1 = J.face(0), J.face(1)
p = [gen(f"p{i}", d_, S0) for i in (0, 1)]
r = [gen(f"r{i}", S1, e_) for i in (0, 1)]
a = [gen(f"a{i}", *p) for i in (0, 1)]
b = [gen(f"b{i}", *r) for i in (0, 1)]
gen("A", comp(1, a[0], J), comp(1, a[1], J))
gen("B", comp(1, J, b[0]), comp(1, J, b[1]))

every = list(gens)
for title, drop in (("full context", ()), ("without B", ("B",)), ("without A", ("A",)),
                    ("without A, B", ("A", "B")),
                    ("variables of dimension <= 2", ("A", "B", "p0", "p1", "r0", "r1", "a0", "a1", "b0", "b1"))):
    un, lf, bad = analyse([n for n in every if n not in drop])
    print(f"{title}: unital {un}, strongly loop-free {lf}, rows differing from the atom {bad or 'none'}"
          f" -> hypothesis {'holds' if un and lf and not bad else 'FAILS'} at (x,z)")
