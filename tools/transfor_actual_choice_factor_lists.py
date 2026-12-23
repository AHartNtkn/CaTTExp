"""Factor lists of transfor values at index words of dimension 2: every (N'_S) choice.

Generalizes transfor_value_factor_lists.py from the one compositional choice
(N_Tr) to the chosen cells the kernel may actually take under (N'_S) with
condition B-3' (spec 5.4.2): at each composite head X * Y and each left-whisker
head u < X, besides the tagged separators (D, I), the chosen cell may carry
h-local coherence atoms, determined by the head instance alone, at any of the
positions prefix / middle / suffix.  POS selects which positions are used, and
RULE says when an h-local atom is joined to 1 under a diagram: 'any' (as soon
as one of its argument cells dies, the most collapsing case), or 'all'.

Original model description:

Model (N_Tr), the cone model of cone_value_factor_lists.py with one more kind of
separator.  In Tr_1 the top component m over a 2-cell word is whiskered by the
lower components m_x, which are 2-cells.  Whiskering by a 2-cell does not
distribute over composition in V_infinity (only 1-cell whiskers do, (D0)), so a
composite X * Y of two non-empty blocks carries a distributor
D(m_src; X, Y) as an extra leaf:

  P(a) = [m_a],  P(id) = [],
  P(X * Y) = P(Y) ++ P(X) ++ [D(X, Y)]      (X, Y both non-empty),
  P(X > k) = P(X) > k,
  P(u < X) = u < P(X) ++ [I(m_u, X)].

Like an interchanger, a distributor is a coherence whose two ends are not ~
at its own scheme, so clause (ii) never removes it; at a unit argument it is
joined to 1 by its own scheme's coherence, so the reduced list drops it.

The test is the cone script's: whenever two values agree after a diagram,
do their reduced lists come from the same occurrences?
"""
import itertools
import sys
from collections import defaultdict

LEFT, RIGHT = ("f1", "f2"), ("k1", "k2")


POS = {"cp", "cm", "cs", "wp", "ws"}
RULE = "any"


def H(kind, u, s):
    return (("H" + kind, (), (u, s), ()),) if kind in POS else ()


def words(cells, depth, ids):
    n = len(cells)
    table = defaultdict(set)
    for a in range(n):
        leg = ("p", (), cells[a], ())
        table[a, a + 1, 2, 0].add(((leg,), (((), cells[a], ()),)))
    for a in range(n + 1):
        for i in range(3):
            for j in range(3):
                table[a, a, i, j].add(((), ()))

    def small(v):
        return sum(t != "p" and not d[1] for t, _, d, _ in v) <= ids

    for _ in range(depth):
        new = defaultdict(set)
        for (a, b, i, j), ws in list(table.items()):
            for v, s in ws:
                for i2 in range(i):
                    u = LEFT[i2:i]
                    v2 = H("wp", u, s) + tuple((t, u + l, d, r) for t, l, d, r in v)
                    v2 += (("I", (), (u, s), ()),) + H("ws", u, s)
                    if small(v2):
                        new[a, b, i2, j].add(
                            (v2, tuple((u + l, c, r) for l, c, r in s)))
                for j2 in range(j + 1, 3):
                    u = RIGHT[j:j2]
                    new[a, b, i, j2].add(
                        (tuple((t, l, d, r + u) for t, l, d, r in v),
                         tuple((l, c, r + u) for l, c, r in s)))
                for b2 in range(b, n + 1):
                    for v1, s1 in table.get((b, b2, i, j), ()):
                        w = v1 + v
                        if s and s1:
                            lu = LEFT[i:]
                            w = (H("cp", lu, s + s1) + v1 + H("cm", lu, s + s1)
                                 + v + H("cs", lu, s + s1))
                            # distributor of the lower component over X * Y;
                            # d = (left letters, support of X ++ support of Y)
                            w += (("D", (), (LEFT[i:], s + s1), ()),)
                        if small(w):
                            new[a, b2, i, j].add((w, s + s1))
        for key, ws in new.items():
            table[key] |= ws
    return table


def image(entries, name, g):
    def path(u):
        return tuple(g[name[c]] for c in u if g[name[c]] is not None)

    def cells(s):
        return tuple((path(l), g[name[a]], path(r)) for l, a, r in s
                     if g[name[a]] is not None)
    out = []
    for t, l, d, r in entries:
        if t == "p":
            out.append((t, path(l), name[d], path(r)))
        else:
            u, s = d
            legs = tuple((name[c], path(u[k + 1:])) for k, c in enumerate(u))
            out.append((t, path(l), legs, cells(s), path(r)))
    return tuple(out)


def occurrences(v, alive=None):
    out = []
    for t, _, d, _ in v:
        if t == "p":
            out.append((t, d))
        else:
            cells = tuple(c for _, c, _ in d[1] if alive is None or alive(c))
            whole = alive is None or len(cells) == len(d[1])
            if t[0] == "H" and RULE == "any" and not whole:
                continue
            if cells or alive is None:
                out.append((t, d[0], cells))
    return tuple(out)


def main(depth, ids):
    cells = ("a", "b")
    letters = LEFT + RIGHT + cells
    vals = sorted({v for v, _ in words(cells, depth, ids)[0, 2, 0, 2]}, key=repr)
    same = {c: c for c in letters}
    namings = [same, dict(same, f2="f1"), dict(same, b="a"),
               dict(same, f2="f1", b="a"),
               {"f1": "f", "f2": "f", "k1": "f", "k2": "f", "a": "a", "b": "a"}]
    merged = strict = reduced = 0
    first = None
    for name in namings:
        used = sorted(set(name.values()))
        for bits in itertools.product((True, False), repeat=len(used)):
            g = {c: (c if b else None) for c, b in zip(used, bits)}
            classes = defaultdict(list)
            for v in vals:
                classes[image(v, name, g)].append(v)
            merged += len(vals) - len(classes)
            for group in classes.values():
                strict += len(set(map(occurrences, group))) > 1
                red = {occurrences(v, lambda c: g[name[c]] is not None): v
                       for v in group}
                if len(red) > 1:
                    reduced += 1
                    first = first or (name, g, *list(red.values())[:2])
    print(f"depth {depth}, at most {ids} separators at identities: "
          f"{len(vals)} values; {merged} coincidences created by diagrams")
    print(f"  classes with mismatched occurrences: strict {strict}, reduced {reduced}")
    if first:
        print("first reduced mismatch:", *first, sep="\n  ")
    return reduced


if __name__ == "__main__":
    # usage: depth ids POS RULE, e.g.  4 1 cp,cm,cs,wp,ws any
    if len(sys.argv) > 3:
        POS = set(sys.argv[3].split(",")) - {""}
    if len(sys.argv) > 4:
        RULE = sys.argv[4]
    args = [int(x) for x in sys.argv[1:3]] + [4, 1][len(sys.argv[1:3]):]
    sys.exit(1 if main(*args[:2]) else 0)
