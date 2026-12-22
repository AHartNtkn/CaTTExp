"""Factor lists of cone values P(w) at index words w of dimension 2.

Usual choices of the chosen terms (shape-unifier-reduction-check section 2):
  P(a) = [p_a],  P(id) = [],  P(X * Y) = P(Y) ++ P(X),
  P(X > k) = P(X) > k,  P(u < X) = u < P(X) ++ [I(p_u, X)].
Neither a leg p_a nor an interchanger I(p_u, X) ever becomes ~ 1, so two values
are ~ after a diagram g only if their lists agree entry by entry.  At a unit,
I(p_u, 1) is still joined to 1 by the coherence of its own scheme.  The reduced
list leaves these entries out.

The words lie over the line  f1 ; f2 ; (chain a * b) ; k1 ; k2, so all of them
are equal modulo A, U, D0.  A diagram first identifies index variables (loops
and scalars in the index), then sends each to a letter or to a unit.

Checks, for two values whose lists agree under a diagram:
  strict   entry i comes from the same occurrences on both sides;
  reduced  the same for entry i of the reduced lists, where a 2-cell that goes
           to a unit is not counted.
The strict check fails (depth 5, one interchanger of an identity).  The exit
code reports the reduced check, which is the one the argument needs.
"""
import itertools
import sys
from collections import defaultdict

LEFT, RIGHT = ("f1", "f2"), ("k1", "k2")


def words(cells, depth, ids):
    """All pairs (value, support) of words over the chain `cells`, with at most
    `depth` nested operations and at most `ids` interchangers of identities.
    Words with the same pair behave alike in every larger word.
    Key = (first, last, i, j): cells covered, left letters LEFT[i:], right
    letters RIGHT[:j]."""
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
        return sum(t == "I" and not d[1] for t, _, d, _ in v) <= ids

    for _ in range(depth):
        new = defaultdict(set)
        for (a, b, i, j), ws in list(table.items()):
            for v, s in ws:
                for i2 in range(i):
                    u = LEFT[i2:i]
                    v2 = tuple((t, u + l, d, r) for t, l, d, r in v)
                    v2 += (("I", (), (u, s), ()),)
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
                        if small(v1 + v):
                            new[a, b2, i, j].add((v1 + v, s + s1))
        for key, ws in new.items():
            table[key] |= ws
    return table


def image(entries, name, g):
    """The list after identifying index variables by `name`, then applying g."""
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
            legs = tuple((name[c], path(u[n + 1:])) for n, c in enumerate(u))
            out.append((t, path(l), legs, cells(s), path(r)))
    return tuple(out)


def occurrences(v, alive=None):
    """Occurrences behind each entry; `alive` tells which 2-cells survive."""
    out = []
    for t, _, d, _ in v:
        if t == "p":
            out.append((t, d))
        else:
            cells = tuple(c for _, c, _ in d[1] if alive is None or alive(c))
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
    merged = strict = reduced = coarse = 0
    first = None
    for name in namings:
        used = sorted(set(name.values()))
        for bits in itertools.product((True, False), repeat=len(used)):
            g = {c: (c if b else None) for c, b in zip(used, bits)}
            classes, short = defaultdict(list), defaultdict(set)
            for v in vals:
                im = image(v, name, g)
                classes[im].append(v)
                key = tuple(e for e in im if e[0] == "p" or e[3])
                short[key].add(occurrences(v, lambda c: g[name[c]] is not None))
            merged += len(vals) - len(classes)
            coarse += sum(len(x) > 1 for x in short.values())
            for group in classes.values():
                strict += len(set(map(occurrences, group))) > 1
                red = {occurrences(v, lambda c: g[name[c]] is not None): v
                       for v in group}
                if len(red) > 1:
                    reduced += 1
                    first = first or (name, g, *list(red.values())[:2])
    print(f"depth {depth}, at most {ids} interchangers of identities: "
          f"{len(vals)} values; {merged} coincidences created by diagrams")
    print(f"  classes with mismatched occurrences: strict {strict}, reduced {reduced}")
    print(f"  classes of equal reduced lists with mismatched occurrences: {coarse}")
    if first:
        print("first reduced mismatch:", *first, sep="\n  ")
    return reduced


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]] + [4, 1][len(sys.argv) - 1:]
    sys.exit(1 if main(*args[:2]) else 0)
