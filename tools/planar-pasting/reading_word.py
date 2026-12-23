#!/usr/bin/env python3
"""The input word of a planar pasting context (notes/one-pasting-rule.md).

A context is a planar tree. A leaf is an object input. A vertex has n slots, and
may carry a pasting context of cells, which stands in one of its gaps 0..n.
The input word lists the object inputs and the shapes from left to right.
The total composite is a cell in gap g iff the shapes are consecutive, with g
object inputs before them.

The script compares this with the clauses of spec 8.1 on every small tree:
 (P3)  every vertex with cells has no object input to its right, all cells in
       the last gap of their vertex;
 (IG)  the exception: one vertex, all cells in one gap.
"""
from itertools import product

LEAF = "x"


def trees(vertices, arity):
    """Planar trees with exactly this many vertices, each of arity <= arity."""
    if vertices == 0:
        yield LEAF
        return
    for n in range(arity + 1):
        for split in splits(vertices - 1, n):
            for kids in product(*(list(trees(k, arity)) for k in split)):
                yield kids


def splits(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for k in range(total + 1):
        for rest in splits(total - k, parts - 1):
            yield (k,) + rest


def paths(t, at=()):
    """The vertices, as paths from the root, with their arity."""
    if t != LEAF:
        yield at, len(t)
        for i, k in enumerate(t):
            yield from paths(k, at + (i,))


def leaves(t):
    return 1 if t == LEAF else sum(map(leaves, t))


def word(t, gap, at=()):
    """gap maps a vertex with cells to its gap. Objects are 'x', shapes paths."""
    if t == LEAF:
        return [LEAF]
    out = []
    for i in range(len(t) + 1):
        if gap.get(at) == i:
            out.append(at)
        if i < len(t):
            out += word(t[i], gap, at + (i,))
    return out


def gathered(w):
    """The gap of the total cell, or None if the shapes are not consecutive."""
    idx = [i for i, a in enumerate(w) if a != LEAF]
    if not idx or idx[-1] - idx[0] + 1 != len(idx):
        return None
    return idx[0]


def inputs_right_of(t, v):
    """Object inputs to the right of the vertex v, found from the tree alone."""
    total = 0
    for i in v:
        total += sum(map(leaves, t[i + 1:]))
        t = t[i]
    return total


def old(t, gap):
    """Gap of the total cell under spec 8.1, or None if it is refused."""
    arity = dict(paths(t))
    if all(g == arity[v] and inputs_right_of(t, v) == 0 for v, g in gap.items()):
        return leaves(t)
    if len(arity) == 1:
        return gap[()]
    return None


def main():
    seen = both = new = refused = 0
    first_new = []
    for n in range(1, 5):
        for t in trees(n, 3 if n < 4 else 2):
            vs = list(paths(t))
            for choice in product(*([None] + list(range(a + 1)) for _, a in vs)):
                gap = {v: g for (v, _), g in zip(vs, choice) if g is not None}
                if not gap:
                    continue
                seen += 1
                w = word(t, gap)
                g, o = gathered(w), old(t, gap)
                assert o is None or o == g, ("old accepts, new differs", t, gap)
                # Same answer for cells in the last gap of the composite,
                # when every cell is in the last gap of its vertex.
                if all(gap[v] == a for v, a in vs if v in gap):
                    assert (g == leaves(t)) == (o == leaves(t)), (t, gap)
                both += o is not None
                refused += g is None
                if g is not None and o is None:
                    new += 1
                    if len(first_new) < 4:
                        first_new.append((t, gap, w))
    print(f"{seen} contexts with cells; accepted by both, same gap: {both}; "
          f"accepted only by the word: {new}; no total cell: {refused}")
    for t, gap, w in first_new:
        print("  new:", t, gap, " word", w)

    # One input: the word is x, then the shapes in execution order.
    chain = LEAF
    for n in range(1, 6):
        chain = (chain,)
        w = word(chain, {(0,) * i: 1 for i in range(n)})
        assert w == [LEAF] + [(0,) * i for i in reversed(range(n))]
    print("one input: chapter 2's order, up to 5 arrows")

    # Refused cases of the spec.
    f_z = ((LEAF,), LEAF)                      # h(f(x), z), a cell on f
    assert gathered(word(f_z, {(0,): 1})) == 1  # gap 1, and not the last gap 2
    mixed = ((LEAF,),)                         # an oplax and a lax cell
    assert gathered(word(mixed, {(0,): 0, (): 1})) is None
    print("refused cases as expected")


if __name__ == "__main__":
    main()
