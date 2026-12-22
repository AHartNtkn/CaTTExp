"""The word quotient of notes/k-core-closure.md section 4.3 at A = B = C = point.

S is a point, so the fibre of L_S(s) is a point.  Every arrow is an identity, so a
word is its list of block lengths: n_0 >= 0 arrows in A, then n_i >= 1 arrows in
each later block (a crossing carries one arrow).  Blocks alternate between A and B.

The word object is discrete, since its signature has no cell constructor.  Suppose
the arrows of the generating family are attached to it.  The quotient is then a
graph: one vertex for each word, one edge for each generator.  It is a point iff
the graph is connected and has cycle rank 0.  All generators shorten a word, so
the words of size <= N span a full subgraph, and a cycle in it stays a cycle.

  last  : generators act at the end of the word only
  every : generators act at any place of the word
"""
import sys


def words(size):
    """Lists of block lengths of total size <= size."""
    out = []

    def go(w, left):
        out.append(tuple(w))
        for n in range(1, left + 1):
            go(w + [n], left - n)

    for n0 in range(size + 1):
        go([n0], size - n0)
    return out


def edges(w, mode):
    """Targets of the generators at w, one entry for each place."""
    out = []
    last = len(w) - 1
    # kind 1: two consecutive arrows of a block are merged.  At the end of the
    # word the last arrow of block 0 may also merge with the fibre arrow.
    for i, n in enumerate(w):
        if mode == "last" and i != last:
            continue
        places = n - 1 + (1 if i == last == 0 and n >= 1 else 0)
        if mode == "last":
            places = min(places, 1)
        out += [w[:i] + (n - 1,) + w[i + 1:]] * places
    # kind 2, inside one fibre: an identity block between two blocks is dropped
    for i in range(1, last):
        if w[i] == 1 and (mode == "every" or (i == last - 1 and w[last] == 1)):
            m = w[i - 1] + w[i + 1] - (1 if mode == "last" else 0)
            out.append(w[:i - 1] + (m,) + w[i + 2:])
    return out


def invariants(size, side, mode):
    vs = [w for w in words(size) if (len(w) - 1) % 2 == side]
    parent = {v: v for v in vs}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    count = 0
    for v in vs:
        for t in edges(v, mode):
            assert t in parent and sum(t) < sum(v), (v, t)
            count += 1
            parent[find(v)] = find(t)
    comps = len({find(v) for v in vs})
    return len(vs), count, comps, count - len(vs) + comps


for mode in ("last", "every"):
    for side, name in ((0, "A"), (1, "B")):
        for size in (3, 5, 7):
            v, e, c, r = invariants(size, side, mode)
            print(f"{mode:5} E_{name} size<={size}: words {v:3} generators {e:4} "
                  f"components {c:3} cycle rank {r}")
            if size >= 5:
                ok = c > 1 if mode == "last" else r > 0
                if not ok:
                    sys.exit("unexpected: the quotient could be a point")
print("neither reading gives a point")
