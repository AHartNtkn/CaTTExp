"""Bounded test of the collapse lemma for words of 1-cells (laws A and U).

Two bracketings with units of the same linear word x0;x1;...  are unified as
raw terms. If they unify, every variable must stay a variable or become a
closed tree of identities, so the unifier lands in a pasting context again.
"""
from functools import lru_cache
from itertools import combinations

I = "1"


@lru_cache(None)
def trees(word):
    if len(word) == 1:
        return [word[0]]
    return [(a, b) for k in range(1, len(word)) for a in trees(word[:k]) for b in trees(word[k:])]


def words(n, units):
    """Leaf sequences: the letters 0..n-1 in order with `units` identities."""
    for pos in combinations(range(n + units), units):
        it = iter(range(n))
        yield tuple(I if i in pos else next(it) for i in range(n + units))


def walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def full(t, s):
    t = walk(t, s)
    return (full(t[0], s), full(t[1], s)) if isinstance(t, tuple) else t


def occurs(v, t):
    return any(occurs(v, k) for k in t) if isinstance(t, tuple) else v == t


def unify(a, b):
    s, todo = {}, [(a, b)]
    while todo:
        a, b = (full(t, s) for t in todo.pop())
        if a == b:
            continue
        if isinstance(b, int):
            a, b = b, a
        if isinstance(a, int):
            if occurs(a, b):
                return None
            s[a] = b
        elif isinstance(a, tuple) and isinstance(b, tuple):
            todo += zip(a, b)
        else:
            return None
    return s


def closed(t):
    return all(map(closed, t)) if isinstance(t, tuple) else t == I


pairs = solved = 0
composite_units = False
for n in (1, 2, 3):
    ts = [t for u in range(4) if n + u <= 5 for w in words(n, u) for t in trees(w)]
    for a, b in combinations(ts, 2):
        pairs += 1
        s = unify(a, b)
        if s is not None:
            solved += 1
            for v in s:
                t = full(v, s)
                assert closed(t), (a, b, s)
                composite_units |= isinstance(t, tuple)
assert composite_units
print(f"{pairs} pairs, {solved} unify, every collapsed variable is a closed tree of identities")
