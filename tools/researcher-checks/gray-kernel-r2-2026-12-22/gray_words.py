"""Word lemma of the gray-kernel-r2 analysis, section 2, on complete lists of small words.

Independent of the response's checker.  A word is evaluated in the Gray algebra by Steiner
tables in the tensor products of the column complexes.  Its reading in D_N is computed as in
the lemma: at rank 2 an ordered list of steps (leaf, 2-cell) on the literal source, at rank
>= 3 one path of generators for every leaf.  For words with the same literal type:
  missed  = same Gray value, different readings (must be 0: the word lemma),
  unsound = same reading, different Gray values (must be 0: soundness of D_N).
It also counts pairs identified here but not by {A, U, I_j (j >= 1)}.
Run: python3 -B gray_words.py [word size]   (default 7, in parallel)
"""
import sys
from collections import Counter, defaultdict
from multiprocessing import Pool, cpu_count
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'raw-inner-interchange-second-2026-12-22'))
from free_table import CONTEXTS, Table, Words, show  # noqa: E402


class Gray:
    """Cells of the hom from object i to object j: Steiner tables over tuples of generators."""

    def __init__(self, W):
        self.W, self.memo = W, {}
        self.obj = {n: i for i, n in enumerate(n for n, t in W.ctx.items() if t is None)}

    def ends(self, w):
        return tuple(self.obj[self.W.bd(w, 0, e)[1]] for e in (0, 1))

    def value(self, w):
        if w not in self.memo:
            self.memo[w] = self.compute(w)
        return self.memo[w]

    def compute(self, w):
        """(i, j, rows): rows[k] = (source, target) chains of hom degree k."""
        W = self.W
        if w[0] == 'v':
            i, j = self.ends(w)
            assert j == i + 1
            d = W.dim(w)
            rows = [tuple(frozenset({((W.bd(w, k + 1, e)[1],), 1)}) for e in (0, 1)) for k in range(d)]
            return i, j, tuple(rows)
        if w[0] == 'id':
            if W.dim(w) == 1:
                i = self.obj[w[1][1]]
                return i, i, ((frozenset({((), 1)}),) * 2,)
            i, j, rows = self.value(w[1])
            return i, j, rows + ((frozenset(),) * 2,)
        _, c, a, b = w
        (i, j, x), (k, l, y) = self.value(a), self.value(b)
        if c == 0:
            assert j == k and min(len(x), len(y)) == 1      # one side is an arrow
            tensor = lambda p, q: frozenset(((s + t), m * n) for s, m in p for t, n in q)
            n = max(len(x), len(y))
            if len(x) == 1:
                return i, l, tuple(tuple(tensor(x[0][0], y[r][e]) for e in (0, 1)) for r in range(n))
            return i, l, tuple(tuple(tensor(x[r][e], y[0][0]) for e in (0, 1)) for r in range(n))
        assert (i, j) == (k, l)
        n, h = max(len(x), len(y)), c - 1                    # hom cut
        x, y = (z + ((frozenset(),) * 2,) * (n - len(z)) for z in (x, y))
        assert x[h][1] == y[h][0] and x[:h] == y[:h]
        rows = list(x[:h]) + [(x[h][0], y[h][1])]
        for r in range(h + 1, n):
            rows.append(tuple(add(x[r][e], y[r][e]) for e in (0, 1)))
        return i, j, tuple(rows)


def add(p, q):
    c = Counter(dict(p))
    for k, n in q:
        c[k] += n
    return frozenset(c.items())


def reading(W, w):
    """Steps on the literal source: (leaf position, generator), in temporal order."""
    r = W.dim(w)
    if w[0] == 'v':
        return (((), w[1]),)
    if w[0] == 'id':
        return ()
    _, j, a, b = w
    x, y = (reading(W, z) if W.dim(z) == r else () for z in (a, b))
    if j < r - 1:
        x, y = (tuple(((s,) + p, g) for p, g in z) for s, z in ((0, x), (1, y)))
    return x + y


def normal(W, w):
    steps = reading(W, w)
    if W.dim(w) <= 2:
        return steps
    leaves = defaultdict(list)
    for p, g in steps:
        leaves[p].append(g)
    return frozenset((p, tuple(g)) for p, g in leaves.items())


def replay(W, w):
    """The steps really start at the literal source and end at the literal target."""
    t = W.face(w, 0)

    def put(t, p, g):
        if not p:
            assert t == W.face(('v', g), 0)
            return W.face(('v', g), 1)
        s = 2 + p[0]
        return t[:s] + (put(t[s], p[1:], g),) + t[s + 1:]
    for p, g in reading(W, w):
        t = put(t, p, g)
    return t == W.face(w, 1)


def run(args):
    name, size = args
    c = CONTEXTS[name]
    W, T = Words(c), Table(c)
    G = Gray(W)
    groups = defaultdict(list)
    for w in W.all(size):
        if W.dim(w):
            groups[W.face(w, 0), W.face(w, 1)].append(w)
    n = missed = unsound = extra = 0
    ex = None
    for g in groups.values():
        byv, byr = defaultdict(dict), defaultdict(set)
        for w in g:
            n += 1
            assert W.dim(w) == 1 or replay(W, w)
            byv[G.value(w)].setdefault(normal(W, w), w)
            byr[normal(W, w)].add(G.value(w))
        missed += sum(len(x) > 1 for x in byv.values())
        unsound += sum(len(x) > 1 for x in byr.values())
        cls = defaultdict(dict)
        for w in g:
            cls[G.value(w)].setdefault(T.word(w), w)
        for x in cls.values():
            if len(x) > 1:
                extra += len(x) - 1
                ex = ex or [show(q) for q in x.values()][:2]
    return name, n, missed, unsound, extra, ex


if __name__ == '__main__':
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    total, bad = 0, 0
    with Pool(min(4, cpu_count())) as pool:
        for name, n, missed, unsound, extra, ex in pool.imap_unordered(run, [(c, size) for c in CONTEXTS], 1):
            total += n
            bad += missed + unsound
            print(f'{name}: {n} words, {missed} missed, {unsound} unsound, '
                  f'{extra} classes joined beyond A, U, I_j', ex or '', flush=True)
    print(f'{total} words')
    assert not bad
