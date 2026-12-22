"""Compare the reduced equal-rank theories with free {A, U, I+} equality on raw-parallel words.

For each small pasting context, enumerate the literal words up to a node bound, group
them by literal type, and compare the partitions. Run with python3 -B.
"""
import sys
from collections import defaultdict
from surface_nf import C, Free, I, Literal, Reduced, V


def ctx(**k):
    out = {}
    for n, t in k.items():
        out[n] = None if t is None else tuple(V(x) if isinstance(x, str) else x for x in t)
    return out


BASE = dict(x=None, y=None, z=None)
CONTEXTS = {
    'row of two 2-discs': ctx(x=None, y=None, u=('x', 'y'), v=('x', 'y'), w=('x', 'y'),
                              a=('u', 'v'), b=('v', 'w')),
    'arrow, row of two 2-discs': ctx(**BASE, f=('x', 'y'), u=('y', 'z'), v=('y', 'z'), w=('y', 'z'),
                                     a=('u', 'v'), b=('v', 'w')),
    '2-disc, 2-disc': ctx(**BASE, f=('x', 'y'), g=('x', 'y'), u=('y', 'z'), v=('y', 'z'),
                          p=('f', 'g'), a=('u', 'v')),
    'row of two 3-discs': ctx(x=None, y=None, u=('x', 'y'), v=('x', 'y'), a=('u', 'v'), b=('u', 'v'),
                              c=('u', 'v'), A=('a', 'b'), B=('b', 'c')),
    'arrow, 3-disc': ctx(**BASE, f=('x', 'y'), u=('y', 'z'), v=('y', 'z'), a=('u', 'v'), b=('u', 'v'),
                         A=('a', 'b')),
    'arrow, 2-disc, arrow': ctx(**BASE, t=None, f=('x', 'y'), u=('y', 'z'), v=('y', 'z'), h=('z', 't'),
                                a=('u', 'v')),
    '3-disc, 2-disc at cut 1': ctx(x=None, y=None, u=('x', 'y'), v=('x', 'y'), w=('x', 'y'),
                                   a=('u', 'v'), b=('u', 'v'), c=('v', 'w'), A=('a', 'b')),
    '2-disc, row of two 2-discs': ctx(**BASE, f=('x', 'y'), g=('x', 'y'), u=('y', 'z'), v=('y', 'z'),
                                      w=('y', 'z'), p=('f', 'g'), a=('u', 'v'), b=('v', 'w')),
    '3-discs at cut 1': ctx(x=None, y=None, u=('x', 'y'), v=('x', 'y'), w=('x', 'y'),
                            a=('u', 'v'), b=('u', 'v'), c=('v', 'w'), d=('v', 'w'),
                            A=('a', 'b'), B=('c', 'd')),
}


def words(lit, size):
    level = {0: [V(n) for n in lit.ctx]}
    top = max(lit.dim(w) for w in level[0])
    for n in range(1, size + 1):
        new = [I(w) for w in level[n - 1] if lit.dim(w) < top]
        for i in range(n):
            starts = defaultdict(list)
            for b in level[n - 1 - i]:
                for j in range(lit.dim(b)):
                    starts[j, lit.bd(b, j, 0)].append(b)
            for a in level[i]:
                for j in range(lit.dim(a)):
                    for b in starts[j, lit.bd(a, j, 1)]:
                        if lit.composable(j, a, b):
                            new.append(C(j, a, b))
        level[n] = new
    return [w for ws in level.values() for w in ws]


def compare(name, context, size):
    lit = Literal(context)
    plain, fixed, free = Reduced(lit, False), Reduced(lit, True), Free(lit)
    groups = defaultdict(list)
    ws = words(lit, size)
    for w in ws:
        if lit.dim(w):
            groups[lit.face(w, 0), lit.face(w, 1)].append(w)
    stats = {'unsound': 0, 'missed as written': 0, 'missed with unit functor': 0}
    first, last = None, None
    for g in groups.values():
        byfree, reps = defaultdict(list), {}
        for w in g:
            byfree[free.val(w)].append(w)
            if reps.setdefault(fixed.nf(w), free.val(w)) != free.val(w):
                stats['unsound'] += 1
        for cls in byfree.values():
            if len({plain.nf(w) for w in cls}) > 1:
                stats['missed as written'] += 1
                k = {}
                for w in cls:
                    k.setdefault(plain.nf(w), w)
                pair = list(k.values())[:2]
                if first is None or len(str(pair)) < len(str(first)):
                    first = pair
            if len({fixed.nf(w) for w in cls}) > 1:
                stats['missed with unit functor'] += 1
                k = {}
                for w in cls:
                    k.setdefault(fixed.nf(w), w)
                last = last or list(k.values())[:2]
    print(f'{name}: {len(ws)} words of size <= {size}, {len(groups)} types, {stats}')
    show = lambda w: w[1] if w[0] == 'v' else f'1[{show(w[1])}]' if w[0] == 'id' else \
        f'({show(w[2])} *{w[1]} {show(w[3])})'
    if first:
        print('   as written, not derivable:', '  =  '.join(map(show, first)))
    if last:
        print('   WITH UNIT FUNCTOR, not derivable:', '  =  '.join(map(show, last)))
    return stats


if __name__ == '__main__':
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for n, c in CONTEXTS.items():
        s = compare(n, c, size)
        assert not s['unsound'] and not s['missed with unit functor']
