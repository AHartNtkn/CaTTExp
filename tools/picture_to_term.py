#!/usr/bin/env python3
"""Drawn 2-cells as kernel terms (notes/drawn-two-cells.md section 4).

A picture is a list of source wires and a set of vertices, each with its input
and output wires, none empty. Its layouts are written as terms for kcheck, the
canonical one (rightmost ready vertex first) among them.

  picture_to_term.py                    the example of section 3 as a .ktt file
  picture_to_term.py --test KCHECK [N [FILE]]  for every positive picture with at most N
      vertices (arities at most 2, source width at most 2) and several layouts:
      kcheck types every layout, and refuses to insert a cell for a reversed drag;
      how many drags it takes as a whiskered interchanger with insertion is counted,
      and how many with `drag`, which knows the drawings but not these ends.
      Also one drag with 0 to 2 wires at each place, as one coherence, both ways.
      FILE receives the items that were checked.
"""
import subprocess
import sys
import tempfile
from itertools import product
from os.path import abspath, dirname, join

import picture_layouts as L

HEAD = """-- kcheck: insert
import "prelude.ktt"
coh ich (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp(whiskL(f, b), whiskR(a, g')) -> vcomp(whiskR(a, g), whiskL(f', b))
coh mid3 (x y : *) (f g : x -> y) (a : f -> g) (h : x -> y) (b b' : g -> h) (m : b -> b') (k : x -> y) (c : h -> k)
  : vcomp3(a, b, c) -> vcomp3(a, b', c)
"""


def nest(ws):
    t = ws[0]
    for w in ws[1:]:
        t = f'comp({t}, {w})'
    return t


def term(source, vertices, sequence):
    """The composite of the vertices in this order, bottom to top."""
    out = None
    for t in steps(source, vertices, sequence):
        out = t if out is None else f'vcomp({out}, {t})'
    return out


def step(source, vertices, sequence, n):
    return list(steps(source, vertices, sequence))[n]


def final(source, vertices, sequence):
    wires = list(source)
    for v in sequence:
        k = wires.index(vertices[v][0][0])
        wires[k:k + len(vertices[v][0])] = vertices[v][1]
    return wires


def steps(source, vertices, sequence):
    """Each vertex whiskered by the wires beside it."""
    wires = list(source)
    for v in sequence:
        ins, outs = vertices[v]
        k = wires.index(ins[0])
        assert wires[k:k + len(ins)] == list(ins)
        t, l, r = v, wires[:k], wires[k + len(ins):]
        if r:
            t = f'whiskR({t}, {nest(r)})'
        if l:
            t = f'whiskL({nest(l)}, {t})'
        wires[k:k + len(ins)] = outs
        yield t


def drag_term(source, vertices, sequence, n):
    """The interchanger that drags vertex n+1 below vertex n, whiskered."""
    wires = final(source, vertices, sequence[:n])
    b, a = sequence[n], sequence[n + 1]                # b on the right
    (ai, _), (bi, _) = vertices[a], vertices[b]
    j, k = wires.index(ai[0]), wires.index(bi[0])
    l, m, r = wires[:j], wires[j + len(ai):k], wires[k + len(bi):]
    assert j + len(ai) <= k
    ta, tb = a, b
    if m:
        ta = f'whiskR({ta}, {nest(m)})'
    if l:
        ta = f'whiskL({nest(l)}, {ta})'
    if r:
        tb = f'whiskR({tb}, {nest(r)})'
    t = f'ich({ta}, {tb})'
    if n:
        t = f'whiskL3({term(source, vertices, sequence[:n])}, {t})'
    for v in range(n + 2, len(sequence)):
        # the last factor of term() for this vertex
        t = f'whiskR3({t}, {step(source, vertices, sequence, v)})'
    return t


def canonical(source, vertices):
    """Of the vertices whose inputs are all there, always the rightmost."""
    wires, left, seq = list(source), dict(vertices), []
    while left:
        ready = [v for v, (i, _) in left.items() if all(w in wires for w in i)]
        v = max(ready, key=lambda v: wires.index(left[v][0][0]))
        ins, outs = left.pop(v)
        k = wires.index(ins[0])
        wires[k:k + len(ins)] = outs
        seq.append(v)
    return seq


def context(source, vertices, sequence):
    """Objects are the regions, maps the wires, 2-cells the vertices."""
    objs, maps, ends = ['x0'], [], {}

    def run(ws, a, b):
        for n, w in enumerate(ws):
            c = b if n == len(ws) - 1 and b else f'x{len(objs)}'
            if c not in objs:
                objs.append(c)
            ends[w] = (a, c)
            maps.append(f'({w} : {a} -> {c})')
            a = c
    run(source, 'x0', None)
    for v in sequence:
        ins, outs = vertices[v]
        run(outs, ends[ins[0]][0], ends[ins[-1]][1])
    cells = [f'({v} : {nest(i)} -> {nest(o)})' for v, (i, o) in vertices.items()]
    return f'({" ".join(objs)} : *) ' + ' '.join(maps + cells)


def from_layout(P):
    """The picture of a layout of picture_layouts.py, with named wires."""
    source = [f's{n}' for n in range(P[0])]
    wires, vertices = list(source), {}
    for (a, h, i, o) in P[1]:
        outs = [f'w{a}{n}' for n in range(o)]
        vertices[f'v{a}'] = (wires[h:h + i], outs)
        wires[h:h + i] = outs
    return source, vertices


def patterns():
    """One drag in general position: l, m, r wires left of, between and right of
    the two vertices. Each is one coherence of the kernel; its reverse is none."""
    for l, m, r in product(range(3), repeat=3):
        L_, M_, R_ = ([f'{c}{i}' for i in range(k)] for c, k in (('l', l), ('m', m), ('r', r)))
        source, vs = L_ + ['A'] + M_ + ['B'] + R_, {'a': (['A'], ['A1']), 'b': (['B'], ['B1'])}
        ctx, obj = '(x0 : *)', 0
        for w in source:
            ends = f'x{obj} -> x{obj + 1}'
            ctx += f' (x{obj + 1} : *) ({w} : {ends})'
            if w in 'AB':
                ctx += f' ({w}1 : {ends}) ({w.lower()} : {w} -> {w}1)'
            obj += 1
        end = 'id2(' + nest(final(source, vs, 'ab')) + ')'
        start = 'id2(' + nest(source) + ')'
        lo, hi = (f'vcomp3({start}, {term(source, vs, q)}, {end})' for q in ('ba', 'ab'))
        yield f'coh drag{l}{m}{r} {ctx} : {lo} -> {hi}'
        yield f'fail coh back{l}{m}{r} {ctx} : {hi} -> {lo}'


def test(kcheck, nmax):
    kcheck = abspath(kcheck)
    done, body, pics = set(), [HEAD, *patterns()], 0
    for n in range(1, nmax + 1):
        for P in L.layouts(n):
            if not all(i and o for (_, _, i, o) in P[1]) or L.canon(P) in done:
                continue
            C = sorted(L.cls(P))
            done.update(L.canon(Q) for Q in C)
            source, vertices = from_layout(P)
            left = L.sides(P, L.order(P))
            seqs = [[f'v{v[0]}' for v in X[1]] for X in C]
            inv = [{(a, b) for a, b in left
                    if s.index(f'v{b}') < s.index(f'v{a}')} for s in seqs]
            assert seqs[inv.index(left)] == canonical(source, vertices)
            if len(C) == 1:
                continue
            pics += 1
            ctx = context(source, vertices, seqs[0])
            end = 'id2(' + nest(final(source, vertices, seqs[0])) + ')'   # one bracketing for all
            start = 'id2(' + nest(source) + ')'
            t = [f'vcomp3({start}, {term(source, vertices, s)}, {end})' for s in seqs]
            for p, s in enumerate(seqs):
                body.append(f'check "layout {pics}: {s}" {ctx} : {t[p]} -> {t[p]} := id3({t[p]})')
                for n in range(len(s) - 1):
                    s2 = s[:n] + [s[n + 1], s[n]] + s[n + 2:]
                    if s2 not in seqs:
                        continue
                    q = seqs.index(s2)
                    ok = inv[q] < inv[p]
                    arrow = f'{ctx} : {t[p]} -> {t[q]}'
                    if ok:
                        body.append(f'check "drag {pics}: {s} to {s2}" {arrow} := '
                                    f'mid3({start}, {drag_term(source, vertices, s, n)}, {end})')
                        body.append(f'check "drawn drag {pics}: {s} to {s2}" {arrow} := drag')
                    else:
                        body.append(f'fail "back {pics}: {s} to {s2}" {arrow} := id3({t[p]})')
                        body.append(f'fail "drawn back {pics}: {s} to {s2}" {arrow} := drag')
    path = join(dirname(abspath(__file__)), '..', 'checker', 'vignettes')
    with tempfile.NamedTemporaryFile('w', suffix='.ktt', dir=path) as f:
        f.write('\n'.join(body) + '\n')
        f.flush()
        if len(sys.argv) > 4:                          # keep the file as well
            with open(sys.argv[4], 'w') as g:
                g.write('\n'.join(body) + '\n')
        r = subprocess.run([kcheck, f.name], capture_output=True, text=True)
    lines = r.stdout.splitlines()
    count, why = {}, {}
    for k, x in enumerate(lines):
        for kind in ('coh drag', 'fail coh back', 'check layout', 'check drag', 'fail back',
                     'check drawn drag', 'fail drawn back'):
            if x.startswith(kind):
                if kind in ('fail coh back', 'fail back'):
                    w = next((w for w in ('no cell of this type', 'no one-head insertion')
                              if w in lines[k + 1]), lines[k + 1][:200])
                    why[kind, w] = why.get((kind, w), 0) + 1
                key = (kind, 'not as expected' if 'FAILED' in x else 'as expected')
                count[key] = count.get(key, 0) + 1
                if 'FAILED' in x and count[key] < 4:
                    print(x[:120], lines[k + 1][:200], sep='\n')
    print(f'{pics} pictures with several layouts')
    for key, c in sorted(count.items()):
        print(*key, c)
    for (kind, w), c in sorted(why.items()):
        print(f'{kind}, reason "{w}": {c}')


def main():
    if sys.argv[1:2] == ['--test']:
        return test(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 3)
    source = ['F', 'L']
    vertices = {'a': (['F'], ['H', 'K']), 'b': (['L'], ['M', 'N']), 'g': (['K', 'M'], ['P'])}
    seq = canonical(source, vertices)
    print(HEAD + f'-- canonical layout: {" ".join(seq)}\nlet picture {context(source, vertices, seq)}\n'
          f'  := {term(source, vertices, seq)}')


if __name__ == '__main__':
    main()
