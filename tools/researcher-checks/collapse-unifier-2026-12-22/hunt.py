# Counterexample hunt for the collapse lemma in dimension 2, on contexts not covered by
# unifenum.py: horizontal pasting of two 2-cells, and a vertical chain of three 2-cells
# (the case where the unmoved variables are not closed under faces).
# For every unifiable pair of words with the same strict normal form it runs the three
# checks of unifenum.py, ncheck.py and pastecheck.py. Run with python3 -I; argument: size bound.
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
import unifenum_lib as B

def vars_of(t, acc):
    if t[0] == 'v': acc.add(t[1]); return acc
    for x in t[1:]:
        if isinstance(x, tuple): vars_of(x, acc)
    return acc

def is_line(nodes, edges):
    if not nodes: return False
    if len(nodes) == 1: return not edges
    out = defaultdict(set); indeg = defaultdict(int)
    for s, t in edges:
        if s == t: return False
        out[s].add(t)
    if any(len(v) != 1 for v in out.values()): return False
    for s in out:
        for t in out[s]: indeg[t] += 1
    starts = [n for n in nodes if indeg[n] == 0]
    if len(starts) != 1: return False
    cur = starts[0]; seen = [cur]
    while cur in out:
        (cur,) = out[cur]
        if cur in seen: return False
        seen.append(cur)
    return set(seen) == set(nodes)

def pasting(G):
    for v, (d, s, t) in G.items():
        if d > 0 and (s[0] != 'v' or t[0] != 'v'): return False, "face not a variable: " + v
    objs = [v for v, (d, s, t) in G.items() if d == 0]
    e1 = {v: (s[1], t[1]) for v, (d, s, t) in G.items() if d == 1}
    e2 = {v: (s[1], t[1]) for v, (d, s, t) in G.items() if d == 2}
    if not is_line(objs, list(e1.values())): return False, "objects"
    seg = defaultdict(list)
    for v, (s, t) in e1.items(): seg[(s, t)].append(v)
    for k, es in seg.items():
        ed = [e for e in e2.values() if e[0] in es]
        if any(e[1] not in es for e in ed): return False, "2-cell across segments"
        if not is_line(es, ed): return False, "hom of segment"
    return True, ""

def run(label, objs, cells1, cells2, m1, m2):
    ctx = {o: (0, None, None) for o in objs}
    for (n, s, t) in cells1: ctx[n] = (1, ('v', s), ('v', t))
    for (n, f, g) in cells2: ctx[n] = (2, f, g)
    faces = {v: ([] if d == 0 else [a[1], b[1]]) for v, (d, a, b) in ctx.items()}
    w1 = B.enum1(objs, cells1, m1)
    items = B.enum2(objs, cells1, cells2, w1, m2)
    cls = defaultdict(set)
    for (tm, f, g, s_, t) in items: cls[(f, g, B.nf2(tm))].add(tm)
    bad = B.check(cls, set(objs), f"{label} size<={m2} ({len(items)} words)",
                  {n: (f[1], g[1]) for (n, f, g) in cells2})
    nbad = pbad = n = 0
    for key, ts in cls.items():
        ts = sorted(ts, key=lambda t: (B.size(t), repr(t)))
        for w, w2 in itertools.combinations(ts, 2):
            s = B.unify(w, w2, {})
            if s is None: continue
            n += 1
            occ = vars_of(w, set()) | vars_of(w2, set())
            ch = True
            while ch:
                ch = False
                for v in list(occ):
                    for f in faces[v]:
                        if f not in occ: occ.add(f); ch = True
            img = {v: B.resolve(('v', v), s) for v in occ}
            coll = {v for v in occ if img[v][0] != 'v'}
            for x in coll:
                if any(x in faces[y] and y not in coll for y in occ):
                    nbad += 1
                    if nbad <= 3: print("  (N) FAILS", x, w, w2)
                    break
            U = [v for v in occ if img[v] == ('v', v)]
            G = {v: (ctx[v][0], B.resolve(ctx[v][1], s) if ctx[v][0] else None,
                     B.resolve(ctx[v][2], s) if ctx[v][0] else None) for v in U}
            ok, why = pasting(G)
            if not ok:
                pbad += 1
                if pbad <= 3: print("  NOT PASTING", why, w, w2)
    print(f"  unifiable {n}, (N) violations {nbad}, image not pasting {pbad}", flush=True)
    return bad + nbad + pbad

if __name__ == "__main__":
    m2 = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    m1 = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    tot = 0
    tot += run("horiz", ['x', 'y', 'z'],
               [('f', 'x', 'y'), ('f2', 'x', 'y'), ('g', 'y', 'z'), ('g2', 'y', 'z')],
               [('al', ('v', 'f'), ('v', 'f2')), ('be', ('v', 'g'), ('v', 'g2'))], m1, m2)
    tot += run("vchain3", ['x', 'y'],
               [('f', 'x', 'y'), ('f2', 'x', 'y'), ('f3', 'x', 'y'), ('f4', 'x', 'y')],
               [('al', ('v', 'f'), ('v', 'f2')), ('be', ('v', 'f2'), ('v', 'f3')), ('ga', ('v', 'f3'), ('v', 'f4'))], m1, m2)
    print("TOTAL", tot)
