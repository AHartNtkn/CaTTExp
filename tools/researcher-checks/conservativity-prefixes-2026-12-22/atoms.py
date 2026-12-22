"""§5‴ (R₂) Steps 1–3, combinatorial parts.

(a) Step 2 says atoms (and their moving boundaries) are variables of every presentation along
    the path. Test: is every atom occurrence a leaf of the finest typable prefix P_max? A word
    leaf of P_max that contains an atom means that atom is never a variable of any presentation.
(b) Step 1's lifting "needs Lemma U for the step's prefix inside τ(v)". Test: for a typable P of
    w with a leaf v and a typable prefix Q of τ(v), is P ∪ v·Q typable? (Lemma U is about
    prefixes of one word; this is grafting.)
"""
from prefixes import Ctx, ctxs, words, prefixes, typable, nodes, sub
from loops import pmax

def leaves(w, P, p=()):
    t = sub(w, p)
    if p not in P:
        return [p]
    kids = [0] if t[0] == 'id' else [0, 1]
    return sum((leaves(w, P, p + (i,)) for i in kids), [])

def atoms_in(t):
    if t[0] == 'v':
        return [t[1]]
    if t[0] == 'id':
        return atoms_in(t[1])
    return atoms_in(t[2]) + atoms_in(t[3])

v = lambda n: ('v', n)
comp = Ctx([('x',), ('y',), ('z',), ('f', v('x'), v('y')), ('g', v('y'), v('z')),
            ('f2', v('x'), v('y')), ('g2', v('y'), v('z')), ('k', v('x'), v('z')),
            ('h', v('k'), ('c', 0, v('f'), v('g'))), ('be', v('f'), v('f2')), ('ga', v('g'), v('g2'))])
w = ('c', 1, v('h'), ('c', 0, v('be'), v('ga')))
assert comp.typed(w)
P = pmax(comp, w)
print('h *1 (be *0 ga): finest prefix', sorted(P), 'leaves', [(l, sub(w, l)) for l in leaves(w, P)])

Gs = dict(ctxs()); Gs['comp'] = (comp, 2)
for name, (G, md) in Gs.items():
    nw = hidden = 0; ex = None
    gtot = gbad = 0; gex = None
    for s, ws in words(G, 6, md).items():
        for w in ws:
            nw += 1
            P = pmax(G, w)
            for l in leaves(w, P):
                t = sub(w, l)
                if t[0] == 'c':
                    hidden += 1
                    ex = ex or (w, l, t)
            for P1 in prefixes(w):
                if not typable(G, w, P1):
                    continue
                for l in leaves(w, P1):
                    t = sub(w, l)
                    for Q in prefixes(t):
                        if not Q or not typable(G, t, Q):
                            continue
                        gtot += 1
                        g = P1 | {l + q for q in Q}
                        if not typable(G, w, g):
                            gbad += 1
                            gex = gex or (w, sorted(P1), l, sorted(Q))
    print(name, 'words', nw, '| composite leaves of P_max (atoms below never exposed):', hidden,
          '| grafts', gtot, 'untypable', gbad)
    if ex: print('   e.g.', ex)
    if gex: print('   graft e.g.', gex)
