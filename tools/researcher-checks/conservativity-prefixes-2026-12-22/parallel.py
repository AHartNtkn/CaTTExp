"""§5‴ (R₂) route: "the step is between parallel cells". Count (P)-steps whose two sides are not
parallel (different boundaries), over all words up to a size, and print examples."""
import sys
from prefixes import ctxs, words
from loops import steps, strip, tag, TG, allowed

S = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for name, (G, md) in ctxs().items():
    tot = nonpar = 0; ex = []
    for s, ws in words(G, S, md).items():
        for w in ws:
            t = tag(w, iter(range(10 ** 6)))
            for (n, red) in steps(G, TG(G), t, ()):
                if not red:
                    continue
                sn = strip(n)
                if not G.typed(sn) or not allowed(G, t, n, red):
                    continue
                tot += 1
                if G.dim(w) != G.dim(sn) or G.bd(w, 0) != G.bd(sn, 0) or G.bd(w, 1) != G.bd(sn, 1):
                    nonpar += 1
                    if len(ex) < 2:
                        ex.append((w, sn))
    print(name, '(P)-steps', tot, 'with different boundaries', nonpar)
    for e in ex:
        print('   ', e[0], '->', e[1])
