import sys, time
import os; here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..')); sys.path.insert(0, here)
import catt, rc_oracle, rocqparse as R
from catt import infer, comp2, tdim
def run(path):
    pc, rows = R.parse_eval(open(path).read())
    G = tuple(pc); n = len(rows)
    T = [G[t] for t in range(n)]             # Θ's types (Θ is PC's prefix)
    q = {}; X = {}; qs = []
    sig = [catt.v(i) for i in range(n)] + [catt.v(2 * n + 1)]
    def Wh(e, s):
        if T[s] == catt.STAR: return e
        return comp2(G, tdim(T[s]) + 1, Wh(e, T[s][3][1]), X[s])
    for t in range(n):
        qt, a2, a1, CT = rows[t]
        d = tdim(T[t]) + 1
        if d == 0:
            q[t] = qt
        elif d == 1:
            q[t] = qt; X[t] = a2
        else:
            W = Wh(a1, T[t][3][1])
            E = catt.subst_ty(CT, tuple(sig))
            WA = infer(G, W)
            assert WA[2] == E[2], ('source', t)
            assert WA[1] == E[1]
            t0 = time.time()
            x = rc_oracle.rc(G, E[1], WA[3], E[3])
            print('entry', t, 'dim', d, 'rc', x is not None, '%.1fs' % (time.time() - t0), file=sys.stderr)
            if x is None: return None
            X[t] = x
            q[t] = comp2(G, d, W, x)
            assert infer(G, q[t]) == E
            qs.append(q[t])
        sig.append(q[t])
    return qs
if __name__ == '__main__':
    qs = run(sys.argv[1])
    if qs is None: sys.exit(1)
    out = {'memo': {}, 'defs': [], 'tmemo': {}}
    terms = [R.r_tm(x, out) for x in qs]
    name = sys.argv[2]
    print('\n'.join(out['defs']))
    print('Definition %s : list (Tm K) := [%s].' % (name, '; '.join(terms)))
