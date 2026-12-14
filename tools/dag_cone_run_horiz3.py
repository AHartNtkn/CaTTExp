#!/usr/bin/env python3
"""Tables for running the sharing-aware cone construction on
ConeShapesThree.Horiz3 in Agda (G6(a'')).

Usage: python3 tools/dag_cone_run_horiz3.py TABLE.pkl CONE_CTX.pkl OUTDIR

TABLE.pkl is the 25-entry answer table (horiz3-table-25.pkl in the cone
thread's project files); CONE_CTX.pkl is the cone context certified by
DagHoriz3ConeCheck (horiz3-cone-ctx.pkl). The run's final context is
checked to equal it, so the generated check can use the existing query
table CaTTExp.Generated.DagHoriz3ConeQTable and its certificate
DagHoriz3ConeCheck (tools/dag_horiz3_cone.py). Writes
CaTTExp.Generated.ConeRunHoriz3{Data,Check} and part modules.
"""
import os
import pickle
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(1000000)

import cone_rcs as C        # noqa: E402
import dag_cone_run as R    # noqa: E402


def main():
    t0 = time.time()
    ans, _ = pickle.load(open(sys.argv[1], 'rb'))
    Kref = pickle.load(open(sys.argv[2], 'rb'))
    print('loaded', len(ans), 'entries,', len(Kref), 'context entries', time.time() - t0, flush=True)
    tb = R.emit('ConeRunHoriz3', C.HORIZ3, 'Horiz3', 'CaTTExp.ConeShapesThree',
                [tuple(a) for a in ans], sys.argv[3],
                qtable=('CaTTExp.Generated.DagHoriz3ConeQTable', 'CaTTExp.Generated.DagHoriz3ConeCheck'))
    # compare by hash-consed ids (== on shared terms is exponential)
    T = tb['T']
    same = T.ctx(tuple(tb['Kev'])) == T.ctx(tuple(Kref))
    print('nodes', len(tb['rows']), 'items', len(tb['T'].items), 'entries used', tb['used'],
          'final context equals the certified one:', same, time.time() - t0, flush=True)
    if not same:
        sys.exit(1)


if __name__ == '__main__':
    main()
