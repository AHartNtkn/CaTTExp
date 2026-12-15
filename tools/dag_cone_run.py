#!/usr/bin/env python3
"""Tables for running the sharing-aware cone construction in Agda
(CaTTExp.Dag.ConeRun.runCone, G6(a'')).

Runs the Python mirror of ConeGenS (tools/cone_rcs.py) with an oracle,
then writes, as strings in the Dag.Run format:

  * the term table (dag_cert items) holding every evaluation the run
    needs, the oracle entries' contexts and terms, and the final context;
  * the expression-node table: every node of the run (v, bn, raw) with
    its claims (type over node ids, evaluation as a term id, the fuel
    bounds ht and hv, and the faces sn, tn of a composite);
  * the key maps vnode, bnode, rnode; the oracle entries; the diagram's
    node types ΓD; the node of v 0; the final context's id.

Nothing here is trusted: ConeRun checks every claim, runs ConeD on the
tables, and compares the result with a query table by ids.

Usage (library):
  import dag_cone_run as R
  R.emit(prefix, Gamma_py, gamma_agda, oracle_entries, outdir, ...)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(1000000)

import catt              # noqa: E402
import cone_rcs as C     # noqa: E402
import dag_cert as DC    # noqa: E402

HMOD = 1 << 34


def key2(a, b):
    return (a * 16777259 + b) % HMOD


def key3(k, a, b):
    return key2(key2(k, a), b)


class TableOracle:
    """The oracle as ConeRun sees it: the entries first (rcTab), then rc1.
    Queries are matched by hash-consed ids (a structural == on shared
    terms is exponential)."""

    def __init__(self, entries):
        # entries: list of (G, A, t, u, w) in catt format
        self.entries = list(entries)
        self.used = set()
        self.H = DC.Cert()
        self.keys = {}
        for i, (G1, A1, t1, u1, w) in enumerate(self.entries):
            self.keys.setdefault(self.key(G1, A1, t1, u1), i)

    def key(self, G, A, t, u):
        H = self.H
        return (H.ctx(tuple(G)), H.ty(A), H.tm(t), H.tm(u))

    def __call__(self, G, A, t, u):
        i = self.keys.get(self.key(G, A, t, u))
        if i is not None:
            self.used.add(i)
            return self.entries[i][4]
        return C.rc1(G, A, t, u)


def run(Gamma, oracle, split=True):
    """Run the mirror; return (generator, K)."""

    g = C.ConeGenS(split, Gamma, oracle)
    K = g.build()
    return g, K


def collect_nodes(K, roots):
    """All expression nodes reachable from roots through children, type
    components, and the faces s1/t1 of composites."""
    seen = {}
    order = []
    st = list(roots)
    while st:
        e = st.pop()
        if id(e) in seen:
            continue
        seen[id(e)] = e
        order.append(e)
        tag = e[0]
        if tag == 'bn':
            st += [e[2], e[3]]
        elif tag == 'raw':
            st += [e[2], e[3]]
        elif tag != 'v':
            raise NotImplementedError('node ' + tag)
        A = K.tyE(e)
        while A[0] == 'hom':
            st += [A[2], A[3]]
            A = A[1]
        if tag == 'bn':
            sn, tn = faces(K, e)
            if sn is not None:
                st += [sn, tn]
    return order


def faces(K, e):
    """(s1, t1) of tyF on a composite when r != k + 1, else (None, None)."""
    k, u, w = e[1], e[2], e[3]
    A = K.tyE(u)
    B = K.tyE(w)
    r = max(C.dimE(A), C.dimE(B))
    if r == k + 1:
        return None, None
    lo = lambda Cc, x: x if C.dimE(Cc) < r else C.srcE(Cc)
    hi = lambda Cc, x: x if C.dimE(Cc) < r else C.tgtE(Cc)
    return C.bn(k, lo(A, u), lo(B, w)), C.bn(k, hi(A, u), hi(B, w))


def build_tables(Gamma, entries, split=True, extra_roots=()):
    orc = TableOracle(entries)
    before = set(C._IX.keys())
    gen, K = run(Gamma, orc, split)
    print('mirror run done', flush=True)
    # roots: every expression node interned during the run, every
    # variable of the cone context, and the diagram's expressions
    roots = [x for kk, x in C._IX.items() if kk not in before and x[0] in ('v', 'bn', 'raw')]
    roots += [C.ev_(i) for i in range(len(K.tys))]
    for B in Gamma:
        while B[0] == 'hom':
            roots += [B[2], B[3]]
            B = B[1]
    roots += list(extra_roots)
    nodes = collect_nodes(K, roots)
    # number nodes so that every node's children and faces come first
    # (not needed by the checker; it keeps ids stable and readable)
    nid = {}

    def number(e):
        stack = [(e, False)]
        while stack:
            x, done = stack.pop()
            if id(x) in nid:
                continue
            if done:
                nid[id(x)] = len(nid)
                continue
            stack.append((x, True))
            deps = []
            if x[0] in ('bn', 'raw'):
                deps += [x[2], x[3]]
            A = K.tyE(x)
            while A[0] == 'hom':
                deps += [A[2], A[3]]
                A = A[1]
            if x[0] == 'bn':
                s1, t1 = faces(K, x)
                if s1 is not None:
                    deps += [s1, t1]
            for d in deps:
                if id(d) not in nid:
                    stack.append((d, False))
    for e in nodes:
        number(e)

    print('nodes', len(nodes), flush=True)
    T = DC.Cert()
    ht = {}
    hv = {}
    rows = {}

    def dty_pairs(A):
        out = []
        while A[0] == 'hom':
            out.append((nid[id(A[2])], nid[id(A[3])]))
            A = A[1]
        out.reverse()
        return out

    def ev_ok_need(A):
        # least g with evTyOK g (type of A): pairs bottom first p_1..p_d
        # need hv(p_j) < g - (d - j + 1)
        prs = []
        while A[0] == 'hom':
            prs.append((A[2], A[3]))
            A = A[1]
        prs.reverse()
        d = len(prs)
        need = 0
        for j, (s, t) in enumerate(prs, start=1):
            m = max(hv[id(s)], hv[id(t)])
            need = max(need, m + (d - j + 1) + 1)
        return need

    by_id = sorted(((nid[id(e)], e) for e in nodes), key=lambda p: p[0])
    for i, e in by_id:
        tag = e[0]
        A = K.tyE(e)
        evid = T.tm(K.ev(e))
        sn = tn = 0
        if tag == 'v':
            it = (0, e[1], 0, 0)
            h = 0
            hh = 0
        elif tag == 'raw':
            it = (2, T.tm(e[1]), nid[id(e[2])], nid[id(e[3])])
            h = ht[id(e[2])] + 1
            hh = 0
        else:
            k, a, b = e[1], e[2], e[3]
            it = (1, k, nid[id(a)], nid[id(b)])
            s1, t1 = faces(K, e)
            h = max(ht[id(a)], ht[id(b)]) + 1
            if s1 is not None:
                sn, tn = nid[id(s1)], nid[id(t1)]
                h = max(h, ht[id(s1)] + 1)
            g1 = max(ev_ok_need(K.tyE(a)), ev_ok_need(K.tyE(b)))
            hh = max(hv[id(a)] + 2, hv[id(b)] + 2, g1 + 1)
        ht[id(e)] = h
        hv[id(e)] = hh
        assert h < 64 and hh < 64, ('fuel bound exceeded', i, h, hh)
        assert ev_ok_need(A) <= 64, ('evTyOK 64 fails', i)
        rows[i] = list(it) + [evid, h, hh, sn, tn] + [x for p in dty_pairs(A) for x in p]

    # the diagram's node types
    gamma_d = [dty_pairs(B) for B in Gamma]
    for B in Gamma:
        x = B
        while x[0] == 'hom':
            assert id(x[2]) in nid and id(x[3]) in nid
            x = x[1]
    # oracle entries actually present (all of them: rcTab tries them in order)
    ent_rows = []
    for (G1, A1, t1, u1, w) in entries:
        ent_rows.append((T.ctx(tuple(G1)), T.ty(A1), T.tm(t1), T.tm(u1), T.tm(w)))
    # the final context
    Kev = K.evCtx()
    g = T.ctx(tuple(Kev))
    v0n = nid[id(C.ev_(0))]
    vmap = {e[1]: nid[id(e)] for e in nodes if e[0] == 'v'}
    bmap = {}
    for e in nodes:
        if e[0] == 'bn':
            k, a, b = e[1], nid[id(e[2])], nid[id(e[3])]
            bmap.setdefault(key3(k, a, b), []).extend([k, a, b, nid[id(e)]])
    rmap = {}
    for e in nodes:
        if e[0] == 'raw':
            a, b = nid[id(e[2])], nid[id(e[3])]
            rmap.setdefault(key2(a, b), []).extend([a, b, nid[id(e)]])
    return dict(T=T, rows=rows, gamma_d=gamma_d, ents=ent_rows, g=g, v0n=v0n,
                vmap=vmap, bmap=bmap, rmap=rmap, K=K, Kev=Kev, used=sorted(orc.used))


def streams(tb):
    R = DC.items_stream(tb['T'].items)
    X = DC.bucket_stream({i: DC.pack(r) for i, r in tb['rows'].items()})[0]
    V = DC.bucket_stream({i: DC.pack([m]) for i, m in tb['vmap'].items()})[0]
    B = DC.bucket_stream({k: DC.pack(r) for k, r in tb['bmap'].items()})[0] if tb['bmap'] else []
    Cs = DC.bucket_stream({k: DC.pack(r) for k, r in tb['rmap'].items()})[0] if tb['rmap'] else []
    E = []
    for (g, A, t, u, w) in tb['ents']:
        E += [g] + DC.rty_nums(A) + [t, u, w]
    G = []
    for prs in tb['gamma_d']:
        G += [len(prs)] + [x for p in prs for x in p]
    return R, X, V, B, Cs, E, G


def emit(prefix, Gamma, gamma_agda, gamma_import, entries, outdir, split=True,
         qtable=None, check_entries=True):
    """Write CaTTExp.Generated.<prefix>{Data,Check,WF,Oracle,Sound,Self}. qtable: None to emit a
    fresh query table and context certificate for the final context
    (small cases), or (module, queryS name, qCtx name) of an existing one."""
    tb = build_tables(Gamma, entries, split)
    # Typing claims for every oracle entry, over the same item table, so
    # that Dag.ConeOracle can prove the oracle sound (runOracle). close may
    # add items (instantiated types), so the item stream is taken after.
    T = tb['T']
    for (g, A, t, u, w) in tb['ents']:
        T.close(g, w)
        if check_entries:
            assert T.J[(g, w)] == tuple(A) + ((t, u),), 'entry answer not typed at t -> u'
    # Every context and head item of the table needs its claims too
    # (Dag.Run.tablesOK checks every item). Closing can add items, so loop.
    done = 0
    while done < len(T.items):
        lo, done = done, len(T.items)
        for i in range(lo, done):
            it = T.items[i]
            if it[0] == 'S':
                T.close(i)
            elif it[0] == 'H':
                _, ch, Ty = it
                T.close(ch)
                for (s0, t0) in Ty:
                    T.close(ch, s0); T.close(ch, t0); T.fv(s0); T.fv(t0)
    R, X, V, B, Cs, E, G = streams(tb)
    _, Js, Fs = DC.streams(T.items, T.J, T.F)
    base = 'CaTTExp.Generated.' + prefix
    named = (('coneRS', R), ('coneXS', X), ('coneVS', V), ('coneBS', B),
             ('coneCS', Cs), ('coneES', E), ('coneGS', G),
             ('coneJS', Js), ('coneFS', Fs))
    out, parts = DC.emit_streams(base + 'Data', named)
    out.append('coneK : Nat\nconeK = %d\n' % DC.NVARS)
    out.append('coneV0 : Nat\nconeV0 = %d\n' % tb['v0n'])
    out.append('coneG : Nat\nconeG = %d\n' % tb['g'])
    files = {prefix + 'Data': '\n'.join(out)}
    for m, src in parts.items():
        files[m[len('CaTTExp.Generated.'):]] = src
    if qtable is None:
        _, st = DC.emit_ctx_all(prefix + 'Ctx', list(tb['Kev']), outdir)
        qmod = base + 'CtxQTable'
        cmod = base + 'CtxCheck'
    else:
        qmod, cmod = qtable
    assert split, 'the generated comments say ConeRCS (split = true)'
    gamma_agda = '(Shape.%s)' % gamma_agda
    sp = 'true' if split else 'false'
    args = 'coneRS coneXS coneVS coneBS coneCS queryS coneES coneV0 %s %s coneGS coneG qCtx' % (sp, gamma_agda)
    hdr = ['open import CaTTExp.Prelude', 'open import CaTTExp.Pure hiding (build)',
           'open import CaTTExp.Cones', 'open import CaTTExp.ConeRC',
           'open import CaTTExp.Dag.Run using (queryCtxOf)',
           'open import CaTTExp.Dag.ConeRun',
           'import %s as Shape' % gamma_import,
           'open import %s' % (base + 'Data'),
           'open import %s using (queryS; qCtx)' % qmod]
    check = [
        '-- Generated by tools/dag_cone_run.py. Do not edit.',
        '-- The cone construction run on shared tables is accepted (by refl),',
        '-- so ConeRCS returns a context whose evaluation is the query context.',
        'module %s where' % (base + 'Check'), ''] + hdr + ['',
        'accepted : runCone %s ≡ true' % args,
        'accepted = refl', '',
        'cone : Σ ExCtx (λ K →',
        '         (ConeGenS.coneO %s (fillCore (oracleOf coneRS coneES)) eqCore %s ≡ ret K) ×' % (sp, gamma_agda),
        '         (evCtx K ≡ queryCtxOf queryS qCtx))',
        'cone = coneCertified %s accepted' % args, '']
    wf = [
        '-- Generated by tools/dag_cone_run.py. Do not edit.',
        '-- With the context certificate of the query table: the context',
        '-- ConeRCS returns evaluates to a well-formed context.',
        'module %s where' % (base + 'WF'), ''] + hdr + [
        'open import %s using (accepted)' % (base + 'Check'),
        'import %s as Ctx' % cmod, '',
        'cone : Σ ExCtx (λ K →',
        '         (ConeGenS.coneO %s (fillCore (oracleOf coneRS coneES)) eqCore %s ≡ ret K) ×' % (sp, gamma_agda),
        '         (evCtx K ⊢ctx))',
        'cone = wellFormed %s accepted Ctx.wf' % args, '']
    oracle = [
        '-- Generated by tools/dag_cone_run.py. Do not edit.',
        '-- The oracle of the run is sound (by refl): every table entry carries',
        '-- an accepted typing claim at its query (Dag.ConeOracle).',
        'module %s where' % (base + 'Oracle'), '',
        'open import CaTTExp.Prelude', 'open import CaTTExp.ConeRC',
        'open import CaTTExp.Dag.ConeRun using (oracleOf)',
        'open import CaTTExp.Dag.ConeOracle',
        'open import %s' % (base + 'Data'), '',
        'oracleOK : runOracle coneK coneRS coneJS coneFS coneES ≡ true',
        'oracleOK = refl', '',
        'sound : SoundRC (oracleOf coneRS coneES)',
        'sound = oracleSound coneK coneRS coneJS coneFS coneES oracleOK', '']
    sargs = 'coneK coneRS coneJS coneFS coneXS coneVS coneBS coneCS queryS coneES coneV0 %s %s coneGS coneG qCtx' % (sp, gamma_agda)
    snd = [
        '-- Generated by tools/dag_cone_run.py. Do not edit.',
        '-- There is a sound RC oracle with which ConeRCS returns a well-formed',
        '-- context (Dag.ConeOracle.soundCone).',
        'module %s where' % (base + 'Sound'), ''] + hdr + [
        'open import CaTTExp.Dag.ConeOracle',
        'open import %s using (accepted)' % (base + 'Check'),
        'open import %s using (oracleOK)' % (base + 'Oracle'),
        'import %s as Ctx' % cmod, '',
        'cone : Σ RC (λ rc → SoundRC rc × Σ ExCtx (λ K →',
        '         (ConeGenS.coneO %s (fillCore rc) eqCore %s ≡ ret K) × (evCtx K ⊢ctx)))' % (sp, gamma_agda),
        'cone = soundCone %s oracleOK accepted Ctx.wf' % sargs, '']
    selfargs = 'coneK coneRS coneJS coneFS coneXS coneVS coneBS coneCS coneES coneGS coneV0 %s %s coneG' % (sp, gamma_agda)
    selfm = [
        '-- Generated by tools/dag_cone_run.py. Do not edit.',
        '-- One self-contained check (by refl): the cone run, the oracle entries',
        '-- and the final context over one item table with typing claims, so',
        '-- there is a sound RC oracle with which ConeRCS returns a well-formed',
        '-- context (Dag.ConeOracle.soundConeSelf). No query table is used.',
        'module %s where' % (base + 'Self'), '',
        'open import CaTTExp.Prelude', 'open import CaTTExp.Pure hiding (build)',
        'open import CaTTExp.Cones', 'open import CaTTExp.ConeRC',
        'open import CaTTExp.Dag.ConeOracle',
        'import %s as Shape' % gamma_import,
        'open import %s' % (base + 'Data'), '',
        'accepted : runSound %s ≡ true' % selfargs,
        'accepted = refl', '',
        'cone : Σ RC (λ rc → SoundRC rc × Σ ExCtx (λ K →',
        '         (ConeGenS.coneO %s (fillCore rc) eqCore %s ≡ ret K) × (evCtx K ⊢ctx)))' % (sp, gamma_agda),
        'cone = soundConeSelf %s accepted' % selfargs, '']
    files[prefix + 'Self'] = '\n'.join(selfm)
    files[prefix + 'Oracle'] = '\n'.join(oracle)
    files[prefix + 'Sound'] = '\n'.join(snd)
    files[prefix + 'WF'] = '\n'.join(wf)
    files[prefix + 'Check'] = '\n'.join(check)
    for k, s in files.items():
        with open(os.path.join(outdir, k + '.agda'), 'w') as f:
            f.write(s)
    return tb
