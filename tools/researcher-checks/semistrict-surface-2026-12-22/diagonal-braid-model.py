"""Evaluate the binary braid E(a,b) in two models of raw heads.

A local 2-cell is a table {address: list of tokens}; a local 3-cell is the
token-matching bijection between two tables.  Mode "list" gives whiskers no
address (the separation model of the gray-kernel answer, analysis part 3).
Mode "table" prefixes the whisker's address (round 1, Response 4).

Checked: every link of the braid preserves tokens; the diagonal braid
exchanges the two positions, so it is not the identity; the wide unit law
c |> 1 = c holds in "list" and fails in "table"; interchange of the two
whiskerings fails in "list" (it is not a model of U with I) and holds in
"table" (raw-parallel laws).  Run: python3 -I diagonal-braid-model.py
"""

def seq(*ts):
    out = {}
    for t in ts:
        for k, v in t.items():
            out[k] = out.get(k, []) + v
    return out

def run(mode, a, b):
    def wh(prefix, t):
        return {(prefix + k if mode == "table" else k): v for k, v in t.items()}
    X, Y = wh("0", a), wh("1", b)          # a |> e,  e <| b
    R = D = {}                             # unitors at e carry no positions
    path = [seq(a, b), seq(seq(D, R), a, b), seq(D, X, R, b), seq(D, X, Y, R),
            seq(D, Y, X, R), seq(D, Y, R, a), seq(D, R, b, a), seq(b, a)]
    return X, Y, path

def positions(t):
    return [(k, i, tok) for k in sorted(t) for i, tok in enumerate(t[k])]

for mode in ("list", "table"):
    a, b = {"": ["r"]}, {"": ["s"]}
    X, Y, path = run(mode, a, b)
    for t in path:
        assert sorted(tok for _, _, tok in positions(t)) == ["r", "s"]
    src = {tok: (k, i) for k, i, tok in positions(path[0])}
    tgt = {tok: (k, i) for k, i, tok in positions(path[-1])}
    # Recolouring r = s keeps the underlying map of positions.
    perm = {src[tok]: tgt[tok] for tok in src}
    assert perm == {("", 0): ("", 1), ("", 1): ("", 0)}
    assert (X == a) == (mode == "list")
    assert (seq(X, Y) == seq(Y, X)) == (mode == "table")
    print(mode, "diagonal braid swaps positions:", perm)
