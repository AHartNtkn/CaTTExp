# Recheck of the whisker-distribution resolution (2026-12-22)

`trees.py` tests Theorem 3 of `notes/whisker-distribution-resolution.md` in degree 0: for an
operation ω of P ⋊ Act (formal one-sided actions, lists at cuts 1 and 2, shared constants), it
builds the whole category 𝒟(ω) of trees of presentations with the morphisms of §2, and tests
that the nerve is contractible (beat points, then GF(2) homology of the order complex).

- `python3 -B trees.py SEED N`: the 10 named cases, then N random trees (cap 9,000 trees).
- `python3 -B trees.py 0 0 --control`: the named cases with only two-vertex contractions.

Results (2026-12-22): seeds 1 and 2 with N = 40. All 48 operations computed are contractible
(largest 7,456 trees, up to 18 maximal trees); 31 random trees were over the cap. The control
leaves 4 of the 10 named cases non-contractible (reduced GF(2) Betti numbers [1] or [2]).
