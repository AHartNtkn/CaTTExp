# Review of PR 4624: use₁ at every level

*2026-12-30, thread "Review the checker's new features". Read at head 42bbe6b2d. The author has since renamed the vignette to 210-use1-every-level.ktt (head aa22841) and changed nothing else. This is an independent reading of `checker/src/grpd3.rs`, `renorm`, `datum_target` and `datum_entries` in the changed files, and of the vignette.*

**Verdict: it holds.** No accepted term rests on an inverse that was not built.

## What I checked

**`datum_target` cannot type a name whose derivation was not made.** It now runs over every level and uses `grpd1_any`.
- The names c⟨t⟩ and d⟨t⟩ are typed only when `datum_named` contains t.
- `datum_named` is written in one place: `datum_entries`, and only after the derivation for t has succeeded.
- Otherwise `datum_target` gives an error. So a name cannot be typed ahead of its inverse, and cannot be carried over to an item whose derivation failed.

**`renorm` cannot make a wrongly typed term accepted.**
- It now goes into the arguments of Coh, Opq, MM, Sg and Res, and into displayed types (Nat, Unit, ArrU, and ResK at U and Pt).
- Its output comes only from let instances (elab.rs 1681, 2374, 2550), and each result is inferred again.
- A Des with dangling bound variables is kept as a name. A later typing of it is therefore refused, not accepted.

**`cube_inv` (grpd3.rs) builds Inv from cells.** It goes from the coherence's own Inv (`inv_coh`), through `inv_with`, and then along the moves of the cube by `sandwich` and `inv_sandwich`. Two checks guard it:
- It checks that the way back ends at the cell itself ("the way back does not end at the cell").
- It checks the types of both entries of Inv against Eqv(ty, s, t) and Eqv(tt, a, th).

grpd3.rs reads no datum directly. It uses Inv(N) only through the level-1 path. The memo `psn_moves` caches the sandwiches of moves, which are shapes without variables of the item, so nothing leaks across items.

## Probes (`zz-p24`, removed afterwards)

- Q1: level 3 from Trunc(C, −1): accepted, as it should be (grpd1_any at n = −1).
- Q3: level 3 into the source instead of the target: refused.
- Q4: a let used at an object without the datum: refused.

Vignette 210 (formerly 204): 35 items, all as expected, including the new level-3 items for Trunc 0 and Trunc −1.

## Rocq

My run (`cross-check.sh`, 300 s per item, 6 GB) had not finished after 90 minutes. The replay reports only at the end, so I have no partial count. The author's runs: level 3, 510 items accepted; composites, 208 accepted; level 4, 340 of 342 accepted with 2 without an answer at 20 s. Level 5 has not been run. None of these is a disagreement. A disagreement on a later run would be a finding for this thread, and I will look at it.

## The merge with PR 4630 (head b4e4f2436)

In `inv_coh_raw0`, `grpdk_try` now comes before `grpd_up_try`. `datum_target` is true for a level-k cell into a variable with a grpd_k datum as well as for cells over a grpd₁ datum. `grpd_up_try` propagates its error rather than falling through, so the other order would refuse such a cell, not accept it. The order chosen sends each cell to the route that has its datum, as `datum_inv_built` already did. Both routes build Inv and go through `datum_entries`, which is the only writer of `datum_named`. This is correct.

## Minor

- The vignette number clashed with PR 4625's 204. It is now 210, reserved in checker/README.md.
