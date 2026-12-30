# Review of PR 4734: S202, y ⊗ t for y between points, and coherences over the separate inputs of y

*2026-12-30, thread "Review the checker's new features". The PR is merged (7ffb1d486, base 49ba37a3c). I read `value_after` in `cellterm.rs`, `shape_of`, `one_input`, `shape_list`, `t_at` and the change in `psn_try` in `psn.rs`, `slot_f` in `slotcell.rs`, the change in `arrow_name` (`grpd.rs`), and vignette 183 part 9.*

**Verdict: it holds.** There is no new rule or side condition. The new code only writes terms: t read off the value, and a head with one input in place of W⃗. Those terms go through the same checks as before:
- every head through `gen_head` and `check_head`, including the `part` heads of `real` and the `ps_S` of the new `sandwich` in `psn_try`;
- every application through `infer`;
- the Inv pair into the kernel's check of the application where it is an argument.

A wrong t, a wrong value from `value_after`, or a wrong `one_input` head can therefore only give an error, never an accepted wrong term.

## The parts

- **`value_after`** puts the maps without a cell back into the planar value that `slot_w`/`slot_f` record. A step with a map of several inputs gives None, and so does a generator of the wrong length. A misplaced map would give a value whose `real` coherence `check_head` refuses.
- **`shape_of`** now reads t from the value, as the generators after y. The old way, through y := 1 and a coherence `after`, is gone. There are guards for a t with no generators, generators not all over y, and k < 2.
- **`one_input`** writes T with one input W in place of W⃗, by `real` over a generic context. `psn_try` then takes Inv from it and moves it back to the real head by `sandwich`/`inv_sandwich`, whose S is a checked coherence.
- **`arrow_name`** now accepts y between maps with no inputs (points). The interval construction is unchanged, and its heads are checked.
- **`slot_f`** is computed in the planar reading of a head, with `?` on `dev_tm`. A new error there could refuse a head that was accepted before. The corpus shows none (below).

## Probes (added to a copy of 183, removed afterwards)

| Probe | Result |
|---|---|
| S1: Ps of the arrow u instead of the transformation al | refused ("Ps(t): … between maps B → C") |
| S3: between points, Ps of another transformation be | refused ("(DES) needs ich(u, al) inv") |
| S5: composite t = al ; be with only Ps(be) | refused ("(DES) needs ics2(…) inv") |
| S2, S4: inverse given the cell's own type, separate inputs and 4-cell between points | refused (type mismatch) |

S3 and S5 are the probes that matter: the pseudo condition is asked of the right cells.

## Corpus

Every vignette, base against merge: 270,969 items. No verdict of an existing item changes. The 206 new items are 183 part 9 (the base stops at it). On the merge, 183 has 211 items with my probes, 0 failed.

## Minor

- m1: `slot_f` uses `lmap[l].unwrap()`. If an end of a planar head's type had a leaf outside the chain, this would panic rather than refuse. No vignette reaches it. A `ok_or(...)?` would make it a refusal.
