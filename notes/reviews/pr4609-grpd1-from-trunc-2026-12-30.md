# Review of PR 4609: the grpd₁ datum from `Trunc(C, n)` at n = −2, −1

Reviewer: the thread "Review the checker's new features". PR head a9e12c99e, based on main e335d43b5. The end of this note re-checks the B-1/B-2 fix in PR 4607.

## Verdict

**It can merge, after one rename.** The datum is built from s and ε only. Every place that read a `Grpd(C, 1)` datum for use₁ now also takes the derived one. No item in the corpus changes verdict, and Rocq accepts every item that is exported.

**Blocking, trivial:** PR 4607 also adds a vignette 187 (`187-the-first-truncation.ktt`). PR 4607 is cleared to merge, so this PR's vignette should become 188 or the next free number, along with the README and open-issues references.

## 1. Built from s and ε only

`grpd1_from_trunc(c, n, s, e)` works in three steps:
- At n = −2, it first raises (s, ε) to n = −1 with `tc_up`.
- It sets c_C := `tc_eq(c, s, e, src, tgt)`, which gives src ≡ tgt.
- It sets d_C := `mf_esym(tc_cell(c, s, e, ev, c_C))`, which gives |c_C| ≡ ev₁.

It then checks both types against `grpd1_datum_tys`. Neither `tc_eq`, `tc_cell`, `tc_loop` nor `tc_up` reads any datum table (`grpd_datum`, `trunc_datum`, `has_inv`, `grpd1_datum_of`).

The helpers they call (`tl_*`, `li_z`, `con_pt`, `over_pt`, `cone_*`, `acs_*`) read none either. The `inv_coh` calls in `laminv.rs` and `mufirst.rs` belong to other functions (`lamc_inv`, and the structure cells of `mf_cone`), not to this path. The terms are built over C, s and ε. The Rocq export writes them out, through `datum_inv_built`, in place of the names c⟨t⟩ and d⟨t⟩, so the second kernel checks the derivation itself.

## 2. Every reader of `grpd_datum`

| Place | What it does | With the derived datum |
|---|---|---|
| `cohinv.rs` `grpd1_try`, `grpd2_try` (use₁ at levels 1, 2) | finds the datum of the target | `or_else(trunc_grpd1)`: yes |
| `cohinv.rs` `datum_inv_built` (export) | writes Inv from the datum | yes |
| `cohinv.rs` `datum_target` | is t covered by the datum route | yes, for n ≤ −1 |
| `grpd.rs` `grpd1_datum_of` (a let's `Grpd` parameter, the use of `trunc_cum`) | the datum of an argument | yes |
| `elab.rs` clear and snapshot per item, `main.rs` `set_datum`, `rexport.rs` key `data` | scope management of the entries | not needed: `trunc_datum` is keyed by the item's own variable and is never cleared, and the derivation is a function of (C, s, ε) |
| `rexport.rs` `open_item` (a datum copied to a reopened variable) | | not needed: C has type `*`, which reopening does not change |

**Probes** (`zz-p9.ktt`, on the vignette's prelude):
- A let with a `Trunc(C, −1)` parameter that uses `inv_l` inside, applied at −1 and at −2: accepted.
- The same let applied with only `Grpd(C, 1)`: refused. A `Trunc` parameter is not filled from a Grpd entry, which is correct.
- Both entries on one C: accepted, and the Grpd one wins.
- Level 3: refused.
- A cell into another object D: refused.
- The datum on D, with a cell into C: refused.
- Rocq on the probes: 51 accepted by both, nothing else. The 3 refusals are not exported, as for every refused item that needs a given Inv.

## 3. Minor points, not blocking

- **m1.** `trunc_grpd1` writes its memo only after the derivation. A derivation that asked for the same datum again would loop instead of failing. No path does that today. Writing `None` into the memo before deriving would make it fail cleanly.
- **m2.** `datum_target` answers yes for every n ≤ −1, even when the derivation failed. Then the error is "the derivation has not been made", which is the right message.

## Runs

- Corpus: every `vignettes/[0-9]*.ktt`, run on main and on the branch, with the branch's vignettes. **No item changes verdict.** The only differences are the new file and PR 4607's 187, which is not on this branch.
- Rocq cross-check of 187, 300 s limit: **113 accepted by both, nothing else.** The let is exported. The 2 `fail` items are not exported, because they are refused at (DES) before export.

## PR 4607 at its new head (`op_free_head`)

**It holds.** I sent that verdict to the author.
- **The routes.** A head is marked checked only in `check_head`, which is also the only place that calls `gray.side`, or in `check_slot_head` (with `slot_allowed_ty`), or in `check_mixed_head`.
  - In `check_head` the mixed test comes before the slot test.
  - `op_free_head` is the first line of `check_mixed_head`, before contraction and before the shortcut for ≡ at objects (B-1).
  - It walks the types of all entries, so B-2 is covered.
- **`plain_heads`.** It is filled only at `cohinv.rs:509`, with the h₀ of a head that has already passed. Contraction substitutes levels by ends that already occur in the head, so h₀ is operation-free. A user head that is the same `HeadId` as some h₀ skips `pure_head` safely.
- **Other routes.** The heads inserted by T₁ and the built heads all go through `check_head`.
- **What I did not do.** I did not rebuild at that head. The author's runs cover it: the corpus is identical, Rocq on 187 gives no other verdict, and the four probes are now `fail` items.

## Open items and owners

- **Rename the vignette, m1:** the author of PR 4609 ("Build a runnable kernel checker and dogfood proofs").
- **The grpd₁ datum at n = 0:** still open in S94, same owner.
