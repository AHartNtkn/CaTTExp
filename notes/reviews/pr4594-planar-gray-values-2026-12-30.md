# Review of PR 4594 (planar values in the free Gray structure), with PRs 4593, 4596 and 4597

Reviewer: the thread "Review the checker's new features". All four PRs come from "Build inverses of squares" and were already merged when reviewed. Read at:
- 4593: merge 1f90babb1
- 4594: merge ee58c7c4f
- 4596: merge 67a22c8eb
- 4597: merge c3b8ac39c (psn.rs read as it is on main)

## Verdict: all four hold. Nothing blocking.

- **PR 4594.** The new computation follows the rule. A value is now the cell of 𝔉 on the chain of shapes, given by its top generators. It is compared with the search that gray.rs already uses for ordinary contexts.
  - I found no way for it to identify cells that the kernel keeps apart.
  - The `is_pasting` check on the chain context is needed, for the reason the thread gave (vignette 124). Without it, 124:60 is accepted.
- **PRs 4593, 4596, 4597.** Each inverse is built from checked heads (`gen_head` runs `check_head`) and typed instances (`coh_at` runs `infer`).
  - `inv_l` and `inv_r` are defined as |c⁻¹| from the built c (`cohinv.rs`, `des`). So the native kernel type-checks the built terms, and the second checker checks them again.

## PR 4594: the computation against the rule

The planar case of (coh) asks for exactly one cell of 𝔉(Δ), the free Gray structure on the chain of shapes, between the values of the two ends of the type. The new `dev_tm` computes the value of a term as its top-dimensional chain, a set of generators. Each generator is one entry for each shape it runs over.

**Why comparing top chains is enough.** The kernel has already checked the type, so the two ends s, u are parallel cells. 𝔉(Δ) is loop-free, since it is a Gray tensor of pasting schemes. In Steiner's description, a cell is fixed by its source together with its top chain. A cell from s to u is therefore the same thing as a 0/1 chain w with ∂w = top(u) − top(s), which is exactly what `cell_between` searches for. The lower boundary isn't needed in the comparison, because the kernel's typing fixes it.

**Each case of `dev_tm`**, checked against what the value of that term is in 𝔉:
- **A variable** is one generator.
- **A map** is the tuple of its spine nodes. That is composition of 1-cells along the chain.
- **A cell of type ≡** is an identity, so its top chain is empty. This is SC.
- **A cell whiskered by maps** (`mcomp` with its one cell argument, or the canonical whiskR/whiskL in gap 0) gets the spine nodes before and after it in each generator. In the Gray tensor, α whiskered by g is α ⊗ g. `infer_mcomp` allows at most one cell argument, so no second cell is dropped.
- **A coherence** is the one cell w of its own type, carried along its arguments. Each generator ⊗ᵢ vᵢ becomes ⊗ᵢ ⟦σ vᵢ⟧. If some ⟦σ vᵢ⟧ is an identity, that generator contributes nothing in this dimension, and the code does the same. The final sort and dedup would merge two generators that land on the same tuple. In a loop-free basis every cell's chain is 0/1, so that never happens for a real cell.
- **Slot heads with no stored w** are identities. I checked where `slot_heads` is filled:
  - check.rs:1497 is the (SLOT-coh) bare form, whose context has no cells.
  - slotcell.rs:239 is the case where s and u have the same image.
  - The operation case, slotcell.rs:193 and check.rs:1461, has dimension 1 and is caught earlier by the map branch.
  - Mixed heads go through their contraction.

**Probes** (new build next to the build before 4594):
- Three shapes, interchange of the outer and inner cell (`ich13`, `ich12w` whiskered by the third shape, `ich23`): accepted, and each reverse is refused with "𝔉(Δ) has no cell of this type. The reversed type is accepted."
- In gap 0, the interchanger's direction is the opposite of the one without a gap, as S127 says. That holds consistently for the canonical whiskers and for the same coherence written out.
- The unit case `mcomp(h; _, m) -> mcomp(h; _, m)` for a 3-cell m is accepted.
- Contexts with two parallel cells at one vertex are refused as non-pasting.

**The corpus**, every `vignettes/[0-9]*.ktt`, before and after 4594: 139,701 items each. Only three items change, all in 183 (lines 148, 152 and 171: FAILED → ok, the new y-of-dimension-3 cases). Nothing outside 183 changes.

**The old code is gone.** `slot_l`, `wh_heads`, the unit and identity clauses and `note_whiskering` were all removed (about 430 lines), and nothing reachable still uses them. So the legacy-code rule is met.

## `is_pasting` on the chain context: the reason holds

The vertex loop of `check_slot_cell_head` calls `vertex_ps` only for vertices where s and u have the same node. Those are the vertices it drops or reads as one node. A vertex whose cells are kept is never checked by `vertex_ps`. Its shape is checked only by `is_pasting(c0)` on the chain context, which is a wedge of the kept shapes, so it is pasting exactly when each kept shape is.

I commented that line out in a scratch build. Vignette 124 then has exactly one change: **124:60 `into`** (cells n : e → e′ and m : k → e′ at one vertex, so two cells into e′) goes from "rejected (expected)" to "ACCEPTED (expected rejection)". So the check is load-bearing, and its reason is the one the thread gave.

Minor, M-1: the comment above the vertex loop says the context is pasting "by the checks above and `vertex_ps`". The kept vertices are in fact covered by the later `is_pasting(c0)`, and a comment there would say so. Its error message names chain entries ("entry 6 must go from the dangling variable to entry 5") rather than the user's names.

## PR 4593 (y ⊗ t for a pseudo t of any dimension)

- `psn.rs` builds `box_at`, `wmap`, `wh` and `comp_any` as coherence heads by `gen_head`, which runs `check_head`. It moves between equal readings with `sandwich`, whose S-conjugation head is also checked, and returns entries built from `ps_inv` / `inv_with` / `sconj`.
- No new rule, no label, and nothing is trusted unbuilt.
- The corpus before and after 4593 changes only 183 (lines 118, 126 and 136). The four other changes between 7c3a28229 and b07af56da (04:128, 181:36/48/54, 21:235) come from PR 4592, which landed in the same span: they are already there at 1f90babb1.
- Probes, all refused as they should be:
  - Ps(m) does not invert m itself.
  - Ps of another modification m2 does not give the cube at m.
  - Ps(a) of the earlier factor does not give it.
  - Ps(n) of a 4-cell does not give the cube below.
  - Ps(m), Ps(m′) do not give the 4-cell tess.
  - Ps(a), Ps(a′) do not give the cube of a 3-cell before b.

## PRs 4596 and 4597 (composite t, interchangers in t, coherences over y and the cells of t)

- These follow the same pattern: `psn_comp_inv`, `part_inv`, `row_inv`, `several_inv` and `interchanger_inv`, all built from checked heads.
- The case "before an interchanger, the first cell pseudo" rests on a ⊗ (b ⊗ c) being (a ⊗ b) ⊗ c. The inverse is a built term that both checkers accept, so the kernel takes nothing on trust there.
- Probes on main:
  - Three modifications in a row with the middle one not pseudo: refused.
  - Side by side with Ps on a different parallel cell: refused.
  - Three in a row, all pseudo: accepted.
- Vignette 183 on main: 129 items, 0 failed.

## Rocq cross-check of vignette 183

| At | Accepted by both | Other verdicts |
|---|---|---|
| 4594 | 797 | none |
| 4596 | 1,092 | none |
| main (4597) | 1,297 | none |

At 4594, 183:171 had no answer within 60 s. Run alone, it is accepted in 62 s and 49 MB.

## Corpus on main

Main (c3b8ac39c, with 183 as on main) against 4594 (ee58c7c4f): 139,732 against 139,701 items, 180 failures each. The only differences are the 31 new items of 183, parts 6 and 7, and every one has its expected verdict. Nothing else changes.

## Open items

- **M-1** (comment and message at `is_pasting(c0)`): checker thread, minor.
- **S94 rows** (y of dimension above 3; interchangers in a t of dimension above 3): stay with "Build inverses of squares", as the PRs say.
