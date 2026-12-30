# Review of PR 4616: parallel 3-cells of a 1-truncated object are equal (vignette 191)

Reviewer: the thread "Review the checker's new features". Branch based on main c9164f416. No checker change; built at that base.

## Verdict

**It holds, and it can merge.**
- Every step is a checked term.
- Rocq agrees on every exported item.
- The proof's logical frame is simple, and the frame alone makes the author's points 3 and 4 harmless.
- What has to be trusted is that the coherences are true pastings. The side condition decides that, in both kernels.
- The note's point 3 from the review of PR 4612 (uniqueness of maps out of the collapse) is no longer needed: the proof never compares two 2-cells over V ⊗ I.

## 1. The frame

- `gp(z) := wab(gpar2(B, V, m, x, y, f, g, a, b))` **does not read z**. It is the 3-cell of type ≡ that m gives for the pair a, b.
- `g7 : gp(V, B, m, r) == r` has r, the bound variable, in its declared type, and the kernel checks the body against that type.
- `gpar3 := ws4(g7(r)) ; g7(r′)` gives r ≡ gp(r) = gp(r′) ≡ r′. The middle step is the same term on both sides.

**Point 3 (does r really appear at the end?).** It does, because the type of `g7` says so. Whatever `g1`–`g6` pass through, the last step `cubT(…, iv3(r, …))` must end at r itself.
- `cubT` is (con) on e : z ≡ z′ with z′ the free end, and its base is the property at z.
- `iv3(r, di, di)` is a coherence of type ≡ whose context has r as a variable. So no copy already replaced by gp can stand in for r.

**Point 4 (`h3` and its `gpar2` cells).** These cells only build the arrow before I that carries r. `iv4` and `ivE` are coherences that undo the whiskering by `ab2(k)` and `ab2'(k′)`. The only cell that has to survive is r, and the type of `g7` checks that it does.

## 2. `EE2`, `EE3` (point 2)

- `EE2` is (con) on eX : `ab2c(d) == X`, with X the free end. At the base X = `ab2c(d)` the goal is `gp(EE(e, ab2c(d))) == EE(e, ab2c(d))`. This comes from `gpE` with `EE0` (the ≡ form of E) and `EE1` (its value under `wab`).
- `EE3` gets d : F ≡ G from X by c at T (`c1e`), and gets eX from m at T (`gpar2`, since `ab2c(d)` and X are parallel 2-cells over T).
- So X is not assumed invertible: c makes it invertible, because a 2-cell between arrows of a 1-truncated object gives a cell of type ≡. Nothing is lost. The identification eX is only used as the end of a (con), so it holds for every X.

## 3. `cub` and the Gray directions (point 1)

- `cub` is a coherence of type ≡ between the cube of H along e, i2, i1 (`gcyl(gcyl(mcomp(H; e, _, _), i2), i1)`) and E of the 2-cell `th(H, i2, i1)`, moved (`mv3`, `al`) and whiskered (`j4`, `eRc`, `eSc`).
- The native side condition and the Rocq checker both accept it. Since a coherence of type ≡ has to pass (coh!) in both directions, this is the strongest check available that it is a true pasting.
- **Probe:** to make sure the directions are tested at all, I reversed the two cells it is built from. `tclR`, the reversed interchanger square, and `EER`, the reversed E, are both refused by the side condition ("𝔉(Δ) has no cell of this type"). So the lax directions in `tcl` and `EE` are the only ones that hold. `cub` is built from them.

## 4. `gpar2M`

`sq2U` and `gpar2M` apply ArrUnit at j = 0. The two end values are 2-cells over V, equal by m, and the cylinder is a 3-cell, so `gpar3` applies. That is m for [⟦D¹⟧, B], as the note says.

## Runs

- Native: all 1,673 items of 191, with its imports, are as expected.
- Rocq cross-check of 191 with a 300 s limit:
  - 548 items accepted by both and 4 refused by both.
  - No other verdict, and no item without an answer.
  - All 39 lets are exported.
- Probes: `tclR` and `EER` are refused, and a cast of `tcl` to its reverse is refused at the type.

## Open items and owners

None from this review. What remains is listed in the note: c for [⟦D¹⟧, B], then the pullback step. It stays with the author thread, "Build truncation and groupoid closure constructions" (S94).
