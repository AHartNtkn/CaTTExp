# Review of PR 4052: cones by default (item 4, slice 3)

I reviewed the PR head against origin/main using a three-dot diff, built it in a worktree, and ran the whole corpus in both modes.

**Verdict: passes, with no findings.**

## What was run

- **Default mode (cones):** every vignette passes.
- **`KLIM_LEGACY=1`:** only 75 fails, and that is its (T-lim) check, by design.

## (1) `check_slot_head` descending through ≡

The bare (SLOT-coh) form only accepts a context of objects and nodes, with no cell entries and no marks. In the free planar multicategory on such a context, each hom is discrete: two maps are either equal or not. So above the lowest maps, every parallel pair of the type's boundaries is joined by an identity, and that identity is invertible. An ≡ there is inhabited exactly when the corresponding → is. Equal images at the lowest maps also make s ≡ u sound.

The side condition still looks at the lowest maps and at full use, and `slot_allowed_ty` already let ≡ through. So treating `Ty::Eqv` like `Ty::Arr` in the descent is sound for the bare form. Cell entries still go to `check_slot_cell_head`, which this change does not touch.

Tests over vignette 43's heads:

| Head | Type | Result |
|---|---|---|
| e1 | `mcomp(f; id, id) == f` | accepted |
| e2 | `unitr(f) == unitr(f)` | accepted |
| e3 | `e1(f) -> e1(f)`, a → over an ≡ | accepted |
| e4 | `vcomp(unitr, unitl) == vcomp(unitr, unitl)` | accepted |
| b1 | `mcomp(f; a, b) == mcomp(f; b, a)` | refused (different images) |
| b2 | `f == g` | refused (different images) |
| b3 | `e1(f) -> e1(f)` with an extra unused g | refused (full use) |

The generated head `refl_any` (grpd2.rs), x ≡ x at any arity and depth, is an instance of exactly this case.

## (2) Label reads on cone paths

The PR's additions to cone.rs, grpd2.rs, cohinv.rs, fill.rs and insert.rs read no marks. They have no `has_mark`, no `obj_marks` and no `given` or label lookup. The only reads at cones are the two the audit names:

- **`(T-lim) at a cone`.** On vignette 75 and on my test, the audit reports `legacy 1 × (T-lim) at a cone` and `legacy 1 × LamC (cone)`.
- **`LamC (cone)`.** At a discrete `Lim{…}`, which is now a cone:
  - With grpd 1 legs, `inv_l(t)` of a cell into the product is accepted, and the audit names it `(T-lim) at a cone`.
  - `inv_l(LamCU(…; p, q))` with p and q both inv is accepted, and the audit names it `LamC (cone)`.
  - The same with q not inv is refused with `(DES) needs … inv`.

Vignette 45's audit shows only the two FULL `Cm` reads from before. η at a product is built, and η⁻ at a product is (DES).

## Note, not a finding

Vignette 45's old `id3` claim said η_f *is* LamCU of the β cells. That claim is gone, and the comment says so: the new check only shows that LamCU of the β cells has η_f's type. The two terms are not linked by any cell. A later slice could add the comparison η_f ≡ LamCU(β⃗) by (unit), with uniq at the identity, if anything needs it.

The scratch file `zz-5a.ktt` is removed from main by this PR.
