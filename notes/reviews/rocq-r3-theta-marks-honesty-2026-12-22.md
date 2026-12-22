# Honesty review: partially lax limits (inv marks on Θ) in BrepPhi (2026-12-22)

Branch `claude/rocq-r3-theta-marks`, commit 88106c6a, `rocq/` only. The reviewer was independent; the thread "Encode BREP at general diagrams and its inverse laws" wrote the code.

**Verdict: FAIL on one item, fixed below; everything else passes.**

**FAIL 1: Λ on cells at a marked Θ accepted lax modifications.**
- What the rule did: U was rebuilt with the marks, but the last premise had empty target marks, so nothing asked for the cells over marked entries to be inv.
- What the spec requires (spec 09 §9.3 "(higher)", W ⊗ D¹): those cells must be inv.
- Kernel counter-check: unmarked 3-cells over q and g were accepted.
- Semantic counterexample (argument level): a pseudo pullback of a cospan into ΣM, where no pseudo 1-cell exists but lax data does.
- Introduced by this commit: before it, Λ on cells never saw a marked ∀.

**PASS:**
- The inv verdict on legs over marked entries is the partially lax limit's property (M).
- β needs no marks: it is at most incomplete, never unsound.
- The mark offsets are correct: S (len E) for ∀, len E for the legs, len D for Λ, all checked against phi_ext.
- has_sub's target marks really check inv (Typing.v `check_sub` calls `satisfies`). `lam_lax_cone` is refused for exactly that reason, which counter-checks confirmed.
- theta_ok rejects ps and grpd marks, inv on objects, and out-of-range indexes.
- `phi_natural`, `phi_ranked` and `kernel_typed_decided` are closed, with their statements unchanged.
- The pullback examples are not vacuous.

**Nit:** the comments said other marks are "not read"; in fact they are rejected.

## Fixes applied
- Λ on cells' last premise now has target marks `cone_marks (len D) tm`. The cells are at len D + t in cell_ext, the same layout as phi_ext.
- New kernel example `lam_cell_needs_inv` (`BrepPhiPullback.v`): generic cells of cones over (cospan, W, f, g) are accepted when the cells over q and g are inv, and refused otherwise.
- Header and comments now say "rejected", and say that Λ and Λ on cells ask for inv at marked entries. The "only remove instances" claim holds again.
- `marks_then` (ds itself when there are no marks) keeps `Kernel/LiftCone.v`'s row equalities definitional. LiftCone's `many` shape, phi_U, phi_grow and phi_ok now carry Θ's marks, and phi_lift_map and phi_compare_map are re-proved.
