# Honesty review: Λ on cells above dimension 1 (2026-12-23)

Branch `claude/rocq-r3-lam-cell-higher`, commit f558666a, `rocq/` only. Independent reviewer.

**Verdict: PASS.** No soundness problem and no axioms (`phi_natural` closed).

**What the reviewer checked:**
- Premises: Λ on cells keeps everything β has for higher Θ: `hi_ok`, `pure_sub`, `t_pure2`, `pc_premise`, `theta_ok`, and the target marks.
- Cell types: the minus end uses L = f and the plus end L′ = g, with the same corrections.
- The `corrects` argument does not depend on the map substituted for f, so it covers f and g.
- No index makes the rule `inv` (`no_verdict`, not a lift).
- The test (`BrepPhiHigherCells.v`):
  - D1's entries have dimensions 2, 2, 3, 3, 4, and the kernel checks that they are well formed;
  - swapping two cells is refused by a type mismatch;
  - "refused without the correction" fails `hi_ok`'s length check, not a typing check.

**Not tested:**
- f and g swapped;
- a correction of the right length that fails `corrects`;
- inv marks on a higher Θ;
- the refusal at D³;
- two composable 2-cells;
- non-identity θ or v;
- not-inv at a higher Θ.

**Minor issues, all fixed:**
- slow-checks.sh's timing header;
- a stale comment in BrepPhiExamples.v;
- the R3 row in archive/port-scope.md;
- an unneeded import in BrepPhiHigher.v.

`premerge.sh` in the diff is main's own file, unchanged.
