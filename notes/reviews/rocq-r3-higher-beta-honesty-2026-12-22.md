# Honesty review: BREP-β above dimension 1 in the Rocq kernel (2026-12-22)

Branch `claude/rocq-r3-higher-beta` (commit fb7a5812), `rocq/` only. Independent reviewer; the thread "Encode BREP at general diagrams and its inverse laws" wrote the code.

**Verdict.** No axioms, admits or soundness holes. The soundness argument for the correction data holds in substance. Three fixes were needed: β's coverage was overstated, one comment described PC(Θ) wrongly, and one negative test is missing.

1. **Axioms and obligations: PASS.** `infer_term_sound`, `kernel_type`, `kernel_conservative`, `phi_natural`, `phi_ranked` and `phi_results_typed` are closed under the global context. No `Admitted`, `admit`, `Axiom` or `Parameter` in the changed files. The theorem statements are unchanged; the new lemmas `u_pc_premise` and `pc_premise_bound` are genuine.
2. **Refactor: PASS.** `TopFillerCore.v` is a verbatim move of `TopFiller.v`'s generic part (imports changed, `kernel_filler` stays in `TopFiller.v`). `Cells.v` is exactly the section removed from `Lid.v`, which re-exports it.
3. **Soundness of `corrects`: PASS; comment FAIL.**
   - Why it holds: `pc_premise` fixes each datum's type. A pure (var/coh) term has no free variable above its own dimension, so its top chain is k·p_t with k ≥ 1. The boundary forces k = 1. A strong Steiner complex fixes a cell by its chains, so relative coherence (spec §5.1) applies. Whiskerings, identities and degenerate coherences do not get past this. `q_α ∗₂ id` passes and β is typed with it.
   - FAIL: "PC(Θ) is the join of D¹ with Θ" is false. It is Cone(Θ; c) with D¹ glued at c, a closed subcomplex of D¹ ⋆ Θ. It is still strong Steiner, so the conclusion stands.
   - The motivating example (q_f ∗₁ (q_x ∗₀ α) has q_g's type) is about a computed component, so it is an analogy only. The real case is D³ with γ : α ⇛ α′.
4. **Coverage: FAIL (overstated, not unsound).** "β for higher pasting Θ" is too broad. `beta_cyl` is junk-free at the 2-cell and at two 2-cells composable either way. At D³ the top cylinder entry is junk: the filler needs an opposite, which BrepPhi passes as junk. So β at γ is always refused there.
5. **Rule wiring: PASS.**
   - Low-dimensional Θ: `qs = []` and the filler is `k1`, so behaviour is unchanged.
   - Higher Θ: pasting, the count of corrections, purity and `corrects` are checked; `pc_premise` is a premise at every j.
   - β's L uses Λ's index without qs.
   - The template substitution agrees with `precomp_ctx`'s layout.
   - Λ on cells forces qs empty, as described.
6. **Examples: mostly PASS.**
   - The checks test what their comments say.
   - `beta_needs_correction` is refused by the count, and `beta_wrong_correction` by the typing premise.
   - Missing: an end-to-end refusal of a well-typed datum that is not a correction. None exists at the 2-cell Θ, and one would need D³, where β's top component is refused anyway.

## Fixes applied

- `BrepPhi.v`:
  - The comment above `corrects` now describes PC(Θ) correctly, gives the chain argument (k = 1), and gives the D³ case as the real use of the condition.
  - The header limits β above dimension 1 to pasting Θ whose cylinder needs no opposite-built filler, and names the checked cases and D³.
- `BrepPhiHigher.v`: `cylinders_covered` checks that the cylinder context is junk-free at the 2-cell and at two composable 2-cells, and that D³ has junk.
- The missing test waits on β at D³, which needs those fillers. It is open in ledger S86, owner "Encode BREP at general diagrams and its inverse laws".
