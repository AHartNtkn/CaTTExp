# Honesty review: `archive/agda/src/CaTTExp/Schemes/ConjLid.agda` (PR 1761), the bicategorical shadow of Lemma F

*Thread "Check the DJ over L derivation", 2026-12-22. Reviewed at the PR's head (branch `claude/project-thread-7o3gy9`).*

**Verdict: PASS WITH FIXES.** The file type-checks with `agda --safe` here, in Agda 2.7.0.1, in about 39 s. It has no postulates, no pragmas, no options, and a self-contained Prelude. The header claims nothing that is not proved. The fixes are about saying what the shadow *cannot* test, and about how strong the model is.

## Checks

1. **Header against the proofs.** Each item listed as PROVED is a definition or proof in the file:
   - `kelly` is derived from `pent` and `tri` through `I◃-faithful`.
   - `adjust` and `zig` are proved.
   - `ψ` is proved.
   - `lidF₁` and `lidF₂` are proved, with fillers.
   - `lidF₂-inv` is proved.
   - `colidF₁` and `colidF₂` are proved through `op`, and `op B` is built and checked as a `Bicat`.

   `Equiv` really is bare bi-invertibility data: uˡ and uʳ with no relation between them. The NOT PROVED line, covering m ≥ 3 and the generic RC contexts, is accurate.
2. **The `Bicat` fields are a bicategory's axioms and no more.**
   - ≈ is an equivalence relation and a congruence.
   - Vertical composition has its unit and associativity laws.
   - Whiskering is functorial (`▹1`, `◃1`, `▹·`, `◃·`), and interchange (`xch`) holds.
   - The associator and unitors come with two-sided inverses up to ≈.
   - The associator is natural in each variable (`a₁`–`a₃`), and so are the unitors (`l-n`, `r-n`).
   - `tri` and `pent` hold.

   No field asserts strictness, invertibility of all 2-cells, or any triangle for an equivalence. Reading ≈ as "an invertible 3-cell exists" is consistent with the m = 2 conclusion, whose filler is an `inv` 3-cell.
3. **ψ follows step 3 as repaired (G1), without fullness.**
   - `ψ` is G ≈ G · (coact ; u ◃ act λ′), by `zig`.
   - That is ≈ coact ; u ◃ (u⁻ ◃ G) ; u ◃ act λ′, by `coact-n`, the action of ρ⁻ˡ with no inverse cylinder.
   - Then `Φ` and `cancel zig`.
   - `lid` and `Φ` use `act λ′` and its inverse. Neither uses `pre`.

   `pre`, which is fullness of u ◃ –, is used exactly once, to define λ′ := pre(target). As the author says, that is the correction of λ₀. `pre-eq` uses only faithfulness of u⁻ ◃ – and epi/mono, which hold for any equivalence.
4. **The model is a valid bicategory.** One object, Bool under xor as 1-cells, and 2-cells labelled by ℕ under +, with ≈ being equality of labels. All fields are proved. u = true is a non-identity equivalence, F has label 1 and is not invertible, and the lid is computed (label 1, not invertible). So the hypotheses can be satisfied, and the lemma does not trivially return invertible cells.

## Fixes

- **H-1 (scope of the shadow, header).** At m = 2 the boundary of B is a pair of objects, so the claim of step 3 that τ joins the boundary cylinder to the identity "at every face of B at once" does not come up. It first matters at m = 3. The file checks the algebra of step 3 (`coact`, `zig`, `ψ`), not that claim. Say so in the header. Without that sentence, a reader could take PR 1761 as evidence for exactly the point the note's author flagged as weak.
- **H-2 (G2 in the shadow).** The header says that `zig` "is where the comparisons of G2 are used". In the file those comparisons are the bicategory axioms `a₁`, `a₂`, `pent` and `tri`, assumed by the record. They are not RC comparisons on generic cylinder contexts. Reword: "where the comparisons of G2 are used, as bicategory axioms (hypotheses here)".
- **H-3 (strength of the model, optional).** In the ℕ model every invertible 2-cell has label 0. So the associator, unitors, λ₀ and ρ are all trivial, and the triangle holds for λ₀ already. The model does not show that the correction λ′ does any work, and `kelly`, `adjust` and `zig` are vacuous there. A model with nontrivial invertible 2-cells (labels in ℤ) and an equivalence whose λ₀ fails the triangle would do that. It could check `adjust` against the uncorrected λ₀. This is a suggestion only. The current model is a fair satisfiability check, and the header claims no more for it.

With H-1 and H-2 applied, the PR can be merged.
