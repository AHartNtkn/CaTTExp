# Review: P-cart from C1′ (§16.6) and the cone-collage plan (§16.7) in `dj-over-l.md`

Independent check, 2026-12-22, of PR 1255.

**Verdict.**
- **§16.6 is correct at sketch level.** Step 4's generator claim holds once A, K and W are reduced to globes first (H1).
- **(L-inv) is true.** It is exactly round 2's *arrow test* (Response 2 §2), and it is reachable in house by the same induction as Lemma A (H2).
- **§16.7's plan is the right one, with two corrections.** The hom formula from the apex is a comma, not a product (H3). The Lemma L analogue uses C1′ for the cone, not P-cart (H4).

## §16.6

**Steps 1–3: correct.**
- Step 2's pushout argument holds: ⊗ W is cocontinuous, so X[S⁻¹] ⊗ W ≃ (X ⊗ W) ⊔_{∐ Dⁿ ⊗ W} ∐ (Dⁿ_inv ⊗ W). Everything then rests on (L-inv).
- Step 3 is C1′ for A ⊗ K. C1′ holds for all A and W (`no-go-reexamined.md` §1), so this is fine.

**H1 (step 4).** "Cells α ⊗ ζ with ζ = κ ⊗ ω a generator" only makes sense for free objects. Reduce first.
- *Why the reduction is allowed.* Both sides of P-cart are separately cocontinuous in A, K and W:
  - × is cocontinuous in each variable because Cat_ω is cartesian closed;
  - ⊗ is cocontinuous in each variable because it is closed;
  - localisation commutes with colimits, because it is a pushout.

  So A, K and W may be taken to be globes. This is how Loubaton's proof of Prop. 3.1.3.2 starts.
- *The count on atoms.* For globes, the generators are Steiner atoms. The positive atoms of K ⊗ W are κ ⊗ ω with dim κ + dim ω ≥ 1, i.e. one of the following:
  - (κ positive, ω any): α ⊗ (κ ⊗ ω) = (α ⊗ κ) ⊗ ω ∈ I₁;
  - (κ an object, ω positive): α ⊗ (k ⊗ ω) = (α ⊗ k) ⊗ ω ∈ I₂.

  So I₁ ∪ I₂ is exactly the set of mixed generators of A ⊗ (K ⊗ W), and step 5's C1′ applies.
- *The order of localisation.* Step 4 localises the already localised (A ⊗ K ⊗ W)[I₁⁻¹] at the images of I₂, and these are P-cart's (α, 1_k) ⊗ ω. Say that the two localisations compose to the one at I₁ ∪ I₂, which is a pushout of pushouts.

**H2 ((L-inv): true, and reachable in house).** The claim is that Dⁿ ⊗ W → Dⁿ_inv ⊗ W is the localisation at the cells s ⊗ ω, for all ω. Transpose through the lax cotensor:
- maps Dⁿ_inv ⊗ W → Z are maps Dⁿ → [W, Z] that send the top cell s to an *invertible* n-cell of [W, Z];
- maps Dⁿ ⊗ W → Z that invert every s ⊗ ω are maps Dⁿ → [W, Z] whose top cell has invertible values at the objects of W and invertible mixed cells with every positive cell of W.

These agree exactly when "an n-cell of [W, Z] is invertible iff its values at the vertices of W and all its mixed cells are invertible". That is the **arrow test** of round 2, Response 2 §2, which is stated for L(A, Z) and O(K, Z).
- *In-house proof.* It is an induction on n through the hom formula of the lax cotensor: Cor. 2.3.24, in its in-house form Lemma A of §12.1. Equivalences in a pullback are detected on the factors, and the connecting factor carries the mixed cell. So (L-inv) is in house at the level of Lemma A.
- *Your suggested route does not apply.* C1′ applied to Dⁿ_inv is about Dⁿ_inv ⊗ W versus Dⁿ_inv × W, which is a different comparison. Use the arrow test.
- *Sanity check.* Dⁿ_inv ≃ D^{n−1}, so (L-inv) says that Dⁿ ⊗ W → D^{n−1} ⊗ W, the collapse tensored with W, is the localisation at {s ⊗ ω}. For n = 1, D¹_inv ≃ 1 and the statement is "D¹ ⊗ W with every e ⊗ ω inverted is W". That is right: with e and all e ⊗ ω invertible, everything collapses onto either end.

## §16.7 (plan)

- **Shape: right.** The total space is (X₀ × (1 ⋆ D^{k−1})) ⊔_{X₀ × D^{k−1}} X₁. It is glued along the transport action X₀ × D^{k−1} → X₁, i.e. the (k−1)-cell of Fun(X₀, X₁) that the k-cell's transport is. This matches Loubaton Ex. 4.2.3.12. Take the orientation of the join, 1 ⋆^{co} b in L, from `conventions.md`.
- **H3 (the hom from the apex is a comma).** Hom((e, apex), x₁) is not D^{k−1} × X₁(te, x₁). Its objects over δ ∈ D^{k−1} are the arrows t(e, δ) → x₁, so it is the comma D^{k−1} ×_{X₁} X₁/x₁ along δ ↦ t(e, δ), the lax slice pulled back along the transport family.
  - It is a product only when t(e, –) is constant.
  - *Counterexample at k = 2.* Take X₀ = 1, X₁ = D¹ = {0 → 1}, t_f(*) = 0, t_g(*) = 1, and α ↦ (0 → 1). Over x₁ = 1 the comma has objects (f, 0 → 1) and (g, 1₁). The product formula cannot express this.
  - k = 1 agrees with §15.
- **H4 (which lemma descends the piece).** The Lemma L analogue descends P_e's cone piece along A ⊗ (1 ⋆ D^{k−1}) → A × (1 ⋆ D^{k−1}). That is **C1′ with W = the cone** (C1′ holds for all W) together with §15.2's gluing argument. P-cart is not involved here. P-cart is used in C2's computation of pr*X over Dᵏ (§16.5 G3), where a cartesian factor X₀ × cone is already present and is then tensored with D¹.
- **Freeness and the remaining steps.** These carry over from §15, with B1 and B2 as before.

## Disposition

H1 (reduce to globes before step 4), H2 (prove (L-inv) as the arrow test via Lemma A), H3 (comma hom formula) and H4 (C1′, not P-cart, for the descent of the cone piece) go to the author thread.
