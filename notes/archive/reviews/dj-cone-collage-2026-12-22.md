# Review: cone-collage G-tot over Dᵏ (`dj-over-l.md` §16.9)

Independent check, 2026-12-22, of §16.9 (PRs 1267, 1268).

**Verdict.**
- **The self-check is right: the note is circular.**
- **Steps 1 and 4 also repeat §16.2's original slip.** The cone piece of P_e cannot be a product (K1).
- **Steps 2 and 3 are consistent with H4 and B1/L3, and the comma in step 4 matches H3.**
- **The G-tot over the cone is the relative Gray G₁-tot of §16.2** for B = D^{k−1} with trivial fibrations at both ends (K2). That special case is a finite, explicit instance of the cosieve lemma. It is concrete, but it does not avoid the lemma (K3).

## Steps 1–4 against H3/H4

- **K1 (step 1 and step 4's first bullet).**
  - *The base of P_e.* As in §15, P_e must live over the candidate total space Cone(t), with pieces X₀ × (1 ⋆ D^{k−1}) and X₁. It does not live over Dᵏ. Over Dᵏ its pieces would have to be fibrations whose fibres over the cone's base lie in X₁.
  - *The cone piece is not a product.* Its piece over X₀ × (1 ⋆ D^{k−1}) is not (e ↓ X₀) × (1 ⋆ D^{k−1}). Over a point (e′, a′) with a′ in the cone's base D^{k−1}, the point is identified with t(e′, a′) ∈ X₁, so its fibre must be the comma Hom((e, apex), t(e′, a′)) of H3, not X₀(e, e′) × cone(apex, a′). This is the analogue of §15 step 1, where the A × ⟦D¹⟧ piece was *glued* from a ↓ A and f*(fa ↓ B) along f_*. It is also the same slip that §16.2's correction fixed for the Gray cylinder.
  - *The fix.* The cone piece is glued over X₀ ⊗ (1 ⋆ D^{k−1}), from e ↓ X₀ at the apex and the pulled-back comma over the base, along t_*. It is then descended to X₀ × (1 ⋆ D^{k−1}) by step 2.
  - *Step 4's first bullet* holds only for a and a′ off the base.
- **Step 2.** C1′ with W = the cone (H4), plus Lemma L's gluing with the all-degree cocartesian hypothesis (L2): correct, once step 1's piece is the glued one.
- **Step 3.** Correct with B1 and L3, as stated.
- **Step 4's second bullet.** It is the comma of H3: correct. The third bullet is correct for a off the base.

## The self-check

- **It is right.** By DESC-univ over Dᵏ = (1 ⋆ D^{k−1}) ⊔_{D^{k−1}} 1, X ≃ X|_cone ⊔_{D^{k−1} × X₁} X₁. Here X|_cone is a fibration over the cone with fibre X₀ at the apex and X₁ over the base. Cone(t) follows by pasting only if

  X|_cone ≃ (X₀ × (1 ⋆ D^{k−1})) ⊔_{X₀ × D^{k−1}} (D^{k−1} × X₁),

  glued by (e, δ) ↦ (δ, t(e, δ)). That is again a collage statement. So DESC-univ moves the problem and does not remove it, exactly as over B ⊗ ⟦D¹⟧ in §16.2.
- **One more correction to the note.** Its suggestion that "the cosieve lemma holds whenever Z → ⟦D¹⟧ is cocartesian, so it is needed only for non-cocartesian Z" does not help here. The relevant Z is (B ⊗ ⟦D¹⟧) × X₀, and B ⊗ ⟦D¹⟧ → ⟦D¹⟧ is **not** cocartesian: Lemma P fails for (b, 0) → (b, 1), because Hom((b, 0), (b′, 1)) contains both paths and the Gray cell between them, which is more than B(b, b′).

## K2: the cone G-tot is a special case of §16.2

Use the join formula 1 ⋆ b ≃ (b ⊗ ⟦D¹⟧) ⊔_{b × {0}} 1, with the orientation of Loubaton's 1 ⋆^{co} b fixed by `conventions.md`. DESC-univ over this pushout reduces "G-tot over the cone" to the **relative Gray G₁-tot** over B = D^{k−1}, with
- E₀ = D^{k−1} × X₀ and E₁ = D^{k−1} × X₁, both trivial fibrations;
- transport (δ, e) ↦ (δ, t(e, δ)).

That transport is not cocartesian unless t(e, –) is constant. §16.2 S1 shows the relative Gray G₁-tot for **any** t at citation level, so the cone G-tot holds at citation level too.

## K3: is it easier than the cosieve lemma?

- **Only in being concrete.** With trivial ends, the cosieve-pushout hom formula (§16.2 S3) becomes

  Hom_T((δ₀, 0, e₀), (δ, x₁)) ≃ ∫^{δ′} (B ⊗ D¹)((δ₀, 0), (δ′, 1)) × B(δ′, δ) × X₁(t(e₀, δ′), x₁).

  The X₀ variable has already collapsed by co-Yoneda: ∫^e X₀(e₀, e) × X₁(t(e, δ′), x₁) ≃ X₁(t(e₀, δ′), x₁). What remains is a coend over the **globe** D^{k−1}, whose Gray-cylinder homs are finite and computable by Steiner.
- **What that gives.** A checkable special case, and a natural target for an in-house proof or an Agda/script check at k = 2. It is still an instance of the cosieve lemma, with the lemma's coend, and not a way around it.
- **Recommendation.** Prove the cosieve-pushout hom lemma once, for the shape Z = (B ⊗ ⟦D¹⟧) ×_B E₀ that both §16.2 and §16.9 need, and derive the cone case from it. Meanwhile, cite S1 for both.

## Disposition

K1 (glue the cone piece; restrict step 4's first bullet), the self-check confirmed, the correction to the "cocartesian Z" remark, and K2/K3 (the cone case reduces to §16.2's lemma, which should be proved once) go to the author thread.
