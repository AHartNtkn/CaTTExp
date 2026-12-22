# Check of the relative version of Lemma Tr (b) (filler vertical over B)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the coordinator's request. Text: `grpd-datum.md` §4.1, "The relative version" (PR 1733), by "Prove the whole kernel sound". By argument. Independence: the lid lemma it runs is mine, and "Check the DJ over L derivation" is reading that one.*

**Verdict: correct with fixes, applied to the note.** The plan is right: move along b, then run the absolute proof in the slice over B′. Two definitions were mistyped for n ≥ 0 (V1, V2), and three steps needed their reason (V3–V5).

- **V1. The base map of the slice hom.** The text takes the fibre "at p ∘ u₀". For n ≥ 0, u₀ is a cell of level n + 1 and not a map, so this has no meaning. The base map is the projection r : P^B(X) → B of the pullback. At n = −1, u₀ = π₁ and p ∘ π₁ ≅ r, so the two agree there.
- **V2. "Parallel pairs with the same image."** The formula P(X) ×_{P(B)} B is right, and the gloss is not. Two cells with the same non-identity image in B are not a point of it. Its points are the *vertical* pairs, whose image is constant. The pullback and the fibre must be pseudo, with `inv` comparisons.
- **V3. Step 1 also changes the universal pair.** The equivalence k : P^{B′}(X) ≃ P^B(X) carries u₀^B to u₀^{B′} only up to lim's β. So the filler over B′ is the lid of fill_p ▹ k along these β cells, in the slice hom. The lemma of step 2 is needed here already.
- **V4. Only e is needed in the slice, and no triangle.** Put the structure cell of the inverse as q̄ := (p′ ▹ e)⁻ ; (q⁻ at x⁻). Then e is vertical by cancellation alone. That η is vertical too would need a triangle between η and e. The filler does not use η, so the claim about η is dropped.
- **V5. Why the lid lemma runs in H_{B′}.** H_{B′} is not a hom of the kernel. Its m-cells are pairs (z, ζ), with z a cell of 𝒦(W, X′) and ζ an `inv` cell from p′ ▹ z to the identity, over the ζ's of the boundary. The lemma needs four operations on pairs:
  - *Composites and whiskers:* p′ ▹ (z ; w) ≅ (p′ ▹ z) ; (p′ ▹ w) ≅ 1.
  - *Inverses with their λ.* It is not enough that c⁻ is vertical. λ must be vertical for the same ζ_{c⁻}. Define ζ_{c⁻} as p′ ▹ c⁻ ≅ (p′ ▹ c⁻) ; (p′ ▹ c) ≅ 1, by ζ_c and p′ ▹ λ. Then λ is vertical by construction. The text's (p′ ▹ c)⁻ ≅ 1⁻ ≅ 1 gives some ζ, and with it λ need not fit. The lemma uses λ and never ρ, so no triangle is needed.
  - *Coherences,* because whiskering by p′ preserves them up to `inv` coherence.
  - *Gray cells of e with a vertical cell c:* p′ ▹ (c ⊗ e) ≅ c ⊗ (p′ ▹ e) ≅ c ⊗ σ, where σ is the `inv` structure cell that e lies over. This is the comparison between the structure cells at the two ends.

  A pair is `inv` as soon as z is.

**n = −2.** The point becomes a section. ctr′ := x ∘ ctr ∘ b⁻ : B′ → X′, with p′ ∘ ctr′ ≅ b ∘ p ∘ ctr ∘ b⁻ ≅ b ∘ b⁻ ≅ 1. The text did not say this.

**Consequence.** With (c) for the relative `grpd` datum, the relative ⋆^{≤n} transports along every such square, for n ≥ −2, at argument level. This is condition (d) for `trunc` over a base in `kernel-soundness.md` §39.2 F2 and §39.4. It is relative to the lid lemma, whose independent reading is in progress.
