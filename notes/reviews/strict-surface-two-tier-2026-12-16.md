# Independent check of `strict-surface-two-tier.md` and of Lemma 1.3 of `surface-conservativity.md` (two-tier L)

*Thread "Check strict surface conservativity", 2026-12-16. I did not write either note. Sources read: `strict-surface-two-tier.md` (PR 1016); `surface-conservativity.md` §1.2, Lemma 1.3, §2, §3 (Theorems A, B, C, Corollary 3.4); `lax-sc-completeness.md` Lemma 4.2 and Theorem 1 with `archive/reviews/lax-sc-theorem1-2026-12-16.md`; the Gray relative-coherence answers r1 (Parts IV, VII §6) and r2 (Parts II, III, IV, VI, XV) with their verification notes; `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`; `archive/agda/src/CaTTExp/Surface/{Conservativity,Generated,ImageCatt}.agda`.*

## 0. Verdict

**The note's conclusions hold, with four repairs, all made in this PR.** None of them changes a stated result once the definitions are read as intended. One of them (R1) is a real error under the literal wording of the definition of ≈_S, and another (R2) closes the step that made Lemma 1.3 "argued".

| Point | Verdict |
|---|---|
| Lemma 1, clause (i): words equal in the free {A, U, I⁺}-algebra have equal 𝔉-images | **correct**. Every law in the set holds in 𝔉(Δ): at cut 0 the only operations on positive cells are whiskerings by 1-cells, which are enriched composition with a 1-cell (strict ω-functors, strictly associative and unital); at cuts j ≥ 1 everything happens inside one hom ν(K), a strict ω-category. The image map from typed words factors through the free algebra by its universal property |
| Lemma 1, clause (ii) | **correct**. A cell of ν(K) with ∂⁻ = ∂⁺ has a top chain x with ∂x = 0; in a loop-free basis a nonzero non-negative cycle is impossible (take a basis element b of supp x minimal in the loop-free order; some e ∈ supp ∂⁻b must be cancelled by ∂⁺b′ for some b′ ∈ supp x, so b′ < b). So x = 0 and the cell is an identity |
| Lemma 1, closure step | **gap, repaired (R1, R2).** The step cites Lemma 1.3 for "≡_𝔉 is a congruence stable under substitution". As written that fails on raw terms (junk values), and under the literal "stable under substitution" (any raw substitution) the lemma itself is false: see R1. With substitution closure over well-typed substitutions, R2 gives the proof |
| Downward closure | **correct for inhabitation conservativity only** (R3); it also needs the two surfaces to accept the same heads, which is Lemma R4 below |
| Theorem 2 (a) from Corollary 3.4 | **correct, in the elaboration sense (Definition 2.2)** (R3). Hypotheses: (E), (SC) by R2 and R4; (Inv), (Dim), (W) as the note says (linear-tree whiskerings are operation-case heads whose total cell is the strict composite; strict unitality gives the unit law); dim Δ ≤ dim A in both cases; EL at pasting contexts with identity-image witnesses is Theorem 1 of `lax-sc-completeness.md` (independently checked) |
| Theorem 2 (b) | **correct**. r2 Part IV states ELid for global term dimensions 0, 1, 2 in every finite L-context, for the variable-form rule and against the free Gray-enriched 𝔉; r2 counts dimension globally, as the note does. With (a), n = 3 |
| Theorem 2 (c), the equivalence | **correct.** r2 Part III, Corollary 4.2 with Theorem 4.3 (every free Gray hom of a finite context is equivalence-rigid): for every finite Δ, ELid in all dimensions ⟺ FULL ⟺ η_Δ ∈ W_O |
| Theorem 2 (c), globular case | **correct.** r1 Part IV: every positive variable has variables as source and target, equal allowed; FULL in every dimension, hence ELid (lift the identity cell) |
| Theorem 2 (c), one-cut case | **correct.** r1 Theorem 6.6: B₀ = U ⊔ V with no edge V → U, every added variable from U to V, attaching terms arbitrary, F(Δ) strong Steiner on the declared variables. It states EL and FULL; FULL in every dimension gives ELid, so the r1 "EL ⇒ ELid upgrade" premise is not needed here (the note's remark about it is harmless) |
| Theorem 2 (c), cocone case | **correct with a qualifier, added.** r2 Part XV covers the canonical cocone on ΣΘ and its relative n-cylinders with *arbitrary* weak attaching terms for the a-to-X generators (with the stipulated full Gray atomic boundaries) and the *standard* b-to-X parameter family |
| Remark 1 | **correct**: r2 Parts VI–VII give EL₄ (so ELid₄) failing at (x, y; f; A : 1_f → 1_f), with ELid₃ holding there; failure of EL₄ blocks even inhabitation conservativity through dimension 5 |
| Corollary 3 | **correct in the inhabitation sense** (the sense of the S65 prompt) |

## 1. Repairs

**R1. "Stable under substitution" must mean well-typed substitution.** With closure under arbitrary raw substitutions, ≈_{U} already identifies identities on different objects. Over Δ = (a, y : ⋆, x : a → y) the unit laws give x ∗₀ 1_y ≈ x and 1_a ∗₀ x ≈ x. Substitute raw σ₁ = (a ↦ q, y ↦ z, x ↦ 1_q) in the first and σ₂ = (a ↦ q, y ↦ z, x ↦ 1_z) in the second, over Γ = (q, z : ⋆): 1_q ∗₀ 1_z ≈ 1_q and 1_q ∗₀ 1_z ≈ 1_z. So 1_q ≈ 1_z, two typed terms with different images, and Lemma 1 is false under that reading. (Whether this breaks conservativity was not checked; it is not the intended relation.) The intended reading, used in `surface-conservativity.md` (E) and in `Surface/Generated.agda` (`g-sub` takes Γ ⊢sub σ ∶ Δ), is closure under well-typed substitutions. Wording fixed in `surface-conservativity.md` §1.2, the S65 outbox prompt, and the note.

**R2. Lemma 1.3 (E) on raw terms, proved.** Theorem A's (E) is a congruence on *raw* terms (`Conservativity.SurfaceEq` has unconditional fields), and image equality with a junk value is not one: a raw substitution can turn an ill-typed term into a typed one, so junk-equal terms can become image-different after substitution. The fix is a relation that is a raw congruence and coincides with ≡_𝔉 on typed terms.

*Definition.* Evaluate raw terms partially. For a strict Gray-enriched category M and a partial assignment v of cells of M to variables:
- ⟦x⟧_v = v(x);
- ⟦coh_{Δ, t → u}[σ]⟧_v: defined when Δ is a pasting context, the images ⟦t⟧, ⟦u⟧ in 𝔉(Δ) (at the generic assignment) are cells with ⟦t⟧ = ⟦u⟧ or (⟦t⟧, ⟦u⟧) = (∂⁻τ_Δ, ∂⁺τ_Δ), and the values w(x) := ⟦σ(x)⟧_v are all defined and form a Δ-diagram (w(x) has boundary ⟦A_x⟧_w). The value is w_*(1_{⟦t⟧}) in the first case and w_*(τ_Δ) in the second, w_* : 𝔉(Δ) → M the Gray functor given by freeness. (The two cases agree when both apply, by rigidity, clause (ii) above.)

A *Γ-valuation* is a total assignment on Γ's variables with v(x) defined and of boundary ⟦A_x⟧_v. Set Γ ∣ t R u iff ⟦t⟧_v ≃ ⟦u⟧_v (both undefined, or both defined and equal) for every M and every Γ-valuation v; types are compared componentwise.

*Facts.*
1. For a typed t over Γ and a Γ-valuation v, ⟦t⟧_v = v_*⟦t⟧ (induction on the derivation; the case value above is the accepted head's cell, since the head value is identity iff ⟦t⟧ = ⟦u⟧). Taking M = 𝔉(Γ) and the generic valuation: **on typed terms, R is exactly ≡_𝔉.** The same holds for surface-typed terms of any surface whose ≈ is inside ≡_𝔉.
2. R is an equivalence, a congruence for `arr`, and a congruence for `coh`: the head value depends on A only through its generic images over Δ, which R_Δ fixes (the generic valuation is a Δ-valuation), and the arguments enter only through their values. No use of Lemma 4.2 is needed here; the case is read off ⟦t⟧ = ⟦u⟧, not off Var.
3. ⟦t[σ]⟧_v ≃ ⟦t⟧_{⟦σ⟧_v} for every raw t and σ (induction on t; evaluation is strict in the variables that occur). If Γ ⊢ σ : Δ and v is a Γ-valuation, ⟦σ⟧_v is a Δ-valuation (by 1 and the substitution lemma for typed σ). So R is **stable under well-typed substitution.**
4. Hence the relation generated from image-equal typed pairs (`Generated.agda`'s ≈g), and ≈_S with well-typed substitution closure, are contained in R, so on typed terms in ≡_𝔉. This is the "≈g ⊆ image equality on typed terms" step that `surface-conservativity.md` §6 lists as the content of Lemma 1.3. It also gives Lemma 1's closure step.

**R3. Two senses of "conservative".** Corollary 3.4's ⇒ direction is Theorem C, which needs the elaboration sense (Definition 2.2); its ⇐ direction gives Definition 2.2. So Theorem 2 (a) and (c) are equivalences for Definition 2.2. For inhabitation (Definition 2.1) only the ⇐ halves follow (enough for every positive claim). Downward closure transfers only inhabitation (an elaboration t′ ≈′ t need not satisfy t′ ≈ t), so Corollary 3 is an inhabitation statement, which is the sense of S65 and the outbox prompt. Wording added to the note and to Corollary 3.4.

**R4. (SC) and the side condition of the surface (Lemma 4.2 for surface-typed terms).** CaTT_G + ≈_S reads the coherence case with *syntactic* Var-fullness; the ≡_𝔉 surface (§1.2) reads the side condition off images. Downward closure needs these to accept the same heads, and (SC) needs a Var-full surface-typed B to give a Var-full kernel B′ with the same images. Both follow from:

*Lemma R4.* For any surface whose ≈ is inside ≡_𝔉 on surface-typed terms, and every surface-typed t : A over a pasting context, Var(t : A) is the set of variables of the closed Gray support of ⟦t⟧ (non-object part as in `lax-sc-completeness.md` Lemma 4.2).

*Proof.* The kernel proof of Lemma 4.2 (Agda `Strict/G/SuppFV`, `Gray/G/SuppVars`, generic in the coherence clause) is an induction on derivations whose coh case uses only the head's acceptance and the induction hypothesis on the head type's terms and on the arguments; surface derivations have the same coh rule with surface premises. The one new case is (conv), t : A to t : B with ⟦A⟧ = ⟦B⟧: Var(t : B) = Var(t) ∪ Var(B), Var(B) is the union of the supports of B's boundary terms (induction hypothesis on the premise ⊢ˢ B), which are the supports of the boundary cells of ⟦t⟧, the same as for A. ∎

With R4, a surface-typed head is Var-full iff its images have full closed support, so the two readings of the side condition agree on surface-typed heads; and (SC) follows from R4 for B and kernel Lemma 4.2 for B′. This is a paper argument; the conv case is not in Agda.

## 2. Lemma 1.3 of `surface-conservativity.md`, for two-tier L (variable form)

With R2 and R4, all parts hold on paper: equivalence and congruence (R2.2), stability under well-typed substitution (R2.3), containment of the generated relation in image equality on typed terms (R2.4), and (SC) (R4). Status changed from **[argued]** to **[proved on paper]** for two-tier L. Not formalized: the partial evaluation of R2 and the conv case of R4. The uniform-L and plain-CaTT parts of Lemma 1.3 were not re-checked here (plain CaTT has its own Agda `sideResp`; the same R2 construction applies verbatim to ν(λΓ) or the free strict ω-category).

## 3. Changes in this PR

- `strict-surface-two-tier.md`: Lemma 1's closure step now cites R2 and states well-typed substitution; Theorem 2 says "elaboration sense", Corollary 3 "inhabitation sense"; the cocone case of Theorem 2 (c) carries the Part XV qualifier; status table updated.
- `surface-conservativity.md`: ≈_S defined with well-typed substitution; Lemma 1.3 for two-tier L marked proved on paper with a pointer here; Corollary 3.4 states the sense.
- `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`: "stable under well-typed substitution". Still ready to send.
- `open-issues.md`: S65, S66(b) record this check.

## 4. Open items

None new. S65/S66(b) beyond Corollary 3 (dimension ≥ 4 at contexts with η_Γ ∉ W_O) and S66(c) stay with the authoring thread "Settle what the surface may identify". Formalizing R2 and R4 is optional confidence work under S19 (c) (`surface-conservativity.md` §7), owner the S19 thread as listed there.
