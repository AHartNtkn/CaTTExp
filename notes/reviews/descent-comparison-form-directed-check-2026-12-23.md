# Check: descent as comparisons, the directed case (`descent-comparison-form.md`)

*2026-12-23, "Extend classifiers and fibration colimits", at the author's request ("Find what was smuggled into the kernel"). It reads §1, §3.2 step 1 and §3.3 step 4 hardest, and the rest for consistency.*

## Verdict

**The proof is right, conditional on (arr) and (lax-sq) as the note says.** Neither fact is derived here. Two precisions, one correction of scope (step 1 of §3.3 does *not* need Lemma S), and a proposal (§4) that would replace both open facts by one closed fact about the Gray cylinder. With it, §3.3 becomes §3.2's argument and K is not needed.

## 1. §1, the statements ✓

- **L(h) is right**, and so is the choice of it over the pullback. (a) is the instance t = 1 of (universal): L(1_G) = (G ⊗ I)[vertical squares⁻¹], since gluing along the identity at the end 1 adds nothing.
- **P1.** So (universal) contains (C2) at one arrow. In the old route that was the expensive part, behind N2, N3, (gen) and (img) (`universality-new-kernel.md` §2). Say so: (universal) is a strong rule, and this is where its strength sits.
- **P2.** "Inv of the square of m at the universal vertical arrow of E₀" has to be Inv *as a family over the object V of vertical arrows*. Only then does it cover the mixed cells of vertical cells of every dimension with c. This is P-3 of `reviews/u-lax-check-2026-12-23.md`. Pointwise at arrows it is too small.
- **The last clause of (effective) is needed, and I also find no derivation.**
  - (universal) applied to F := L(h) gives L(tr_c) ≃ L(h) over S. That does not force tr_c ≅ h without the homs of L(h), and those need (DESC-maps).
  - It holds in Cat_ω, where L(h) is the collage. It is Inv of a map one can write down, so keeping it as a clause is in the same style as the rest.
  - It agrees with `universality-new-kernel.md` §5.1, the total object over a cylinder is the collage, read in the other direction.

## 2. §3.2 step 1 ✓, given (arr)

- The pullback is along the **source** [I, I] → I. In Lemma 3's chain, (0→0) → (0→1) lies over 0 and (0→1) → (1→1) lies over c. So E ×_I [I, I] = (E ×_I I_{const 0}) ⊔_{E₀} (E ×_I I) = (E₀ × I) ⊔_{E₀} E. The stability of the pushout I ⊔_⊤ I along the fibration E → I is the case ≡ of (universal). ✓
- (arr) enters only through Lemma 3. Lemma 2 is right: {1} → I is a monic fibration, because its diagonal is L(∅ → ⊤) = ⊤, and it is a cosieve.
- *Step 4, precision.* "Contract them" should cite two rules:
  - a cell out of a pseudo pushout is invertible iff its restrictions are, by the universal property on cells (as in C-3 of `reviews/colimits-fibre-by-fibre-check-2026-12-23.md`);
  - on E₀ × I and on L(t), a cell is invertible iff its two ends and its filler are (R2 of `reviews/alpha-lift-cocartesian-check-2026-12-23.md`).

  The argument is then the same.

## 3. §3.3 ✓, given Lemma S

- **Step 1 does not need Lemma S.** Cyl(h₀) = (E₀ × I) ⊔_{E₀×1} E₀′ over A × I is a colimit in Fib(A × I), of transport-preserving maps, with E₀′ over A × {1} → A × I a fibration because {1} → I is a cosieve. That is Proposition B of `lost-results-still-wanted.md` §2.2, now checked (`reviews/colimits-fibre-by-fibre-check-2026-12-23.md`). So Lemma S enters at step 4 only.
- **Step 4 is right given Lemma S**, and Lemma S does assume (lax-sq).
  - Its proof uses INIT-lax at a lax cell: maps (A ⊗ ⟦Γ⟧) ⊗ I → Z are data at the variables of Γ. That is the Steiner presentation of ⟦Γ⟧ ⊗ I as a free object, which is the shape-pair content of S113.
  - The rest of step 4 is fine. (a) presents S × I as Z with the squares of r against s inverted. G's square cell is q's comparison along r, which is ≡ by step 2, so it contracts. J² ≃ I. (effective) at ≡ glues K.
- Steps 5 and 6 ✓. In step 6 the square of r against S in S × I is ≡, so N preserves transport.

## 4. Proposal: one fact for both, and §3.3 without K

The two open facts are the cases of a single statement about the arrows of a Gray cylinder:

> **(cyl-hom)** For every A, [I, A ⊗ I] is the collage over the chain I ⊔_⊤ I of [I, A] → H_A ← [I, A], with H_A := [I, A] ×_{t,A,s} [I, A]. Its points over 0→1 are the crossings (b, 1) ∘ c_m ∘ (a, 0).

- At A = ⊤ it is Lemma 3, so it gives (arr).
- It is K's (3) (`universality-new-kernel.md` §2 step 3), which the old route derived through (COLL′) and therefore through (DESC-maps). So it is a wanted result: the homs of the Gray cylinder.

**With (cyl-hom), §3.3 is §3.2 for general A** [sketch, unverified]. Let n := Φ(h₀, h₁, σ) and decompose T_S(E) = E ×_S [I, S] by (cyl-hom) and the case ≡ of (universal), as in step 1 of §3.2. Then:
- over the ends, c_n is c_{h₀} or c_{h₁}, which are invertible;
- over the crossings, c_n at (b, 1) ∘ c_m ∘ (a, 0) is the pasting of c_n at the three factors, by (tr-comp) for comparison cells: c_{h₀} at a, σ at m, c_{h₁} at b. This is natural in H_A, so it is invertible as a family;
- the fillers between the pieces are ≡, by construction of Φ, as in §3.2 steps 2 and 3.

So c_n is invertible, N := Φ, and neither K nor Lemma S is used.

**What this would mean for the choice.** The comparison form would need (universal), (effective) and the one closed fact (cyl-hom), in place of (arr) together with (lax-sq). Whether (lax-sq) is still needed elsewhere (`descent-finite-colimits.md` at d ≥ 2) is a separate question, and this proposal does not settle it.

## 5. On (arr) from the other rules

The Yoneda route of `yoneda-kan-and-quotients.md` §2 fails exactly where the note says.
- The endomap g of 0 ↓ I = L(c) exists over I.
- Its comparison at (1₀, u), for u ∈ H, is the cell u ⇒ c, so "g preserves transport" is the claim itself.
- The two lax cells give c as a retract of every u, with λ_u κ_u an idempotent on u. That is a zero object, not contractibility, as the note says.

I have no derivation and no model.

## 6. The new version (PR 3223)

*Same day. The note now proves the directed case with Lemmas 4 and 5 and drops (arr) and (lax-sq). §§2–5 above are about the earlier version. §4's (cyl-hom) at the crossings is what Lemma 5 now proves.*

**Verdict: right, with one repair in §3.3 step 1. Not circular.**

**Lemma 4 ✓.**
- The pushout L(η) ⊔_{T E₀} E₁ along ĥ has L(h)'s universal property: given i₁ and m with m|₁ ≡ h ; i₁, put i₁′ := ĥ ; i₁, and then m|₁ ≡ η ; ĥ ; i₁. Conversely, restrict.
- Lemma 3 applies. T E₀ and E₁ are fibrations over S through the monic fibration ι₁ (Lemma 2), and fibrations compose. Over S, T E₀ → L(η) at the end 1 preserves transport, because:
  - every arrow of S out of the end 1 is an arrow of A there (Lemma 2);
  - ι₁*L(η) ≃ T E₀ is an equivalence over A (effective), so it is a map of fibrations (Lemma E);
  - lifts in a pullback are lifts.
- ĥ = α₁ ∘ T h preserves transport over A, so also over S.

**Lemma 5 ✓.**
- (x, 0) ↓ S has ends x ↓ A (Lemma 2) and X, with transport a ↦ c ∘ (a, 0). So it is L(t) by (universal), and Lemma 1 makes the equivalence a map of fibrations.
- Transporting 1_x along w in the free fibration on a point gives w.
- k_t preserves transport (Lemma 4) and is 1 at the end 0. So its comparison at (1_x, w) is an invertible cell t̂(a_w, b_w) → w, and as a family over X it is invertible.
- Write ≅ for this cell, not ≡. Nothing downstream needs more.
- Corollary 2 ✓. At A = ⊤ the family w ≅ c over X is a cell 1_X ≅ const_c, so X ≃ ⊤.

**§3.3 step 1: the stated reason is false. The step holds with one more line.**
- "A cell between maps out of a collage is invertible iff it is on both ends" is wrong. Take Z with c, c′ : 0 → 1 and γ : c ⇒ c′, and the cell γ between c, c′ : I → Z, with I = L(1_⊤). Its ends are identities, and it is not invertible.
- C-3 does not say it either. C-3 is about pseudo pushouts, where the gluing is ≡. Over a collage the rule is R2: **the two ends and the filler** at the generating arrows of the collage.
- Here the fillers are invertible.
  - By (universal)⁻, the generating arrows of the collage X = E ×_S [I, S] over E₀, E₁ are the cartesian arrows (e, w ∘ c) → (t e, w), and those of the part over E₀ are the arrows (e, w) → (e, c ∘ w).
  - At either kind, the naturality cell of c_n compares c_n at a composite with the pasting of c_n at its factors. That is the coherence cell of (tr-comp), and it is invertible.
- So: add "and the filler, which at the generating arrows is the coherence of (tr-comp)" to step 1, cite R2 in place of C-3, and the proof stands. Steps 2 and 3 ✓.

**Circularity: none.**
- Proposition B (part 1, which is all that Lemma 3 uses) has four inputs:
  - the fibration data with Inv(α·ρ), through its Lemma 1, which uses only a and Inv(α·ρ);
  - the universal property of a colimit on cells (R2);
  - C ↓ c → C being a cartesian fibration, a fact about the cotensor;
  - (U1)⁻, which the note replaces by (universal)⁻ at ≡. That is right, since the old (U1) was derived through (DESC-maps) (`universality-new-kernel.md`).
- None of these uses (DESC-maps), (C2) or (lax-sq). ✓
- The rest of the note also uses that the free fibration T and the comma (x, 0) ↓ S are fibrations. These are the cotensor facts used throughout, and they are not descent.

**So the comparison form needs only (universal), (effective), their cartesian images and the case ≡.** (arr) is a theorem and (lax-sq) is not used. §4a's remark on (lax-sq) still stands on its own (S113).
