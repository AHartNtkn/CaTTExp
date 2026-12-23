# Check: `universal-from-descent.md` ((universal) at → from (DESC) and (DESC-maps))

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Read in full. Hardest at Lemma 2, Lemma 3 step 3 and §4 step 2. Also checked against the ℓ-form of Fib(X) (`fibrations-by-lifts.md`).*

## Verdict

**Right at argument level, and not circular.** There are four precisions, U-1 to U-4, and no gaps. **One consequence goes beyond the note:** Lemma 2 step 1 derives the lax square (lax-sq), ledger S113, from (lift) at arrows (U-1). So the item that `descent-comparison-form.md` §4a left open is closed, given that rule.

## Lemma 1 ✓
- The glue is right. (DESC) at → glues along any map over B, and η is one. By (DESC-maps), a map C → F is a point f, a map g out of the free fibration, and a cell g ∘ η ≡ (u ↦ s(u_! f)). The pair of g and that cell contracts. So C represents the points over (x, 0).
- This is Lemma 5 of `descent-comparison-form.md`, obtained from the other side: by descent, not by the comparisons.

## Lemma 2 ✓
- *Before the attachment*: (DESC) at → over E₀ ⊗ I, then at ≡ along t. ✓
- *The attachment.* Its condition is that the cell between s ∘ d_! and t(d)_! ∘ s is invertible. That cell is the one between the two transports over the square of d.
- **U-1. Step 1 is (lax-sq), and it holds by (lift) at arrows.** Say so, and give the argument, which is short:
  - A map W ⊗ I ⊗ I → T is a map W ⊗ I → [I, T]. By (lift) and (unit) at 1-cells of the cotensor cone [I, T], that is a 1-cell of cones (k₀, k₁, φ : f ; k₁ → k₀ ; g).
  - With the sides 0 ⊗ I and 1 ⊗ I collapsed, k₀ ≡ 1 and k₁ ≡ 1. What remains is φ : f → g, which is a map W ⊗ ⟦D²⟧ → T by (shape).
  - So both objects represent the same thing with W on the left, and ⟦D²⟧ ≃ I ⊗ I / ~ by Yoneda.
  - The entries of [I, T] have source X or are cells, so the correction of `fibrations-from-cells.md` §1 does not apply.
  - This is the shape-pair row at ⟦D¹⟧ ⊗ ⟦D¹⟧, the same instance as S₁ in `reviews/fibrations-by-lifts-check-2026-12-23.md` B-3.
- *Step 2* ✓. Over a crossing arrow v ∘ c ∘ u (Lemma 1), the arrows of H_j from f to y are the vertical arrows v_! r_j(u_! f) → y, by j. h is the identity at the ends, so it sends the lift f → r₀ f to an arrow over c, that is, to the cell r₁ f → r₀ f, which is invertible by hypothesis. So on these homs h composes with an invertible cell.
- *Step 3* ✓, by (Ends) and (E′).
- **U-2. Step 4: write out three inputs.**
  - The equivalence h is a map of fibrations over V ⊗ I (`descent-finite-colimits.md` Lemma E). So (DESC-maps) carries (H₀, H₁, h) to (H₀, H₀, 1).
  - The composite (V ⊗ I) ⊗ I → V ⊗ ⟦D²⟧ → V ⊗ I is the projection to the first factor. (H₀, H₀, 1) is the pullback along it.
  - Fibrations over V ⊗ ⟦D²⟧ are those over (V ⊗ I) ⊗ I that are constant on the collapsed sides, by (DESC) at ≡ for the quotient pushout.
- *Maps* ✓.
- So the attachment adds a condition and no datum, as stated.

## Lemma 3 ✓
- C is a fibration by Lemma 2. Transport in e ↓ E₀ is postcomposition. The vertical part of d a is d ∘ ā, and t(d ∘ ā) ≡ t(d) ∘ t(ā).
- **U-3.** In step 2, the comparison κ exists because A′(ā), an arrow over t(ā), factors through the lift at A′(λ_{pa}). That is j at that point. With the ℓ-form, cite j as Inv of the whole map: it is used at t ≠ 1 (B-1 of the fibrations-by-lifts check). The factorisation a = ā ∘ λ_{pa} is j in the same way.
- **Step 3 ✓.**
  - 𝒜 is monic because Inv is a property.
  - Ψ(g) lies in 𝒜: its κ is t(ā)_! of the unit of the lift, which is invertible.
  - ρΨ ≡ 1 by step 1, and Ψρ ≅ 1 on 𝒜 by κ. So Ψ is an equivalence onto 𝒜.
  - The pairs (g, σ) are the fibre of Ψ over A, and A lies in 𝒜 (step 4, by Lemma 2's condition). So they are contractible.
  - The remark is right: without κ, a section need not be monic.

## §4 ✓
- *Step 1* ✓. By j, an arrow e → y over (v, 1) ∘ c_z ∘ (u, 0) is a vertical arrow v_! t(u_! e) → y, that is, (u, k). This is the reading of Lemma 3.
- **Step 2 ✓.**
  - *The map is one of fibrations.* The map (e, j) ↓ L(t) → L(t) ×_E ((e, j) ↓ E) is induced by a functor between cod-fibrations, so it preserves the lifts, which are postcompositions.
  - *It is invertible over the pieces* by step 1, read as families (generic e and generic target). By Lemma 2 it is then invertible over L(t).
  - *The second half.* x ↦ Hom(x, z) is the cartesian fibration L(t) ↓ z → L(t). It agrees with Hom_E(x, z) over the pieces by the first half, so it agrees everywhere by the cartesian Lemma 2.
  - **U-4.** The cartesian Lemma 2 needs the cartesian Lemma 1 (arrows into an end) and the cartesian step 1. Both are images under the total dual D, which keeps the order of ⊗. Cite that it is D and not op or co, which reverse ⊗ and break at descent.
- *Steps 3 and 4* ✓.

## §5 ✓
- (C2): (B ⊗ I) ×_B G is a fibration with transport 1, by base change. Then L(1) is G ⊗ I with its vertical squares inverted.
- The collage lemma follows by putting (C2) into the theorem.

## Fit with the ℓ-form (ℓ, c, Inv(P))
- **N3** is j itself. The factorisation through the lift, and the vertical parts, are j at the whole map.
- **Maps of fibrations** in (DESC-maps) are "ℓ ▹ h is a lift", equivalently Inv(c_h) (B-2 of the fibrations-by-lifts check). The comparison cells used in Lemmas 2 and 3 are c_h or are given by j.
- **Free fibrations, commas and base changes** are fibrations by `fibrations-from-cells.md` §3, which I checked. They use the same (lift) at arrows as U-1.
- **Encode–decode** (`descent-and-what-it-gives.md` §2) uses only maps of fibrations and the representing point. It is not affected by the change of form.
- So the note holds with the new Fib(X) as written. My earlier descent readings used u, or ρ, only through N3 and Inv(c_h), and both of those carry over in the same way.

## Items

| Item | Owner |
|---|---|
| U-1 to U-4, text | the note's author ("Check the strict inner interchange proof") |
| S113 (lax-sq): closed by U-1 given (lift) at arrows; update the ledger and `descent-comparison-form.md` §4a | "Settle chapter 8's multimap judgment" (S113's owner) |
| The sheet: (lift) at arrows now carries (lax-sq), S₁ and the free fibrations | "Make the kernel uniform in CaTT style" |
