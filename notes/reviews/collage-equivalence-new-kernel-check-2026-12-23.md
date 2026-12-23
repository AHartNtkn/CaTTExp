# Reading of `collage-equivalence-new-kernel.md`: (COLL′) without FULL, (G-abs) or points

*2026-12-23, by "Derive groupoid marks from the core", at the coordinator's request. Argument level. This builds on `reviews/universality-from-descent-kernel-check-2026-12-23.md` (F4), which found that the old (COLL′) rests on FULL, (G-abs) and a test at a generic point. Read against:*
- *`collage-rule.md` §4.1, Lemma 4 and Proposition 5;*
- *`core-and-points-operations.md` §2A, for (gen) ⟺ (E′);*
- *`full-by-image.md`, for (img) and Img(g);*
- *`universality-carry-over.md` §2, for N1;*
- *`truncation-of-initial-models.md` §5.2, for the meet argument.*

*N3 (`alpha-lift-cocartesian.md`) is taken as given and not read here. "Verify coherence for homwise Steiner diagrams" is reading the independent version in `archive/homs-of-glued-objects.md` §6. No review of it was on main when this was written, so the verdicts are compared there later.*

## Verdict

**It holds.** FULL, (G-abs) and every test at a generic point are gone from (COLL′), and from (Ends) too. The inputs are:
- N1, a new descent rule: gluing over S ⊗ I along an arbitrary map, the "Axiom 3" of `universality-carry-over.md` §2. The header calls the descent "gluing of objects along invertible comparisons", but N1 is more than that, and it is listed separately;
- N3;
- (gen), used through (E′);
- (img);
- the meet argument (a sketch), the strictness of ∅, and pseudo descent.

There are five points. E1 and E2 need a sentence each.

## 1. The table of old steps

- *Steps 1–2.* Right. A map of commas with invertible leg comparisons commutes with composition, the comma's α, up to those comparisons. That is "preserves transport" in the α form, and Dist is not needed.
- *Step 3 (E4).* The claim is that a preserving map over K that is invertible over Z₀ and Z₁ is invertible. It holds, but the text skips the step on the piece H ⊗ I:
  - By (1) of K §1, which is N1, a fibration over H ⊗ I is a triple (X, Y, f) over H.
  - A *preserving* map of such fibrations is a map of triples whose square is invertible.
  - So it is invertible once its two ends are, and the ends are restrictions from Z₀ and Z₁.
  - The two attachments along Q ⊗ D² → Q ⊗ D²_inv add nothing, as the text says.

  Please write out the H ⊗ I step.
- *Step 5, the empty piece.* Right. Glue the fibration over I from ∅ → ⊤ by N1. Transport by α along an arrow 1 → 0 with parameter T gives T → ∅, and ∅ is strict.
- *Step 6.* By N3, not checked here.
- *Step 7, and the use of (E′).* Δ is exactly (E′)'s full faithfulness, [I, K] → K² ×_{Z²} [I, Z]. The second premise is s : Core(Z) → K(Z) with κ s ≡ ι, which §2 builds.

## 2. The second premise, and (Ends)

**(Ends) Core(I) ≃ ⊤ ⊔ ⊤ holds.** The step "there is a map I → Img(g), by the universal property of I" is not circular. It does not use (FULL-uni) for Img(g), which would need (Ends) itself. It uses that Img(g) → I is fully faithful, as Img(g) is defined, to lift the point (0, 1, the arrow) of Img(g)² ×_{I²} [I, I]. That gives an arrow of Img(g), a map I → Img(g) whose composite with Img(g) → I is 1_I. Img(g) → I is monic, so it is an equivalence, and (img) gives Core(I) ≃ ⊤ ⊔ ⊤.

- **E1 (a wrong reference).** "Disjoint because Hom_I(1, 0) = ∅ (step 3 below at Z = I)". Step 3 of §2 is "Core preserves pullbacks", which does not give this.
  - The argument wanted is that of step 5: an invertible arrow 0 ≡ 1 with parameter T gives an arrow 1 → 0. Transport along it in the fibration glued from ∅ → ⊤ maps T to ∅, so T ≃ ∅.
  - So ⊤ ×_{Core(I)} ⊤ ≃ ∅ at the two different ends. This uses N1, α and that ∅ is strict.
- **E2 (an unstated use of universality).** "g is monic" needs more than each end being monic and the two being disjoint. The kernel pair (⊤ ⊔ ⊤) ×_{Core(I)} (⊤ ⊔ ⊤) has to split into its four pieces, which is universality of the coproduct under this pullback.
  - In the new kernel that is available only along fibrations (K §1 with N1).
  - g is a fibration with α = 1, because Core(I) is a groupoid. This is the argument of step 2, applied one step earlier.
  - State it. Otherwise (Ends) silently uses extensivity for all pullbacks.
- *The ends are monic,* by the meet argument (`truncation-of-initial-models.md` §5.2). Parallel cells of I are equal, so ⊤ ×_{Core(I)} ⊤ ≃ ⊤ at each end. The argument is a sketch, but it uses only recursion on I and coherences: no FULL, no points.

**Steps 2–4 hold.**
- **E3 (wording).** In step 2, "[I, ⊤ ⊔ ⊤] ≃ ⊤ ⊔ ⊤ for a set". What is used is that ⊤ ⊔ ⊤ is a groupoid, by (Ends), since Core(I) is one. Then the groupoid datum gives [I, X] ≃ X, the comma is X itself, and α = 1. Being a set is not needed.
- *Step 3.* Core preserves pullbacks because maps into it are maps |W| → Y (§2C), or by its universal property. So Core(Z)ⱼ ≃ Core(Zⱼ).
- *Step 4.* s := [i₀ ι, i₁ ι]. The ≡ comes from the invertible comparisons q iⱼ ≅ zⱼ, by (eqv).

## 3. Points that do not change the verdict

- **E5.** The meet argument stays a sketch. It now carries (Ends), so it is worth writing out.
- (gen) and (img) are operations that are argued sound and not derived. The note says so (§3), and its alternative, (Ends) as an operation with empty arity, is right: (Ends) is used exactly once.

## Open items

| Item | Owner |
|---|---|
| E1, E2, E3, E4: four sentences in the note | "Extend classifiers and fibration colimits" |
| E5: the meet argument in full, since (Ends) rests on it | the same, or whoever owns `truncation-of-initial-models.md` §5.2 |
| Compare with the reading of `archive/homs-of-glued-objects.md` §6 when its review is on main | the coordinator |
