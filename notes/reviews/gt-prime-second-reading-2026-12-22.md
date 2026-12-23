# Second reading: (OBJ-gap) by GT′ and the (GLB) form of (GRPD-intro) by homs

*2026-12-22, thread "Derive groupoid marks from the core", at the coordinator's request. Subject: `globe-test-gt-check-2026-12-22.md` §2 (Lemmas 1 and 2, Theorem GT′, the Corollary) and §3 (the Proposition). I wrote neither proof. By hand, argument level. The notation is that file's.*

## Verdict

**Both proofs hold.** (OBJ-gap) at every k ≥ 2 and the (GLB) form of (GRPD-intro) at every k ≥ 1 are derived. The rest of this note adds seven precisions, P1–P7. None of them changes a statement.

| Part | Result |
|---|---|
| §2 Lemma 1 (from the last gap to cubes) | Holds, with P1 |
| §2 Lemma 2 (from cubes to globes on the right) | Holds |
| GT′, k = 1 | Holds, as GT's checked base case with Lemma 2 at i = 0 |
| GT′, step 1–2 (M, J, J monic) | Holds |
| GT′, step 3 (J → M fully faithful) | Holds, with P2 |
| GT′, step 4 (J ≃ F by (EQ-pt)) | Holds |
| GT′, step 5 (γ̂ factors through F) | Holds, with P3. It shares one dependency with the checked notes, Core(I) ≃ ⊤ ⊔ ⊤ |
| GT′, step 6 and the descent of the cell | Holds (GT steps 2–3, checked before) |
| Corollary (OBJ-gap) | Holds, with P6 |
| §3 Proposition, k = 1 | Holds, with P7 |
| §3 Proposition, k ≥ 2 | Holds, with P4 and P5 |

## Precisions

**P1. Lemma 1: β is vertical.** The step applies the claim at i to β := θ ∘ (X ⊗ q′), with q′ : D¹ ⊗ Dᵏ → Dᵏ⁺¹ the collapse of spec §3.9 (e₀ ⊗ e_b ↦ 0 for b ≥ 1, e₁ ⊗ e_b ↦ e_{1+b}). So β has to be vertical, and the proof does not say why it is.
- q′ sends both ends of D¹ to points, so p β has degenerate components there. Those are `inv` by (COH-inv).
- Its component at e is p θ, which is `inv`.
- So p β is `inv`, by (LIFT-inv) for the cotensor by I on the left of the slot.

Throughout the lemma, 𝔼_i is curried into the target: S/𝔼_i, Z/𝔼_i, B/𝔼_i. Then T0 is used as stated, for a parameter on the left only.

**P2. Step 3: which (LIFT-inv) is meant.** The (k − 1)-cell of 𝒦(V ⊗ I, S) has its inputs in the order V, I, ⟦Dᵏ⁻¹⟧. I is next to the slot, on its left. So the cell is a (k − 1)-cell into the left cotensor of V\S by I, and (LIFT-inv) for that cotensor tests three things:
- the two ends, which are in J by hypothesis;
- the top cell of I ⊗ Dᵏ⁻¹, which is the k-cell (V, ⟦Dᵏ⟧ ▸ S) of the proof.

That k-cell is vertical, because the whole cell lies in M. So its h-image is `inv` by the hypothesis at k. "A mono with a section is an equivalence" is then applied to [I, J] → [I, M] ×_{M×M} (J × J). That map is monic because J → M is, and the argument above gives its section.

**P3. Step 5, made explicit.**
- Pull I ⊗ W → I back along Core(I) ≃ ⊤ ⊔ ⊤ → I. By (DESC-univ) this gives E ≃ W ⊔ W, as in the proof.
- A generic point x of I ⊗ W lifts to E. Its image in I factors through Core(I), by Core's lifting rule, since ⊤ → I passes H₁. So x lifts to the pullback.
- On each summand, E → I ⊗ W → M is γ(0, –) or γ(1, –). Each is an `inv` cell of S, because γ is vertical over T and T contains S × S. So each lands in J ⊆ F.
- So x satisfies F's test, and (FULL-uni) gives the factorisation.

The fact Core(I) ≃ ⊤ ⊔ ⊤ is not proved in either review. It is used in the same way in checked notes: `collage-rule.md` Prop. 1 step 6 and Prop. 2 (`reviews/collage-rule-check-2026-12-22.md`), and `k-test-closure.md` J2. So it is a shared dependency, not a new one.

**P4. §3 rests on T1 of `k-core-theorem.md`.** That note is not yet independently checked, so I read T1 too. It holds:
- Write E := C_kS ×_{C_kZ} C_{k−1}Z. E is a pullback of cocartesian fibrations over the target copy of S, along preserving maps. So it is cocartesian, and v : E → C_kS is a preserving map.
- (Det) fixes the target. Over the source copy, (Det°) fixes the source.
- At fixed ends (s, s′), C_kS is C_{k−1}Hom_S(s, s′), and E is the pullback in the statement.

**P5. §3, k ≥ 2: the identification.**
- A (k − 1)-cell of 𝒦(X, Hom_S(s, s′)) is a map X ⊗ Dᵏ⁻¹ ⊗ I → S that is constant at the two ends of I. ⊗ preserves pushouts in each variable, and ΣDᵏ⁻¹ ≃ Dᵏ, so this is a k-cell of 𝒦(X, S) with constant 0-ends.
- In the other direction, its h-image is `inv` in Hom_Z, by (LIFT-inv) for the pullback and then for the cotensor Z/I:
  - at 0 and at 1 it is constant;
  - at e it is the k-cell, up to the coherence of GT's (S2).

**P6. Corollary: X\C has the datum.** The datum is (X\s, X\ε). X\ε is `inv`: its transpose is ε whiskered by the evaluation, which is `inv` by (INV-fac), and (LAM-inv) gives the residual. With S := X\C, h := 1, B := ⊤, the hypothesis of GT′ at level j is the use rule (Lemma U at j = k, T0 for j > k). Its conclusion, read through the rows, is the inner-gap reading for (X, ⟦Dʲ⟧, X′ ▸ C).

**P7. §3, k = 1.**
- *(MIX-refl) is used for φ ∘ t_h, not t_h.* Its proof in `collage-rule.md` §8.2 uses the mark only through Lemma 1 applied to φ ∘ t_f. So the mark on φ ∘ t_h is enough.
- *(INV-fac) at sq(t; a, b).* Curry the right parameter Y into the target. Then sq(t; a, b) is the mixed cell of the tensor of h a, an `inv` cell of 𝒦(X, Z), and b̃ : I → I/Y, followed by a map. This is the same reading of (INV-fac) at a tensor's mixed cell as in Lemma U (a ⇒ b) of `grpd-k-cotensor.md`, which is checked.
- H₁(h) then follows by taking θ to be the generic 1-cell of S, over X := C₁S.

## What this closes

- **(OBJ-gap), every k ≥ 2:** derived. Item H of `grpd-k-cotensor.md`.
- **(GRPD-intro) with (GLB), every k ≥ 1:** derived. Item G. (GLB) stays primitive in (MIX-intro) only.
- **(GRPD-intro-rel) with (GLB)** is not covered. It still needs (S1). Owner: "Verify coherence for homwise Steiner diagrams", as the check says.

Both derivations use no SUB, no k-core theorem, and no `grpd_j` for j ≥ 2.
