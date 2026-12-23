# (COLL′) in the new kernel (N2)

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked. The target is Proposition 5 of `collage-rule.md` §4.1: κ_Z : K(Z) → Z is invertible for every Z → I. Inputs allowed: fibrations as (E, p, α, a, Inv(α·ρ)); descent as gluing of objects along invertible comparisons; N1 (`universality-carry-over.md` §2); `alpha-lift-cocartesian.md` (N3); (gen) ⟺ (E′) and (img) (`core-and-points-operations.md` §2A, `full-by-image.md`). Excluded: FULL, (G-abs), (EQ-pt) at points, Dist.*

## 0. Answer

**(COLL′) goes through with one more input: (Ends), that Core(I) ≃ ⊤ ⊔ ⊤.**
- (Ends) follows from (img) and the monicity of the ends map, which is the meet argument.
- Every other step of the old proof has a replacement from N1, N3 and the α form.
- So N2 rests on N1, N3, (gen) and (img), with no FULL, no (G-abs) and no test at points.

## 1. The old proof, step by step

Proposition 5 is (EQ-pt) applied to κ. In the new kernel, use (E′) instead: κ is an equivalence if it is fully faithful (Δ is invertible) and ι : Core(Z) → Z lifts to K(Z).

| Old step | Used | New form |
|---|---|---|
| 1. Homs of a lax comma; maps of commas with `inv` legs preserve lifts (Lemma C) | the comma calculation; Dist | ✓ The algebra of a comma is composition. A map of cospans with invertible leg comparisons commutes with it up to those comparisons, which is an invertible c_h. That is the "preserves transport" of the α form (check §3, maps) |
| 2. Preservation from the action comparison, as a family | step 1 at hom level | ✓ Unchanged: it is step 1 applied to the hom comma |
| 3. Descent over K: a preserving map that is `inv` over Z₀ and Z₁ is `inv` | DESC₁ with (DESC-cc), Lemma L step 4 | ✓ **from N1 and pseudo descent.** By K's (1), maps over K are fibrations over K ⊗ I with fixed ends, and K ⊗ I is the same colimit of the pieces tensored with I. So maps glue, and they are unique, by descent of *objects* over K ⊗ I. "Preserving" is Inv(c_h), an invertibility, so it glues by descent of invertible comparisons. The two attachments along Q ⊗ D² → Q ⊗ D²_inv add nothing: as before, the transports there are already invertible |
| 4. Reduction to A := Z_j | step 3 | ✓ |
| 5. The inverse θ of d_A, glued over Z₀ and Z₁ | step 3, step 2; Lemma 4 step 2 (Z₀-piece of Z₁ empty) | ✓ The empty piece: glue ∅ → ⊤ over the end and transport by α along an arrow 1 → 0, which gives a map to ∅ |
| 6. θ d_A ≅ 1 | (tr-lift), (tr-cc) | ✓ by N3 (`alpha-lift-cocartesian.md` §3) |
| 7. d_A is an equivalence, so Δ is `inv` | — | ✓ κ is fully faithful |
| Lemma 4: points of Z lift to K(Z) | FULL, (FULL-mark) at a generic point of I, (DESC₀), (FIB-tr) | **replaced, see §2** |

## 2. The second premise without points

(E′) needs s : Core(Z) → K(Z) with κ s ≡ ι. Construct it as follows.

1. *(Ends) Core(I) ≃ ⊤ ⊔ ⊤.*
   - Let g : ⊤ ⊔ ⊤ → Core(I) be the two ends. It is monic: its kernel pair splits by universality along g, which applies because g lands in a groupoid and so is a fibration with α = 1 (no extensivity for general pullbacks is used); the ends are monic by the meet argument (still a sketch, and (Ends) rests on it); and they are disjoint because Hom_I(1, 0) = ∅ (by transport into ∅, as in step 5 of §1, using N1 and α).
   - (img) gives Inv(⊤ ⊔ ⊤ → Core(Img(g))).
   - By the universal property of I there is a map I → Img(g): the arrow lies in the full image. It is a section of the monic map Img(g) → I, so I ≃ Img(g).
   - Hence Core(I) ≃ ⊤ ⊔ ⊤.
2. *Extensivity over 2.* The map Core(Z) → Core(I) ≃ ⊤ ⊔ ⊤ is a fibration. Its comma is the identity, because ⊤ ⊔ ⊤ ≃ Core(I) is a groupoid, so [I, –] of it is itself and α = 1 works. Universality for the pseudo pushout ⊤ ⊔ ⊤ (K §1, which uses N1) then gives Core(Z) ≃ Core(Z)₀ ⊔ Core(Z)₁.
3. *The fibres.* Core preserves pullbacks, being a right adjoint, so Core(Z)ⱼ = Core(Zⱼ).
4. Put s := [i₀, i₁] on Core(Z₀) ⊔ Core(Z₁). The comparisons q iⱼ ≅ zⱼ give κ s ≡ ι.

So the old Lemma 4 becomes (Ends), plus universality over ⊤ ⊔ ⊤. One term, no generic point.

## 3. What N2 rests on, and the comparison with encode–decode

- **Inputs:** N1, N3, (gen) (through (E′)), (img) (for (Ends)), the meet argument (ends monic, a sketch in `truncation-of-initial-models.md` §5.2), and pseudo descent.
- **Where (img) could be avoided.** (Ends) is one closed statement about one object. If (img) does not stay in the kernel, (Ends) is the finite condition to state in its place, as an operation with empty arity: Inv(⊤ ⊔ ⊤ → Core(I)).
- **Relation to (coll).** (COLL′) together with the bifibration half H ≃ H_{K(H)} gives (coll) (`universality-carry-over.md` §3). The fully faithful half of (COLL′) is a hom computation for the glued object K(Z). If the general encode–decode lemma of "Check the strict inner interchange proof" computes homs of objects glued along a cosieve from a family of codes glued by descent, then steps 1–7 are an instance of it, with code family the comma over K. The code at (z₀, –) is the hom family Hom(z₀, –) glued from Z₀(z₀, –) and H(z₀, –), and decoding is d_A's inverse θ.

## 4. After the check (`reviews/collage-equivalence-new-kernel-check-2026-12-23.md`)

E1–E3 and E5 are applied above. **E4, the H ⊗ I step of conservativity over K.** By (DESC-lax), a fibration over H ⊗ I is a triple (F₀, F₁, h). A map of fibrations over H ⊗ I that preserves transport is a pair of maps (g₀, g₁) on the ends together with an invertible square g₁ h ≅ h′ g₀, by the levels k ≥ 1 of (DESC-lax). If g₀ and g₁ are invertible, then the inverse pair (g₀⁻¹, g₁⁻¹) with the inverse square, pasted with the two given squares, is a map of triples. Its composites with (g₀, g₁) are the identities up to the pasted square, by uniqueness of gluing. So the map over H ⊗ I is invertible. Over K⁰ = Z₀ ⊔ (H ⊗ I) ⊔ Z₁, (DESC-po) assembles the three pieces, and the two attachments along Q ⊗ D² add no condition.
