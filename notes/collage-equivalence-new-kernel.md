# (COLL′) in the new kernel (N2)

*2026-12-23, "Extend classifiers and fibration colimits". Argument level. **Checked:** `reviews/collage-equivalence-new-kernel-check-2026-12-23.md` (E1–E5) and, for the same argument, `reviews/homs-of-glued-objects-check-2026-12-23.md` §4 (H5–H7); all applied. The target is Proposition 5 of `collage-rule.md` §4.1: κ_Z : K(Z) → Z is invertible for every Z → I. Inputs allowed: fibrations as (E, p, α, a, Inv(α·ρ)); descent as gluing of objects along invertible comparisons; N1 (`universality-carry-over.md` §2); `alpha-lift-cocartesian.md` (N3); (gen) ⟺ (E′) and (img) (`core-and-points-operations.md` §2A, `full-by-image.md`). Excluded: FULL, (G-abs), (EQ-pt) at points, Dist.*

## 0. Answer

**(COLL′) goes through with one more input: (Ends), that Core(I) ≃ ⊤ ⊔ ⊤.**
- (Ends) follows from (img) and the monicity of the ends map. Monicity needs no meet argument: the kernel pair splits over (⊤ ⊔ ⊤)² and its parts are read off from Hom_I(j, j) ≃ ⊤ and Hom_I(1, 0) ≃ ∅.
- Every other step of the old proof has a replacement from N1, N3 and the α form.
- So N2 rests on N1, N3, (gen) and (img), with no FULL, no (G-abs) and no test at points.

## 1. The old proof, step by step

Proposition 5 is (EQ-pt) applied to κ. In the new kernel, use (E′) instead: κ is an equivalence if it is fully faithful (Δ is invertible) and ι : Core(Z) → Z lifts to K(Z).

| Old step | Used | New form |
|---|---|---|
| 1. Homs of a lax comma; maps of commas with `inv` legs preserve lifts (Lemma C) | the comma calculation; Dist | ✓ The algebra of a comma is composition. A map of cospans with invertible leg comparisons commutes with it up to those comparisons, which is an invertible c_h. That is the "preserves transport" of the α form (check §3, maps) |
| 2. Preservation from the action comparison, as a family | step 1 at hom level | ✓ Unchanged: it is step 1 applied to the hom comma |
| 3. Descent over K: a preserving map that is `inv` over Z₀ and Z₁ is `inv` | DESC₁ with (DESC-cc), Lemma L step 4 | ✓ **from N1 and pseudo descent.** By K's (1), maps over K are fibrations over K ⊗ I with fixed ends, and K ⊗ I is the same colimit of the pieces tensored with I. So maps glue, and they are unique, by descent of *objects* over K ⊗ I. "Preserving" is Inv(c_h), an invertibility, so it glues by descent of invertible comparisons. The two attachments along Q ⊗ D² → Q ⊗ D²_inv add nothing, by H5 below (this no longer cites Lemma L or (L3)) |
| 4. Reduction to A := Z_j | step 3 | ✓ |
| 5. The inverse θ of d_A, glued over Z₀ and Z₁ | step 3, step 2; Lemma 4 step 2 (Z₀-piece of Z₁ empty) | ✓ The empty piece: glue ∅ → ⊤ over the end and transport by α along an arrow 1 → 0, which gives a map to ∅ |
| 6. θ d_A ≅ 1 | (tr-lift), (tr-cc) | ✓ by N3 (`alpha-lift-cocartesian.md` §3) |
| 7. d_A is an equivalence, so Δ is `inv` | — | ✓ κ is fully faithful |
| Lemma 4: points of Z lift to K(Z) | FULL, (FULL-mark) at a generic point of I, (DESC₀), (FIB-tr) | **replaced, see §2** |

## 2. The second premise without points

(E′) needs s : Core(Z) → K(Z) with κ s ≡ ι. Construct it as follows.

1. *(Ends) Core(I) ≃ ⊤ ⊔ ⊤.*
   - Let g : ⊤ ⊔ ⊤ → Core(I) be the two ends. It is monic: its kernel pair splits by universality along g, which applies because g lands in a groupoid and so is a fibration with α = 1 (no extensivity for general pullbacks is used); its parts over (⊤ ⊔ ⊤)² are, at (j, j), a sub-object of Hom_I(j, j) ≃ ⊤ containing the identity, hence ⊤, and at (0, 1), (1, 0), something mapping to Hom_I(1, 0) ≃ ∅ (by transport into ∅, as in step 5 of §1, using N1 and α), hence ∅. No meet argument is used (homs check §4, Part 2).
   - (img) gives Inv(⊤ ⊔ ⊤ → Core(Img(g))).
   - By the universal property of I there is a map I → Img(g): the arrow lies in the full image. It is a section of the monic map Img(g) → I, so I ≃ Img(g).
   - Hence Core(I) ≃ ⊤ ⊔ ⊤.
2. *Extensivity over 2.* The map Core(Z) → Core(I) ≃ ⊤ ⊔ ⊤ is a fibration. Its comma is the identity, because ⊤ ⊔ ⊤ ≃ Core(I) is a groupoid, so [I, –] of it is itself and α = 1 works. Universality for the pseudo pushout ⊤ ⊔ ⊤ (K §1, which uses N1) then gives Core(Z) ≃ Core(Z)₀ ⊔ Core(Z)₁.
3. *The fibres.* Core preserves pullbacks, being a right adjoint, so Core(Z)ⱼ = Core(Zⱼ).
4. Put s := [i₀, i₁] on Core(Z₀) ⊔ Core(Z₁). The comparisons q iⱼ ≅ zⱼ give κ s ≡ ι.

So the old Lemma 4 becomes (Ends), plus universality over ⊤ ⊔ ⊤. One term, no generic point.

## 3. What N2 rests on, and the comparison with encode–decode

- **Inputs:** N1 in both variances (H6), N3, (gen) (through (E′)), (img) (for (Ends)), and pseudo descent.
- **(gen) is what this proof uses; it is not shown to be unavoidable.** The converse "(COLL′) gives (E′)" through `collage-rule.md` Proposition 2 is circular for the present definition of a fibration (H7), and nothing depends on it.
- **Where (img) could be avoided.** (Ends) is one closed statement about one object. If (img) does not stay in the kernel, (Ends) is the finite condition to state in its place, as an operation with empty arity: Inv(⊤ ⊔ ⊤ → Core(I)).
- **Relation to (coll).** (COLL′) together with the bifibration half H ≃ H_{K(H)} gives (coll) (`universality-carry-over.md` §3). The fully faithful half of (COLL′) is a hom computation for the glued object K(Z). If the general encode–decode lemma of "Check the strict inner interchange proof" computes homs of objects glued along a cosieve from a family of codes glued by descent, then steps 1–7 are an instance of it, with code family the comma over K. The code at (z₀, –) is the hom family Hom(z₀, –) glued from Z₀(z₀, –) and H(z₀, –), and decoding is d_A's inverse θ.

## 4. After the check (`reviews/collage-equivalence-new-kernel-check-2026-12-23.md`)

E1–E3 and E5 are applied above. **E4, the H ⊗ I step of conservativity over K.** By (DESC-lax), a fibration over H ⊗ I is a triple (F₀, F₁, h). A map of fibrations over H ⊗ I that preserves transport is a pair of maps (g₀, g₁) on the ends together with an invertible square g₁ h ≅ h′ g₀, by the levels k ≥ 1 of (DESC-lax). If g₀ and g₁ are invertible, then the inverse pair (g₀⁻¹, g₁⁻¹) with the inverse square, pasted with the two given squares, is a map of triples. Its composites with (g₀, g₁) are the identities up to the pasted square, by uniqueness of gluing. So the map over H ⊗ I is invertible. Over K⁰ = Z₀ ⊔ (H ⊗ I) ⊔ Z₁, (DESC-po) assembles the three pieces, and the two attachments along Q ⊗ D² add no condition.

## 5. After the second check (`reviews/homs-of-glued-objects-check-2026-12-23.md` §4)

- **H5, the attachments Q ⊗ D² → Q ⊗ D²_inv, from the two operations.** D² is I ⊗ I with two opposite sides collapsed. By the levels k ≥ 1 of (DESC-lax) over S = Q ⊗ I and (DESC-po) for the collapse, a map between the pullbacks of fibrations F, F′ over Q ⊗ D²_inv ≃ Q ⊗ I is a pair h₀, h₁ over the two 1-cells with a cell h₀ ≡ h₁ relative to the ends, since the transports along the 2-cell are identities. The pair (h₁, cell) contracts, so the map is h₀, a map over Q ⊗ I. Then by (DESC-po) maps over K are the maps over K⁰ for fibrations defined over K. ∎
- **H6, both variances.** Steps 3 and 4 use descent for cartesian fibrations over the source copy of K; step 5 for cocartesian ones over the target. The cartesian form is the image of (DESC-lax) under the duality reversing cells of every dimension (it keeps the order of ⊗, exchanges the ends of I, and turns p ↓ X into X ↓ p), so it is sound whenever the cocartesian one is. Its statement is with "Settle the kernel mark judgment".
- **H7.** See §3: (gen) is an input of this proof, and whether (COLL′) gives (gen) is open.

## 6. (Ends) in full: Core(I) ≃ ⊤ ⊔ ⊤

*Written out at the coordinator's request, because `groupoid-on-the-right.md` now uses (COLL′). This replaces the meet argument (`truncation-of-initial-models.md` §5.2), which is not used.*

**Inputs.**
- (i) The homs of I, by Theorem 2 of `archive/homs-of-glued-objects.md`: Hom_I(0, 0) ≃ ⊤ ≃ Hom_I(1, 1), Hom_I(0, 1) ≃ ⊤ (the arrow), Hom_I(1, 0) ≃ ∅.
- (ii) Universality over a coproduct of groupoids (`universality-new-kernel.md` §1 at index dimension 0). A map into a groupoid G is a fibration with α = 1, because [I, G] ≃ G, so it applies to every map into G.
- (iii) (img): for a monic g : G → Core(L), Inv(G → Core(Img(g))).
- (iv) The universal property of I: a map I → X over a given pair of ends is an arrow of X between them, uniquely up to ≡.
- (vi) Lemma E⁺ (`invertible-cells-by-coherence.md` §4), through (eqv): a cell of type ≡ is determined by its arrow, so ≡-cells form a sub-object of arrows. Step 1 uses it for "K_{jj} is a sub-object of Hom_I(j, j)".
- (vii) ∅ is strict: X → ∅ makes X a retract of X × ∅, and X × ∅ ≃ ∅ because X × – has the right adjoint Fun(X, –). (An earlier version cited (C1′), which is not needed.) Step 1 uses it for K_{01} ≃ ∅.
- (v) A fully faithful map is monic: an ≡ between images lifts to an arrow between the sources, which is invertible because fully faithful maps reflect invertibility; in the kernel an invertible cell is an ≡.

Let g = [d₀, d₁] : ⊤ ⊔ ⊤ → I be the two ends.

**Step 1: g is monic.** (This is also Lemma 4 of `groupoid-on-the-right.md` §6, checked in `reviews/ends-of-i-monic-check-2026-12-23.md`.) Its kernel pair is K := (⊤ ⊔ ⊤) ×_I (⊤ ⊔ ⊤), the pseudo pullback. Its points over (i, j) are the invertible arrows i → j of I.
- K → (⊤ ⊔ ⊤)² lands in a groupoid, so by (ii) K ≃ ⊔_{i,j} K_{ij}, with K_{ij} := ⊤ ×_{d_i, I, d_j} ⊤ = (Hom_I(i, j))_inv.
- K_{jj} is a sub-object of Hom_I(j, j) ≃ ⊤ that contains the identity, so K_{jj} ≃ ⊤.
- K_{01} has a map to Hom_I(1, 0) ≃ ∅, sending an invertible arrow to its inverse, so K_{01} ≃ ∅. Likewise K_{10} ⊂ Hom_I(1, 0) ≃ ∅.
- So K ≃ ⊤ ⊔ ⊤ by the diagonal, and g is monic. ∎

**Step 2: I ≃ Img(g).** g lands in Core(I), and it is monic there because it is monic into I. Let m : Img(g) → I be the full image. It is fully faithful, hence monic by (v).
- Img(g) contains the two ends and every arrow of I between them, in particular the generating arrow d₀ → d₁. By (iv) this gives σ : I → Img(g), and m σ is an arrow d₀ → d₁ of I, so m σ ≡ 1_I by (iv) again.
- A monic map with a section is an equivalence. So m is invertible. ∎

**Step 3.** By (iii), ⊤ ⊔ ⊤ ≃ Core(Img(g)) ≃ Core(I). ∎

**What it rests on.** Theorem 2 (encode–decode for the glued object I), universality over ⊤ ⊔ ⊤ and over (⊤ ⊔ ⊤)², (img), the universal property of I, Lemma E⁺ through (eqv), and function objects for × for the strictness of ∅. **Checked:** `reviews/ends-of-i-monic-check-2026-12-23.md` (E1, E2 are (vi), (vii)). No meet argument, no test at points, no (gen).
