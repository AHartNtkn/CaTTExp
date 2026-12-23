# (OBJ-k) in inner gaps without the family of globes

*2026-12-23, ledger E32, S90. By "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level; **checked** (`reviews/inner-gap-and-cart-check-2026-12-23.md`), with I1–I3 applied. It replaces Theorem GT′ of `reviews/globe-test-gt-check-2026-12-22.md` §2 for the use that the kernel makes of it. I = ⟦D¹⟧. A cell (X, ⟦Dʲ⟧, X′ ▸ C) has its slot between X and X′.*

## 0. Outcome

> **Theorem.** Let C be `grpd_k`, k ≥ 2. Then every cell (X, ⟦Dʲ⟧, X′ ▸ C) with j ≥ k is `inv`. The proof is by induction on the numeral k, through the homs of C. It uses (EQ-pt), Lemmas D⁺ and D⁻, and the test of cells over a groupoid (`g-abs-uses.md` §5). It uses no family 𝔻 → ℕ and, since 2026-12-23, no (Det) and no (G-abs) (§4.1).

**Consequences.**
- (OBJ-gap) was the last use of the generic-dimension form of (GLB) in K_A (`detection-rules.md` §1). (EQ-pt) needs (GLB-Σ) only. **So (GLB) can be cut down to (GLB-Σ) on the left parameter,** a finite rule with X := U and X := U ⊗ ΣA. 𝔻 → ℕ leaves the statement of the kernel's rules. It is still definable, as an INIT signature.
- The derived forms (GRPD-intro) and (GRPD-intro-rel) with a globe-restricted premise go too. They have no use left in K_A.

**What stays primitive.** This note uses no target clause (I3, §4). But (EQ-pt) and Lemma 1 read min and max as maps I × I → I, by the marks mix(I | I). Those come from the target clause at (1, 1), whose derivation in spec §8.1 reads (OBJ-gap) at k = 2, so this note. To avoid the cycle, spec §8.1 has the two marks as the primitive (CONN). The order is (CONN), (EQ-pt), this note, and then the target clause at every (p, q) (`reviews/components-test-check-2026-12-23.md` §4).

**Why the earlier attempts went round in circles.** They compared cells over an arbitrary X′, and each step replaced X′ by another arbitrary object. Here X′ becomes an arbitrary map into one object, and (EQ-pt) with (Det) tests that object at points. At points the statement is about a hom of C, and the level drops.

## 1. Notation and tools

- *M* is any object. [I, M] is the lax cotensor: maps W → [I, M] are maps W ⊗ I → M. I\M is the other one: maps W → I\M are maps I ⊗ W → M. The two commute: [I, I\M] ≃ I\[I, M].
- *D_jC* is the object with Map(W, D_jC) = Map(Dʲ ⊗ W, C), and D₀C = C. Let σ* : D_{j−1}C → D_jC be precomposition with the collapse Dʲ → Dʲ⁻¹. A cell (⟦Dʲ⟧, X′ ▸ C) is a map X′ → D_jC.
- *Hom_M(x, y)* at points x, y is the fibre of [I, M] → M × M.
- *(Det), (Det°)* are those of `k-core-theorem.md` §1: a preserving map of cocartesian (cartesian) fibrations is `inv` if it is `inv` at a generic point of the base. They use (G-abs), Core, descent and (INV-pt), and not (GLB).
- *Commas.* For u : P → M, the comma u ↓ M is cocartesian over M by its target, and u ↓ m is cartesian over P for a point m. A map of commas induced by maps of the bases preserves the lifts.

## 2. Maps into a fibration over the arrow

> **Lemma 1.** Let E → I be cocartesian, with fibres E₀, E₁ and transition g : E₀ → E₁. Then for every T → I, with fibre T₀ at 0,
>
>     Map_{/I}(T, E)  ≃  Map(T, E₁) ×_{Map(T₀, E₁)} Map(T₀, E₀).

*Proof.*
1. Let Y_◂ → I be the cocartesian family with fibre Y at 0, ⊤ at 1. Then Map_{/I}(T, Y_◂) ≃ Map(T₀, Y). This is the dual of (2) in r6-eq-pt §5.
2. The arrows c(e) → 1, for e in E, form a product family E × I → I, (e, t) ↦ max(c(e), t). Transport along it gives R : E → E₁, which is 1 on E₁ and g on E₀.
3. R and step 1 give a map E → (E₁ × I) ×_{(E₁)_◂} (E₀)_◂ over I. Both sides are cocartesian and the map preserves lifts: R sends the lift e → g e to an identity, and the last factor is ⊤ over 1.
4. At 0 it is E₀ → E₁ ×_{E₁} E₀, and at 1 it is E₁ → E₁. Both are `inv`, so the map is `inv`, by (DESC₁) over I at the two vertices: equivalently (Det) over I, with Core(I) ≃ ⊤ ⊔ ⊤ (step 6 of GT′).
5. Map T into the right side. ∎

The dual: if E → I is cartesian with transition g : E₁ → E₀, then Map_{/I}(T, E) ≃ Map(T, E₀) ×_{Map(T₁, E₀)} Map(T₁, E₁).

## 3. Homs of I\M

> **Lemma 2.** Let u, v be points of I\M, that is, arrows u : u₀ → u₁ and v : v₀ → v₁ of M. Put K := Hom_M(u₀, v₁). Then
>
>     Hom_{I\M}(u, v)  ≃  Hom_M(u₀, v₀) ×_K (I\K) ×_K Hom_M(u₁, v₁),
>
> where the left map to K is v ∘ –, at the end 0 of I\K, and the right one is – ∘ u, at the end 1. This is natural in M.

*Proof.*
1. A map W → Hom_{I\M}(u, v) is a map t : I ⊗ W → [I, M] over (u, v) : I → M × M. So it is a map into 𝓔 := (u × v)*[I, M] → I × I over the diagonal of I. Its fibres at the ends of I ⊗ W → I are W ((DESC-univ), P3 of `reviews/gt-prime-second-reading-2026-12-22.md`).
2. Over the second factor of I × I, 𝓔 is the pullback of u ↓ M along v, so it is cocartesian. Its fibres are u ↓ v₀ and u ↓ v₁, with transition v ∘ –. The first coordinate is constant along the lifts. By Lemma 1, t is a map t₁ : I ⊗ W → u ↓ v₁ over the first factor, with a lift of its restriction to the end 0 along v ∘ –. That lift is a map a₀ : W → Hom_M(u₀, v₀).
3. u ↓ v₁ → I is cartesian, with fibres K at 0 and Hom_M(u₁, v₁) at 1, and transition – ∘ u. By the dual of Lemma 1, t₁ is a map r : I ⊗ W → K with a lift a₁ : W → Hom_M(u₁, v₁) of its restriction to the end 1.
4. So t is (a₀, r, a₁) with r₀ ≅ v a₀ and r₁ ≅ a₁ u. ∎

> **Lemma 3.** Let k ≥ 1, let u, v be points of D_kC, and let x₀, x₁ and y₀, y₁ be their 0-ends. Put K := Hom_C(x₀, y₁). Then
>
>     Hom_{D_kC}(u, v)  ≃  Hom_C(x₀, y₀) ×_{D_{k−1}K} I\(D_{k−1}K) ×_{D_{k−1}K} Hom_C(x₁, y₁).
>
> For k ≥ 2, σ* : D_{k−1}C → D_kC acts on homs through σ* : D_{k−2}K → D_{k−1}K.

*Proof.* Put M := D_{k−1}C.
1. Dᵏ is Dᵏ⁻¹ ⊗ I with its two ends collapsed to points, for each numeral k, up to the self-duality of the globe. The collapse Dᵏ → Dᵏ⁻¹ commutes with that isomorphism. So D_kC ≃ (I\M) ×_{M × M} (C × C), along the constant cells C → M.
2. A map Dᵏ⁻¹ ⊗ W ⊗ I → C that is constant at the ends of I is a map Dᵏ⁻¹ ⊗ W → Hom_C(x, y). So the hom of M between two constant cells x, y is D_{k−1}Hom_C(x, y).
3. Homs commute with limits. Use Lemma 2 for I\M, and at the two ends replace the homs of M by those of C.
4. For k ≥ 2 the collapse Dᵏ → Dᵏ⁻¹ is the collapse Dᵏ⁻¹ → Dᵏ⁻², tensored with I and collapsed at the ends. So σ* is induced by D_{k−2}C → D_{k−1}C, and Lemma 2 is natural in M. ∎

## 4. The induction

> **A(k), for k ≥ 1.** For every C that is `grpd_k`, in every context, σ* : D_{k−1}C → D_kC is `inv`.

**A(1)** is Lemma A1 of `reviews/components-test-check-2026-12-23.md` at j = 1. C is `grpd_1`, so D₁C is too. A point of D₁C is a 1-cell of C, which is `inv` at the last gap, so it lifts through σ*. By (G-abs) over D₁C, σ* has a section up to an `inv` cell. It also has the retraction given by a face. So it is `inv`. ∎ (An earlier proof used the target clause at p = q = 1.)

**A(k−1) ⟹ A(k), for k ≥ 2.** Put J := D_{k−1}C, F := D_kC, v := σ* : J → F. Apply (EQ-pt) to v.
- *Points.* A generic point of F is a k-cell of C. It is `inv` by (OBJ-k) at ⊤, so it is joined to a degenerate cell, and lifts to J.
- *Full faithfulness.* The comparison is Δ : [I, J] → (J × J) ×_{F × F} [I, F]. The right side is the comma v ↓ v. Over the target copy of J both sides are cocartesian, and Δ preserves the lifts. By (Det), fix the target at a generic point. Over the source copy both sides are then cartesian. By (Det°), fix the source. What is left is the map on homs, at generic points u, v of J:

      Hom_J(u, v) → Hom_F(σ*u, σ*v).

  By Lemma 3, at k − 1 and at k, it is induced by σ* : D_{k−2}K → D_{k−1}K, with K := Hom_C(x₀, y₁), and by identities on Hom_C(x₀, y₀) and Hom_C(x₁, y₁).
- *K is `grpd_{k−1}`.* A level-(k − 1) cell of 𝒦(X, K) is a level-k cell of 𝒦(X, C) with constant ends (P5 of the second reading). So it is `inv` in C, and in K by (LIFT-inv). Use (GRPD-intro).
- So σ* : D_{k−2}K → D_{k−1}K is `inv`, by A(k − 1). Hence Δ is `inv`, and v is `inv` by (EQ-pt). ∎

At k = 2, Lemma 3 at k − 1 = 1 reads D₀K = K, as it should.

**Proof of the Theorem.** X\C is `grpd_k` (P6 of the second reading), so take X = ⊤. For j ≥ k, C is `grpd_j`. By A(j) the map X′ → D_jC factors through σ*, up to an `inv` cell. So the cell is joined to a degenerate cell by an `inv` cylinder, and it is `inv` by (S-conj). ∎

### 4.1 Full faithfulness without (Det) [checked 2026-12-23, `reviews/inner-gap-4-1-check-2026-12-23.md`, P1–P3 applied]

*By "Check the strict inner interchange proof", after a suggestion in `reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md` Q1.* **This is the argument in use.** It replaces the steps with (Det) and (Det°) in the bullet "Full faithfulness" above, which stay as the idea at points. It uses no (Det), (G-abs), (W) or (INV-grpd). A(1) does not use (G-abs) either: v is monic (`collage-rule.md` §5, Proposition 3) and D₁C is a groupoid, so Lemma GM of `eq-pt-derivation.md` §2.1 replaces the section.

The idea is to compute the homs with both ends varying over a groupoid, instead of at a pair of points. Let k ≥ 2 and let C be `grpd_k`.

**Notation.** Let U be `grpd_1`. For families a, b : U → M put Hom_M(a, b) := U ×_{M × M} [I, M] over U. For an object K → U let D_j^U K be the object over U with

    Map_{/U}(W, D_j^U K)  =  the maps Dʲ ⊗ W → K whose composite to U is the constant one, through W → U.

So D_j^U K = D_jK ×_{D_jU} U, along the constant cells U → D_jU. In the same way I\_U K := D₁^U K.

1. **D_jU ≃ U.** For j = 1 this is A(1). For j ≥ 2 it is A(j) at U, which is `grpd_j`. Only j = k − 2 and j = k − 1 are used below, so this is the induction hypothesis. So D_j^U K ≃ D_jK, over U, and σ* : D_{j−1}^U K → D_j^U K is the absolute σ* of the total object K.

2. **Lemmas 1–3 with a groupoid of parameters.**
   - *Lemma 1.* Let E → U × I be such that E → I is cocartesian with lifts constant in U. Apply Lemma 1 to E → I and to U × I → I, and take the fibre over the given map T → U. This gives Lemma 1 with Map_{/U × I} and Map_{/U} in place of Map_{/I} and Map.
   - *Lemma 2.* Let u, v : U → I\M, that is, maps U × I → M, since I ⊗ U ≃ I × U by the source clause with U in the right block (it rests on Lemma A1). A map W → Hom_{I\M}(u, v) over U is a map I ⊗ W → [I, M] over the ends (u, v). It is a map into 𝓔 := (U × I × I) ×_{M × M} [I, M], over U and over the diagonal of I. 𝓔 is cocartesian over the second I and, at an end of it, cartesian over the first. The lifts are constant in U. So the proof of Lemma 2 applies, with Lemma 1 over U.
   - *Lemma 3.* Let u, v : U → D_kC with 0-ends x₀, x₁, y₀, y₁ : U → C, and K := Hom_C(x₀, y₁) → U. Then, over U,

         Hom_{D_kC}(u, v)  ≃  Hom_C(x₀, y₀) ×_{D_{k−1}K} I\_U(D_{k−1}K) ×_{D_{k−1}K} Hom_C(x₁, y₁),

     with D_{k−1}K for D_{k−1}^U K, by step 1. In step 2 of the proof of Lemma 3, a map Dᵏ⁻¹ ⊗ W ⊗ I → C that is constant at the ends of I, with ends x and y, is a map Dᵏ⁻¹ ⊗ W → Hom_C(x, y) over the constant map to U. That is the definition of D_{k−1}^U. The naturality in M is as before, so σ* acts through σ* : D_{k−2}K → D_{k−1}K.

3. **The total K is `grpd_{k−1}`.** Here U := Core(J)², J := D_{k−1}C. By (GRPD-intro) it is enough that the universal (k−1)-cell of K at the last gap is `inv`. It lies over a constant cell of U, since C_{k−1}U ≃ U at the last gap, by the datum of U and T0 of `k-core-theorem.md`. Cotensors preserve pullbacks, so its restriction to the fibre over a point p of U is the universal (k−1)-cell of K_p. By `g-abs-uses.md` §5, Corollary 2, it is enough that this is `inv` for a generic p. That fibre is a hom of C at two points, which is `grpd_{k−1}` by the bullet "*K is `grpd_{k−1}`*".

4. **Over U.** By A(k − 1) for the total K, the map σ* : D_{k−2}K → D_{k−1}K is `inv`. So by 2 the map Hom_J(u, v) → Hom_F(σ*u, σ*v) over U = Core(J)², at the two projections u and v, is `inv`. This map is the restriction of Δ to Core(J)².

5. **From U to J².** Δ is a map over J × J. Restrict it to J × Core(J). Over this base both sides are cartesian: a two-sided fibration whose second base is a groupoid is cartesian over the product. Δ preserves the lifts. Core(J × Core(J)) ≃ Core(J)², so Lemma D⁻ of `rule-replacements.md` B.2 makes the restriction `inv`. Over the target copy of J both sides are cocartesian, Δ preserves the lifts, and Δ is `inv` over Core(J) by what was just shown. So Lemma D⁺ makes Δ `inv`. ∎

*The base I in Lemma 1.* Its step 4 tests a map at the two vertices of I by DESC₁. This uses no (G-abs).

*No circle.* A(k) uses A(k − 1) for another object, in the same context. Corollary 2, D^±, Lemma GM and (EQ-pt) do not use (OBJ-k) in an inner gap for k ≥ 2.

## 5. Checks

- *Circularity.* (EQ-pt) uses (GLB-Σ), (tr-lift), (FIB-tr) and FULL at points. (Det) uses (INV-pt) and (G-abs). None of them uses (OBJ-k) in an inner gap: where r6-eq-pt §4 needs a groupoid of pseudo arrows, it reads the square from the product mark. The induction is on an external numeral, so the evidence given to (EQ-pt) is complete each time.
- *Last-gap rules used:* (OBJ-k) and (OBJ-1) at the last gap, from the datum (Lemma U).
- *Example.* Let C be a (1,1)-category, so `grpd_2`. D₁C is its category of arrows with commuting squares. Lemma 3 at k = 1 gives, with K a set and I\K ≃ K, the pairs (a₀, a₁) with v a₀ = a₁ u. D₂C is the same category, as A(2) says.
- *Where it would fail.* Let C have a non-invertible 2-cell. Then K has a non-invertible arrow, and K → I\K is not `inv`. So the homs of D₁C and D₂C differ already at identities, as they should.

## 6. The relative form

GT′ is stated for h : S → Z and p : S → B. The argument above also works for p : S → B with the relative `grpd_k` datum, with vertical cells in place of all cells, for k ≥ 2 given k = 1. The base case would need a relative form of Lemma A1, which is not written. The target clause at p = q = 1 **relatively** would also give it: if Z → B is relatively `grpd_2` and the image of t in B has the mark, then t has it. This is sound for the same reason: a mixed cell of t has level ≥ 2 and its image is invertible. It is not in the kernel. `object-marks-as-data.md` §2.4′ item 1 derives it from GT′, so from 𝔻.

The spec reads the relative mark (`rel(p; e)`) at the last gap only, so this form is not needed now. If the plan of `object-marks-as-data.md` §2.2 to read it at every gap is adopted, the relative clause should be added with it. The form with a map h is not covered. I found no use of it besides (OBJ-gap).

## 7. Items

| Item | Owner |
|---|---|
| (GLB) cut down to (GLB-Σ) on the left, 𝔻 → ℕ and the globe-restricted derived forms removed (spec §§3.9, 8.1, sheet): **done 2026-12-23** | "Rewrite the kernel summary sheet" |
| The relative form, if `rel` is read at every gap | "Derive groupoid marks from the core" |
