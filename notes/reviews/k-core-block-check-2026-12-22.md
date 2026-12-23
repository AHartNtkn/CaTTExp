# Independent check of `groupoid-core.md` §1.20 (closure of the k-test under the stage pushouts)

2026-12-22, thread "Build one integrated Agda kernel", at the coordinator's request. Checked by hand, at argument level. Theorem A of the PR 2087 review is taken as given.

## Verdict

**The pseudo-constructor correction is right. (K1) is right. (K2) fails as stated, and so the reduction does not follow yet.**
- **The failure.** A stage of the zig-zag is not a free fibration on a map, and the maps between stages that the sequential colimit needs do not exist (counterexample in §1).
- **The repair.** Take one free tower and localise it once. The localisation is a pseudo pushout. Then the induction closes, by the induction hypothesis at k − 1. That repair is argued here, not checked.
- **(K3)** needs one precision: what M is, and that the map preserves cocartesian cells.
- **k = 1** passes, using (SUB-cons). **k = 2** at D² ⊔_{∂D²} D² passes by the repaired route, and shows the stated (K2) computing the wrong hom.

Write H_k(h) for "h sends every cell of level ≥ k to an invertible cell", and S = A ⊔_C B, as in §1.20.

## 1. (K2): the homs of a pseudo pushout

**As stated it fails.** Take A = (x → y) = D¹, B = (y → z) = D¹ and C = {y}, so S is the free composable pair, with Hom_S(x, z) = {g f}.
- F₀ = L_A(x) has fibres {1_x} over x and {f} over y.
- Its restriction to C is U₁ = {f}, at y, and F₁ = L_B(u₁) has fibres {f} over y and {g f} over z.
- Its restriction to C is U₂ = {f} at y. Then F₂ = L_A(u₂) has fibre {1_y ∘ f} over y and **nothing over x**.
- So there is no map F₀ → F₂ over A, and "the colimit in fibrations over each side" has no sequence to take the colimit of.
- If x is added back as F₂ := L_A(x ⊔ u₂), the fibre over y holds f twice, once from F₀ and once from U₂, and nothing identifies the two copies.

At D² ⊔_{∂D²} D² (§3), the same double counting gives the wrong hom. So each stage must be a **pushout** in Fib(A) of free fibrations, which is the standard alternating left Kan extension for the left adjoint of Fib(A) ×_{Fib(C)} Fib(B) → Fib(A). That brings in exactly the localisation that the author's "where to look" item 4 hoped to avoid. Colimits in Fib are Loc_W of the free fibration on the colimit of totals (spec §9.2, (LOC-fib)), and this is not a colimit along preserving maps.

**Can the kernel form the family? Not as one INIT object over ℕ × A ⊔ ℕ × B with these stages.**
- The *free-only* graded tower is presentable. It has a sort T over the grade, a point at grade 0, and step operations whose sources are finite limits T ×_A C ×_B [⟦D¹⟧, B] (finite-limit sources, K-I16), so its initial model has T_{j+1} = Φ(T_j).
- The *correct* tower needs the identifications at each stage. In a signature these are `inv` cells into a based sort, or fibration laws as `inv` cells. Since the S77(u) repair (PR 1561, `Binder/Init` `invOK`), INIT refuses an `inv` cell into a based sort. **[Corrected 2026-12-22, `reviews/init-inv-cell-based-sort-check-2026-12-22.md`: this is true of the Agda checker only. `invOK` is stricter than the spec, as PR 1561 records. Spec §9.3 admits an `inv` cell whose base part is `inv`, and the identifications here lie over one point, so their base parts are `inv`. The per-stage localisation below is what still blocks the stagewise tower.]** The alternative, a recursion that calls (LOC-fib) or DESC at each stage, is a recursion into Fib over ℕ, a large elimination, which the kernel has no former for.
- So the family as described cannot be formed.

**Repair [argued, not checked].** Do not localise stage by stage:
- Let T be the free-only graded tower above, which INIT forms, and let colim T be its sequential colimit.
- Hom_S(s, –) restricted to A is Loc_W of the free fibration on colim T, for W the cells identifying the duplicated copies: the comparison cells of the counits over C.
- This is the general description of colimits in Fib, with one localisation at the end. Encode–decode, by DJ_L and DESC₁'s map clause, then identifies it with L_S(s) as §1.20 says.
- The localisation is a pseudo pushout G ⊔_{W × D¹} W.

## 2. (K1) and (K3)

**(K1).** Right, given (GLB-Σ) at the tail premise of SUB-uni, which W3 of the globe-tests check asks to be stated.
- (⇒) is whiskering.
- (⇐): through the collapse q′, a cell of level ≥ k at U ⊗ ΣA is a pair of poles plus a cell of level ≥ k − 1 in the hom over U.
- (G-abs) is used only to assemble the test from points. That is its intended use, with G := U grpd_1.

**(K3), totals.**
- The factorisation needs E → M to be a map of fibrations: M a fibration over a base that receives U_j, and E → M preserving cocartesian cells. Then a cocartesian lift goes to a cocartesian lift of an invertible base cell, which is invertible.
- §1.20 leaves M as Hom_Y(h s, –) and "compatibly" undefined. State it as a map of fibrations over U_j → (base of M).
- The variance at higher levels comes from (CF-hom)'s alternation, which is part of the Fib data. A cartesian level factors as vertical then lift, in the other order, and the composite of two invertible cells is invertible either way. So DESC^∘ is **not** needed here, and "where to look" item 2 can be dropped.

**(K3) with the repaired (K2).** Three operations remain, in order.
1. The free-only tower: pieces are homs of A, B, C and totals U_j. They pass H_{k−1} by (K1) at the legs and by (K3) totals, by induction on j.
2. Its sequential colimit: Theorem A.
3. The final localisation, a pseudo pushout of maps into M that pass H_{k−1}: this is the **induction hypothesis at k − 1**, closure of H_{k−1} under pseudo pushouts.

So the induction on k closes. The base case H_1 is Core's lifting, below. The only new lemma is that the localisation's three legs pass H_{k−1}. W maps to invertible cells because each duplicate pair maps to one cell of Hom_Y.

## 3. The pseudo constructor, the reduction, and small cases

**Pseudo constructor: correct.** With a lax constructor B ⊗ Dⁿ → X, the mixed cell of a j-cell of B (j ≥ 1) with the top of Dⁿ sits at level j + n ≥ k. Its image is a naturality cell of a lax transformation with invertible components, and that need not be invertible. Example: a lax transformation between constant maps D¹ → Y whose components are identities and whose naturality cell is any non-invertible 2-cell. With B → [Dⁿ, X]^♮, the cells of a pseudo cotensor are invertible when their components at the points of Dⁿ are. The other claims of the correction follow.

**Reduction of the k-cores to the low-core comparisons over 𝔻 → ℕ.** It follows only after the §1 repair. It also needs the comparisons of §6 of the check as terms uniform in n, by ℕ-recursion, as (GLB)'s premises are met. With the repair it is a plausible route, not yet a proof. The request should offer it as a route, as §1.20 already says, with the repaired (K2).

**k = 1.** H_1(h) means h factors through Core(Y) = Sub(Y; ; inv).
- The legs give ⟨h_A⟩, ⟨h_B⟩, ⟨h_C⟩.
- The two composites C → Core(Y) are joined after ι by an `inv` cell, made of ε's. (SUB-cons) (Proposition H) lifts it.
- The pseudo pushout's universal property gives S → Core(Y), with ι ∘ ⟨h⟩ ≅ h by uniqueness. So H_1(h) holds, since marks are carried along `inv` cells by the (COH) clauses.
- So the base needs (SUB-cons), which §1.20 does not mention.

**k = 2, S = D² ⊔_{∂D²} D²** (two 2-cells α, β : f ⇒ g : x → y; h α and h β invertible).
- Hom_S(x, y) is the pseudo pushout D¹ ⊔_{∂D¹} D¹ (two parallel arrows α, β from f to g). Its map to Hom_Y(h x, h y) sends α and β to invertible cells, so it passes H_1 by the k = 1 case. So H_2(h) holds, as it should.
- The stated (K2) at s = x:
  - F₀ = L_A(x) has fibre D¹ = (f → g) over y.
  - Restricted to C (which has x, y, f, g), U₁ = {1_x} ⊔ D¹.
  - F₁ = L_B(u₁) has, over y, Hom_B(x, y) ⊔ Hom_B(y, y) × D¹ = D¹_β ⊔ D¹_α, with f and g each **twice**.
  
  The sequential colimit of such stages, where it can be formed, does not identify these copies. So it is not Hom_S(x, y). The repaired route's one localisation identifies exactly these pairs, and its pushout is the k = 1 instance.
- In this example C contains x and y, so the hom is a pushout of homs. A real zig-zag needs x ∈ A \ C and y ∈ B \ C. The first example of §1 is the smallest such case.

**Remark.** If SUB's tail profile Sub(Y; [], …, []; inv) is available, the closure is immediate at every k, by the k = 1 argument with the k-core in place of Core. That is the "trivial in the ambient" argument, done internally. So the block matters only for the aim of this line, which is getting the k-cores without SUB's tail. Say so in §1.20, so a reader does not take "circular" to mean the argument fails in the kernel as it stands.

## Owners

- The repair of (K2), the precision in (K3), the (SUB-cons) dependency of the base, and the remark: "Get the groupoid core by comprehension", the author.
- The interaction with S77(u): withdrawn (see the correction above). The spec admits these cells, and only the Agda `invOK` refuses them.
