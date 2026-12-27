# (G-abs) for families in 1-types: a model where it fails

*2026-12-23, ledger E28. Thread "Find unbiased rules for the kernel". Argument level. **Checked 2026-12-23**, `reviews/g-abs-one-type-fibres-check-2026-12-23.md`: correct, with two additions (V1, t under the binders of BREP; V2, marks with infinitely many clauses). It answers the case left open by Proposition 2 of `reviews/g-abs-germ-separation-check-2026-12-23.md`.*

## 0. Outcome

| Fibres of r : P → G | (G-abs) from the other rules, for an arbitrary term t(g) |
|---|---|
| sets | derived (Proposition 2 there, checked) |
| 1-types, already for G = ℕ, a set | **no**: the model below |
| not truncated | no: also `g-abs-uses.md` §6 (checked) |

So Proposition 2 is sharp. The model also satisfies (W) and (INV-grpd) of `g-abs-uses.md`, so those are weaker than (G-abs) already for 1-types. Like the other models, it does not decide admissibility: t is a value of the model, and no closed context of the kernel is shown to produce it.

The idea: each of infinitely many fibres P_n has a point, but the point of P_n exists only from stage n on. A section over ℕ would need one stage for all n. Sets do not see the stages, so FULL and point detection survive.

## 1. The model

*Stages.* For a finite F ⊂ ℕ let B_F := ∏_{n∈F} S²_n, a finite simply connected complex. Let 𝒳₀ be the hypercompletion of the limit, over finite F, of the ∞-topoi Spaces/B_F. Let U_j ∈ 𝒳₀ be the pullback of the object pt → B_{{0,…,j−1}}. The slice 𝒳_j := 𝒳₀/U_j is the same construction with the spheres of index ≥ j only. Pullback q_j* : 𝒳_j → 𝒳_{j+1} is base change along U_{j+1} → U_j. Let 𝒳 := colim_j 𝒳_j, as categories: a filtered colimit of slices, like the filter quotients of Rasekh (arXiv:2001.10088), which use slices over sub-objects of ⊤. An object or a map of 𝒳 is one at some stage, and a finite diagram commutes in 𝒳 iff it does from some stage on.

*Why slices.* A base change q_j* has both adjoints. So it preserves all limits, colimits, internal homs and dependent products. This is what §4 needs for the residuals A\C and C/A of chapter 8, with A arbitrary.

*ω-categories.* Take colim_j ωCat(𝒳_j), with constant finite shapes. A context is read as the space of its data in 𝒳, and x : ⊤ → L ranges over the space Γ(L₀), with Γ L := Map_𝒳(⊤, L) = colim_j Map_{𝒳₀}(U_j, L). A term in a context is any section over that space.

## 2. Facts

Let L_* be the stalk at the base point of all the spheres.

1. **Γ L ≃ L_*.** It is enough to show this in the limit of topoi before hypercompletion, since hypercomplete objects are a full subcategory and Γ is computed there. The B_F are finite complexes, so all pushforwards in the system, and global sections at each stage, commute with filtered colimits. Hence L is the filtered colimit of the objects π_F* L_F pulled back from finite levels. For M over B_F, the sections of π_F* M at stage j are the colimit, over finite F′ ⊇ F, of the sections of M over B_{F′∩[j,∞)}. Take the colimit over j first: for fixed F′ the set F′ ∩ [j, ∞) is empty for large j, which gives M_*. So Γ preserves finite limits and the colimits formed at a stage.
2. **Sub-objects.** A 0-truncated object is the filtered colimit of its pushforwards to finite levels. These are 0-truncated over a simply connected B_F, so they are constant sets. So the 0-truncated objects of 𝒳_j are the constant sets. Sub-objects of L are sub-objects of its 0-truncation, so they are the subsets of π₀(L_*) = π₀(Γ L), at every stage. Hence every set of points of L closed under paths is a sub-object, a map factors through it iff it does so on points, and a monic map that is onto on points is invertible.
3. **Γ detects invertible maps.** For truncated maps by induction: the diagonal is less truncated and Γ inverts it, so it is invertible, the map is monic, and fact 2 applies. For a general f at stage j, let f = h ∘ c with c n-connected and h n-truncated. The stalk h_* is n-truncated, and it is n-connected because f_* is invertible and c_* is n-connected. So h_* is invertible, and so is h. This holds for every n, so f is ∞-connected, and it is invertible because 𝒳_j is hypercomplete.
4. **Fibres.** By 3, a map over X is invertible iff its base change at every point ⊤ → X is.

## 3. (G-abs) fails

Let G := ℕ, a constant set. Let A := ℤ/2 and let e_n ∈ H²(S²_n; A) be the generator. Let P_n → ⊤ be the object with fibre K(A, 1) classified by e_n, pulled back from B_{{n}}, and P := ∐_n P_n → ℕ, an object of 𝒳₀.

- *A term.* From stage n + 1 on, the class e_n is 0, so P_n has a point. Points of ℕ in 𝒳 are the numbers n. So a choice of points is a term n : ⊤ → ℕ ⊢ t(n) : ⊤ → P over n.
- *No map.* A map ℕ → P over ℕ lives at some stage j. For n ≥ j it gives a section of P_n over 𝒳_j. Restrict it along Spaces/S²_n → 𝒳_j, the inclusion of the n-th sphere. Then e_n = 0 on S²_n, which is false.

Both ℕ and P are groupoids, and the fibres of P → ℕ are 1-types. ∎

*A double cover given at points.* This is the smallest open case of `reviews/g-abs-families-of-sets-check-2026-12-23.md` §4: P := G × Bℤ/2, and t(g) : ⊤ → Bℤ/2. It fails in the same model. Take the groupoid G := ∐_n P_n, with P_n as above.
- At points, Γ G ≃ ∐_n Bℤ/2. Let t be the identity of Bℤ/2 on each summand, so t is not trivial on the loops of any P_n.
- Let f : G → Bℤ/2 be a map at stage j, and let n ≥ j. Restrict to Spaces/S²_n. There P_n is the space over S²_n with fibre Bℤ/2 and class e_n. In its homotopy sequence, π₂(S²) → π₁(Bℤ/2) = ℤ/2 is onto, so this space is simply connected. Hence f is trivial on it, and on its fibre Bℤ/2.
- So f g ≅ t(g) fails on P_n. A map G → Bℤ/2 exists, but none agrees with t. ∎

So a double cover of a groupoid that is given at a generic point need not be the fibre of an object over it, as far as the other rules go.

*Agreement with what is known.*
- With sets in place of K(A, 1) the example disappears, since sets are constant. This is Proposition 2.
- The proposition in `reviews/g-abs-uses-s6-check-2026-12-23.md` §2 does not apply. 𝒳 is not an ∞-topos: ℕ is not the coproduct of its points in 𝒳, although it is at each stage.

## 4. The other rules

- *FULL, (EQ-pt), (tr-lift) at every χ, (tr-cc), (GLB), (MIX-intro), (GRPD-intro), the ∀-clauses of the marks, (W), (INV-grpd).* Each concludes that a map is invertible, or that a map factors through a sub-object, from its values at points. Facts 2–4.
- *(CYL-ind).* Path induction in the space of points.
- *BREP, DESC, (FIB-tr), chapter 8.* They hold in ωCat(𝒳_j) for each j, to the extent assumed in `primitive-rules.md` §4. They pass to 𝒳 because base change to a slice preserves every construction made in an ∞-topos from finitely many given objects and maps by limits, colimits, internal homs and dependent products. So the universal property of an object formed at stage j holds at every later stage, and so in 𝒳.

So no derivation of (G-abs) for 1-types is uniform in t. The model has dependent products, so adding these would not help either.

## 5. Check hardest

1. The last item of §4, for initial models of BREP: that the initial model at stage j, pulled back to a later stage, is initial there.
2. Fact 1, for objects that are not truncated.
3. That 𝒳₀/U_j is the construction with the spheres of index ≥ j, also after hypercompletion.

## 6. Open

| Item | Owner |
|---|---|
| Is (G-abs) admissible, i.e. does every t(g) that the kernel can write come from a map? | argued **yes** for terms with visible bodies, `reviews/universe-families-over-a-groupoid-reading-2026-12-27.md` §5; a second reading of its §2 is open. Opaque terms: "Check the strict inner interchange proof" (item (b) of `g-abs-uses.md` §8) |
| ~~The question on double covers~~ | answered in §3: refuted by the model |
| ~~Independent check of this note~~ | done |
