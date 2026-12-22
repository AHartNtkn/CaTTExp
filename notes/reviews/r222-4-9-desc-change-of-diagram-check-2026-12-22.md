# Check of DESC's action at changes of γ and Γ (`r222-full-kernel.md` §4.9)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the coordinator's request. Text: §4.9 as of PR 1754, whose change-of-Γ paragraph PR 1756 aligned with the check of §4.8, by "Settle what the surface may identify". Rule: spec §9.2. By argument; nothing here is machine-checked.*

**Verdict: CORRECT WITH FIXES, and the flagged assumption is proved.** Base change of the half-adjoint Fib data is derivable at every CF-hom level (§1). The transported descent datum meets the one-cell boundary condition at d = 2 and 3, and at every d (§2). Two steps of §4.9 needed a different reason (D1, D2), and one needed the compatibility it uses stated (D3). The change of Γ rests on §4.8, checked in `brep-change-of-theta-check-2026-12-22.md`.

## 1. Base change of Fib data (the assumption)

**Proposition BC.** Let p : E → X carry Fib(X)'s data, and let the square (E′ → E, p′ : E′ → X′, a : X′ → X) be a pseudo pullback. Then p′ carries Fib(X′)'s data, derived in the kernel, and E′ → E preserves distinguished cells at every level.

The square need not be a chosen pullback. In particular, a square with equivalences on both horizontal sides qualifies.

**CF-1.** Write A := [⟦D¹⟧, E]^♮, K := (p ↓ X)^♮, D := [⟦D¹⟧, X]^♮, and A′, K′, D′ for E′ → X′. Let q : K → D be the projection.
1. *r′^♮ is a base change of r^♮.* Maps into a marked cotensor are maps out of W × ⟦D¹⟧, so [⟦D¹⟧, –]^♮ preserves pseudo pullbacks, and A′ ≃ A ×_D D′. Also K′ = E′ ×_{X′} D′ ≃ E ×_X D′ ≃ K ×_D D′. Under these, r′ is r ×_D D′. So it is enough to put (ℓ, η, ε, τ_ℓ) over D. The primed data are then lifts through the universal property of the pullback.
2. *ℓ, η, ε are over D.* A lies over D by qr. For ℓ: q r ℓ ≅ q by (qη)⁻¹. For η: its image composed with (qη)⁻¹ is an identity, by (DES). For ε : ℓr → 1 one needs ν_ε : qrε ≅ (qηr)⁻¹. That is q applied to the triangle **τ_r : rε ∘ ηr ≅ 1**. It is not a datum, but spec §9.2 derives it for these r. This is the only place where the special form of r^♮ is used.
3. *τ_ℓ is over D, after a correction.* The image of τ_ℓ : εℓ ∘ ℓη ≅ 1 is one identification of qrεℓ ∘ qrℓη with 1. A second comes from ν_ε at ℓ, and from rℓη ≅ ηrℓ (naturality of η, with η `inv`). They need not agree: this is a swallowtail condition, and the half-adjoint data do not contain it. Their difference is an `inv` automorphism of the identity cell of qrℓ. Transported along qη, it is an automorphism ω of the identity cell of q. Replace ν_ε by ν_ε · (ω ▹ r)⁻¹. At ℓ this changes the second identification by (ω ▹ rℓ)⁻¹. Naturality of ω at η says that ω ▹ rℓ is ω transported along qη, which is exactly the difference. So the defect is gone, and τ_ℓ lifts.
4. *Marks.* The D′-components of η′, ε′ and τ′_ℓ are `inv`. A cell into a pseudo pullback is `inv` when its two components are. So η′, τ′_ℓ and the naturality cells of ε′ are `inv`. ε′ is `inv` at a point exactly when ε is at its image.

No swallowtail is asked of the result, so the correction in 3 is not repeated one dimension up. With τ_r also a datum, one would be: this is another reason for the half-adjoint form.

**CF-hom.** [⟦D¹⟧, –] is right adjoint to – ⊗ ⟦D¹⟧, so it preserves pseudo pullbacks, and
```
Hom_{E′}(x′, y′)  ≃  Hom_{X′}(p′x′, p′y′) ×_{Hom_X(px, py)} Hom_E(x, y)      over T′ := E′ × E′ → T := E × E.
```
So p′_{x′,y′} is a base change of the generic p_{x,y}. The data for p′ at its generic pair come from the generic data for p, as the clause "given at the generic pair, and pulled back" wants. The dual of the CF-1 argument gives this level's clause. It holds whether the cotensor at this level is read fibrewise over T or not, since both forms preserve pseudo pullbacks. The derived hom map again sits in a pseudo pullback square, so the argument repeats. Induction on the level gives each clause of the tower, and each uses only the data of the same level of p.

**CF-wh.** By 4, a cell of Hom_{E′} is distinguished exactly when its image in Hom_E is. Whiskering commutes with E′ → E, so CF-wh for p gives it for p′.

**Cells.** A k-cell of Fib(X) is a k-cell over X with its mates. Its base change is the induced k-cell of pullbacks. The mates have `inv` naturality cells by 4. ∎

*Consequence.* For an equivalence c : X → X′, the map c ∘ p : E → X′ carries Fib(X′)'s data, with the same total space, as the square (1_E, c⁻) is a pseudo pullback. This is the convenient form for §2.

## 2. The transported datum and the boundary condition

Let C : γ ⇒ γ′ be the `inv` cylinder, with c_x : γ(x) ≃ γ′(x). For a variable v of dimension d, read C_v as an `inv` cell
`C_v : c_y ∘ γ(v) ≅ γ′(v) ∘ (c_x ⊗ Dᵈ⁻¹)` between maps B_v → γ′(y), which restricts on ∂B_v to C_{∂v}, assembled from the lower C's.

**Definition of e_C.** E′_x := E_x with p′_x := c_x ∘ p_x. Let k_v : B_v ×_{γ(x)} E_x ≃ B′_v ×_{γ′(x)} E_x be induced by c_x ⊗ Dᵈ⁻¹. Put E′_v := E_v ∘ k_v⁻, over γ′(v) by C_v. The boundary cell is b′_v := b_v ▹ k_{∂v}⁻, where b_v : E_v|_{∂B_v} ≅ E_{∂v}.

**d = 2** (v : f ⇒ g). ∂B_v is two copies of γ(x). At d = 1, k is an identity up to a unitor, so E′_f = E_f. The cell b′_v is b_v on both copies, and it lies over γ′ because C_v ends at C_f and C_g. ✓

**d = 3** (v : w ⇛ w′, with w, w′ : f ⇒ g). ∂B_v = γ(x) ⊗ ∂D², two copies of γ(x) ⊗ D¹ glued along f and g. Here E_{∂v} is glued from E_w and E_{w′} by b_w and b_{w′}. The k's are natural in the globe, so E_{∂v} ∘ k_{∂v}⁻ is glued from E′_w and E′_{w′} by b′_w and b′_{w′}. It is therefore E′_{∂v}. So b′_v is **one** cell on the whole circle, as the rule asks. It lies over γ′ because C_v is one cell whose restriction to the whole boundary is C_{∂v}. ✓

*Against the d = 3 counterexample.* With E_x = ⊤ and E_y = BG, two independent identifications on w and w′ differ by an element of G at a pole. Precomposing one circle-indexed cell with an equivalence keeps that element 1. A transport defined face by face, with C_w and C_{w′} chosen separately, could create one. So the definition must use C_v whole.

*Every d.* The same argument, with ∂Dᵈ⁻¹ for the circle.

*Marks.* κ′_v is κ_v conjugated by the C's and by the comparison of the two lift structures, since E → E′ keeps distinguished cells (§1). This is so at both parities. So it is `inv` when κ_v is.

**Change of Γ.** For σ(v) = K⁺ ; v′ ; K⁻, the datum over σ(v) is a composite along (d−1)-cells. Since PR 1756, §4.8 builds σ(v) as a lid by Lemma F of `mark-schemes.md` §9.6. A lid is again a composite of v′ with coherences and whiskers, so the same argument applies, one composition at a time.
- *d = 2.* The ends of the composite are E_{σ(f)} and E_{σ(g)}, by the outer ends of b_{K⁺} and b_{K⁻}. ✓
- *d = 3.* The boundary cell of the composite takes the source half of b_{K⁺} and the target half of b_{K⁻}. They must agree at the two poles. The mismatch is the product of the mismatches of the two halves of b_{K⁺}, b_{v′} and b_{K⁻}. Each is trivial because each b is one cell on the circle. ✓ So the one-cell clause is closed under composition. The two-face clause has mismatches in G, which multiply.
- E_K is an `inv` coherence between composites of the data. So it is pseudo along E_x, and it meets the pullback clause, not only the "any cell over Q ⊗ D¹" form that the rule rejects.

## 3. Fixes to §4.9

- **D1 (step 2).** The assumption is replaced by Proposition BC. "The data are lifts" is not enough by itself: ε lifts only by τ_r, and τ_ℓ lifts only after the correction by ω.
- **D2 (step 3).** Passing from γ to γ′ is not a substitution at the end Γ × {1}, because the fibrations E_x move as well. The definition of e_C is the one in §2.
- **D3 (step 4).** θ : R_μ(s_C⁻ˡ* glue(e)) ≅ e_C needs components at the variables and at the b_v. At x it is the β of s_C at the leg x with gp(e)'s comparison. At v it is the β at the cocone cell over v, which is one head for each generator, with C_v. It restricts to the boundary because that head does. So θ is a cell of Desc^μ. The rest of steps 4 and 5 holds: θ is `inv`, so DESC₁ applies at every μ, and v is `inv` by (LIFT-inv).

## Correction after the second check

A second independent check (`desc-change-of-gamma-check-2026-12-22.md`) was written at the same time.
- **Its K1 is right, and this review missed it.** The colimit is μ(Cocone(Γ; X)[γ]) (spec ch. 6), so γ and Γ sit in BREP's bound context Δ, not in its cone target. Step 1 of §4.9 needs K1's argument (INIT-J2 on model morphisms out of the colimit), not §3.5. For the same reason "The change of Γ rests on §4.8" above holds only for the choice of σ and the lids. The colimit part rests on K1. §§1–2 here do not depend on this: they use only that s_C is an equivalence that commutes with the legs up to `inv` cells, which K1 supplies.
- **On K2 the two agree in the conclusion.** K2 says that ε′ and τ′_ℓ are lifts with comparisons. That needs steps 2 and 3 of Proposition BC: τ_r for ε′, and the correction by ω for τ′_ℓ.

## 4. What is left

- For the change of Γ, the choice of σ (the general-context contractibility of §4.6), as in §4.8.
- Proposition BC and §2 are not in Agda. The correction by ω lives one dimension above the existing shadow (`Descent/HalfAdjointCF1`, where triangles are equations and ω is trivial).
