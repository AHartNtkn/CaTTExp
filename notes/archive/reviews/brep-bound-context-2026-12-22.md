# Independent check: BREP under changes of the bound context

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), 2026-12-22, ledger S66(c). Subject: `r222-full-kernel.md` §3.6 (PR 1275) and its hypothesis (N_Δ), with `binder-representability.md` Proposition B.4. BREP's rules are cited from spec §9.3. x ~ y means "joined by an `inv` term". "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized.*

## 1. Verdict

**The claim of §3.6 holds at sketch level, by a shorter argument that does not use (N_Δ) or Proposition B.4.** The argument of §3 is this reviewer's own, so it needs a check by someone else.

| Step of §3.6 | Verdict |
|---|---|
| 1. Transport of declarations, e and e⁻ | holds after two repairs (§2) |
| 2. Models and strong morphisms, (N_Δ) | **not needed**. Steps 3 and 4 never use it |
| 3. The comparison c := Λ_{Δ′}(q) | holds |
| 4. "Substitution along e⁻ is essentially bijective, because cones transport along those cells by T" | **wrong reason**. T changes the diagram θ. It does not compare p[e⁻e] with p for an arbitrary cone p. The BREP cone rule does (§3) |
| (N_Δ) itself | **proved** for terms out of an object over Γ, and for κ : S → S′ when S and S′ satisfy the target condition. For other sources (for example coproducts and X ⊗ X) it still needs the span translation of every head in κ (§4) |

**Scope.** As for §3.5: diagrams θ whose generators have variables as faces. Compound faces stay with S52(b2′).

## 2. Step 1: transport of declarations

**First repair.** "Substitute the comparisons for the earlier declarations into the later types" is not enough. A_d is read over Δ and A′_d over Δ′, and replacing an earlier d₀ by e(d₀) in A′_d gives a type that is not ≈ A_d. What is needed is the `inv` cylinder with ends d₀ and e(d₀), whose component exists because e(d₀) is d₀ conjugated by `inv` cells. The actions of the heads of A_d, applied to that cylinder and to the ≈-steps, give κ_d : A_d → A′_d[e]. This is the induction hypothesis, with (C1) only.

**Second repair.** Building e⁻ separately from the inverses κ_d⁻, and then joining e e⁻ and e⁻ e to the identities, uses compatibility of actions with composition, that is (C3) and (C4). This can be avoided.

Call a substitution s between the two extended contexts *of conjugation type* if it fixes Γ and the sorts and sends each declaration to a conjugate of the corresponding one by `inv` cells over earlier declarations. e is of this type.

**Lemma 1 (sections).** Every s : Δ₁ → Δ₂ of conjugation type has a section s⁻ : Δ₂ → Δ₁ of conjugation type, with an `inv` strong model morphism s ∘ s⁻ ≅ id over identity carriers.
*Sketch.* Build s⁻ and the morphism m together, along Δ₂. At a declaration d, conjugation by `inv` cells is essentially surjective (Lemma G, and FHM 3.2.14 inside a hom). Let s⁻(d) be a preimage of d, moved along the part of m already built. The witness is the component of m at d. s⁻(d) is then again a conjugate of d by `inv` cells. ∎

The components of m are the invertible cells that spec §9.3 asks of a model morphism, so m is strong.

## 3. The comparison and its inverse

Let Δ₁, Δ₂ stand for Δ, Δ′ in either order, with cone targets θ₁, θ₂. The data are:
- a substitution s : Δ₂ → Δ₁ of conjugation type, that is, a model of Δ₁ in context Γ, Δ₂;
- a map R : Cone(W; θ₁[s]) → Cone(W; θ₂) over Γ, Δ₂ that is essentially bijective, natural in the apex W, and stable under substitution. Transport T of §3.5 along an `inv` cylinder θ₁[s] ⇒ θ₂ is one.

Put c_{s,R} := Λ_{Δ₂}(R π_s) : ∀Δ₁.Φ₁ → ∀Δ₂.Φ₂. The author's c is c_{e⁻,T}.

**Lemma 2.** c_{s,R} has a left inverse of the same form.
*Proof (sketch).* Take r := s⁻ and m : s ∘ r ≅ id from Lemma 1. Let Q := Φ₁(m) ∘ R[r]⁻¹, a map Cone(W; θ₂[r]) → Cone(W; θ₁) over Γ, Δ₁. It has the three properties of R. The inverse of R[r] is built with the surjective half, and it is natural in W by the injective half. Then

  π ∘ c_{r,Q} ∘ c_{s,R}
   ~ Q(π_r) ∘ c_{s,R}      (BREP-β)
   ~ Q(π_r ∘ c_{s,R})      (Q natural in the apex)
   ~ Q(R\[r](π_{s∘r}))      (BREP-β at the model r)
   ~ Φ₁(m)(π_{s∘r})
   ~ π            (**BREP-cone along m**).

By BREP-η and Λ on cells, c_{r,Q} ∘ c_{s,R} ~ 1. ∎

**Conclusion.** Let c := c_{s,R}, let c₁ be its left inverse and c₂ the left inverse of c₁. Then c₁ has the right inverse c and the left inverse c₂, so c₁ is `inv`, and so is c. This covers every c_{s,R}, the author's c included. No action of terms on model morphisms is used, only the cone rule along the one explicit morphism m. Higher levels are the same with W ⊗ Dᵏ in place of W.

**Repairing step 4 directly.** The third bullet of step 4 can also be kept with the right reason. By BREP-β every cone p over Γ, Δ with apex over Γ is ~ π ∘ Λp. So p[σ] ~ π_σ ∘ Λp for every model σ, and the cone rule compares p[e⁻e] with p.

**What is used about marks and positivity.** Marks: as in §3.6. Positivity of Δ′ need not be derived from that of Δ, since ∀Δ′.Φ′ is assumed to be well formed.

## 4. The hypothesis (N_Δ)

**What is true from the rules alone.** Let p : W → θ be a cone over Γ, Δ with W over Γ. For a strong h : σ → τ,

  p[τ] ~ π_τ ∘ Λp ~ Φ(h)(π_σ) ∘ Λp ~ Φ(h)(p[σ]),

by BREP-β, BREP-cone and BREP-β. So p is natural along h. It is coherent with composition by (C1)–(C4).

**Naturality of κ.** κ : S(X) → S′(X) has a source that depends on X, so this does not apply directly. If S satisfies the target condition of spec §9.3, use the larger bound context Δ⁺ := Δ, w : Y → S(X), with Y a new object variable of Γ. It is positive. If S′ satisfies the target condition too, κ ∘ w is a cone over Γ, Y, Δ⁺ with apex Y. Apply the display to the strong morphism (σ, w) → (τ, S(h) ∘ w), at Y := S(σ) and w := id. The result is

  κ_τ ∘ S(h) ~ S′(h) ∘ κ_σ.

This proves (N_Δ) for such κ, without the span translation.

**What is left.** Sources may also be accessible functors that fail the target condition, such as a coproduct or X ⊗ X. There Δ⁺ is not positive and the argument stops. The general (N_Δ), for every term over Γ, X, Δ, needs:
- a span translation for **every** head that can occur, not only BREP's. Proposition B.4 treats BREP's own heads. The others are in the table of `parametricity.md` §6.2;
- the graph lemma for terms whose source depends on X. `parametricity.md` §6.3 states it for W over Γ alone;
- coherence over spines, which B.4 leaves unwritten.

So applying "Proposition B.4 to κ" would not have been enough. I did not find an error in what B.4 itself claims, and I did not check its unwritten parts.

## 5. Dependencies and open items

The result depends on Lemma G, on §3.5 with apex naturality, on (C1) for the heads in the types of Δ and in θ, and on BREP's own rules. It does not depend on (F2) of §4.2.

| Item | Owner |
|---|---|
| Replace steps 2 and 4 of §3.6 by §§2–3, and drop (N_Δ) from "What it depends on" | "Settle what the surface may identify" (S66(c)), proposed |
| Independent check of §§2–3 | requested from the coordinator |
| (F1), (F2) for changes of Δ | same owner thread, as now |
| Agda (standard 9): Lemma 2 and the conclusion, from the BREP rules as an interface (1-truncated) | same owner thread, proposed |
| (N_Δ) for sources outside the target condition | not needed for S66. With S46 if it is wanted elsewhere |
