# Check: BREP's action at a change of Θ (`r222-full-kernel.md` §4.8)

*Thread "Check the DJ over L derivation", 2026-12-22. Argument level. Text as merged in PR 1743.*

**Verdict: the plan is right, and step 1 has a gap.**
- Step 2 is correct: restriction along Cone(σ) is literal.
- Steps 3–5 hold given the induction hypothesis in cylinder form (H5) and §§3.5, 4.2 and 4.3. I did not re-check §4.3.
- Step 1's formula for a weak identity has the wrong type from dimension 3 on, and its existence argument does not go through (H1). With the repair, existence of weak identities is the head-free case (prompt item 1), not a separate argument.
- On the choice of σ, I agree with the author: joining two choices by `inv` cells is the open general-context contractibility. But two choices **cannot** be made to disagree cheaply into a counterexample, by the reduction in H7, if the weak identities are kept ≈ to the identity substitution.

## Findings

**H1 (the formula and the existence argument of step 1).**
- *The formula.* σ(t) := K⁺_t ; t′ ; K⁻_t needs K⁺_t : σ(u) → u′, so σ(u) and u′ must be parallel. Their boundaries are σ(∂u) and ∂u′, and these differ as soon as t has dimension 3. Example: t : u ⇒ v with u, v : a ⇒ b, and Θ′ rebracketing a = (f ; g) ; h to a′ = f ; (g ; h). Then σ(u) : a ⇒ b and u′ : a′ ⇒ b′ are not parallel. Conjugation by parallel K's is right only up to dimension 2. The same happened to the first version of the lid lemma.
- *Repair.* A weak identity is a substitution σ with, for each variable t, an `inv` cylinder from t′ to σ(t) over the cylinders already given at the faces of t. σ(t) is the lid of t′ along that boundary cylinder, and the cylinder at t is the lid's filler. Both come from Lemma F (`mark-schemes.md` §9.6, checked with fixes in `reviews/mark-schemes-9-6-lemma-f-and-lid-check-2026-12-22.md`).
- *The existence argument.* "Composing along a derivation of u ≈ u′" does not work as written. A derivation of ≈ may pass through raw terms that are typed in neither Θ nor Θ′, because ≈ is generated on raw terms and closed under transitivity. What is needed, for each pure boundary term x, is an `inv` cylinder from x′ to σ(x). That is the comparison that the lifting proof of prompt item 1 (H0, every finite context) carries along. So existence of weak identities is the head-free case, and §4.8 should cite it rather than give a new argument.

**H2 (inverses and composites).** Once H1 is applied, weak identities compose, because composites of cylinders with fillers are again such cylinders. σ ∘ σ′ and σ′ ∘ σ are joined to the identities by the fillers of Lemma F. "By (DES)'s laws on the K's" is enough only in dimension ≤ 2.

**H3 (what ≈ rewrites).** A change of Θ comes from (ii) as well as from A, U and D₀: a boundary term coh_{Q, w → w′}[γ] may be replaced by 1_{w[γ]}. The two sides are not parallel, so this step needs a lid, which the repair of H1 provides. With that, every change of Θ that ≈ produces is a weak identity in the repaired sense. Δ and θ are separate parameters. Θ has the same variables and marks on both sides, as §4.8 says.

**H4 (step 2: correct).** Restriction along Cone(σ) is literal:
- P(x)[Cone(σ)] = P(x[σ]) for every pure x, by induction. For a variable both sides are p_t[Cone(σ)] = P(σ(t)). For a coherence, Π[Cone(γ)][Cone(σ)] = Π[Cone(γ ; σ)], since Cone(γ) ∘ Cone(σ) sends p_q to P(γ(q))[Cone(σ)] = P(γ(q)[σ]).
- So Cone(σ) sends p_t's type to the type of P(σ(t)), because Π's type is prescribed by the cone formula.
- π_X ∘ Cone(σ) is then a cone over σ[θ′] of shape Θ, and R_σ is well typed.
- The remark that P(K) is joined to an identity is not used for literalness. It belongs to the proof that J_σ is invertible.

**H5 (step 3).** θ(t) and θ′(t) are not parallel: their types are θ(type t) and θ′(type t′). So the induction hypothesis must provide `inv` *cylinders* between ≈-related substitutions, not cells between parallel terms. This is the proof-relevant form that item 5 of the prompt suggests. State it that way.

**H6 ((C1)–(C5)).**
- Cone(σ₂ ∘ σ₁) = Cone(σ₂) ∘ Cone(σ₁) holds literally, by H4's computation.
- A cell Ξ : σ ⇒ σ̃ connects R_σ and R_σ̃, which land in ∀Δ.(Θ, σ[θ′]) and ∀Δ.(Θ, σ̃[θ′]). It does so through §3.5's transport along Ξ[θ′]. That is right.
- (C2′) concerns the reflexivity cylinder ρ_Γ, not the literal identity. σ = id is the case Θ = Θ′. At a reflexivity cylinder the action is the θ-transport alone, which is §3.5's (C2′).
- (C4) and (C5) rest on §4.3, which I did not re-check.

**H7 (the choice of σ).**
- *Agreed.* An `inv` cell Ξ between two weak identities for one pair Θ ≈ Θ′ exists if the two families of comparison cylinders are joined. These are parallel pure data over Θ′, which need not be a pasting context, so this is the general-context contractibility of §4.6 (Rice §4.5.2).
- *No cheap counterexample.* Suppose σ₁ and σ₂ disagree in some model. A T-type that could detect it must mention both J_{σ₁} and J_{σ₂}, for instance J_{σ₁} ⇒ J_{σ₂}. If σ₁ ≈ σ₂, which holds when every comparison cell is a composite of coherences that are ≈ to identities by (ii), then T_≈ inhabits that type by an identity. Conservativity then asks T for a cell J_{σ₁} ⇒ J_{σ₂}. Λ on cells reduces this to a cell between the comparison cylinders over Θ′. That cell is head-free, and its type is inhabited in T_≈, so item 1 (H0) gives one in T. It is not necessarily `inv`, but the type asks only for a cell. So the disagreement gives no T-type that is inhabited in T_≈ and empty in T. It remains an obstruction to the *proof*, as the author says, not a counterexample.
- *The proviso.* The reduction needs σ ≈ id. A lid built with (DES) destructors is not ≈ to the identity, since K⁻ˡ is not ≈ 1 even when K ≈ 1. So build the lids of H1 with coherence inverses: the reverse coherence has the same image and is ≈ to 1 by (ii). Then the whole weak identity is ≈ to the identity substitution. This is a constraint on the repair, and I recommend stating it.

## Owners

H1–H7 go to the author, "Settle what the surface may identify". The open contractibility stays under §4.6's entry.
