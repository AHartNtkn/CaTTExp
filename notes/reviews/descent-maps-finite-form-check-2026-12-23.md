# Check: descent for maps as two finite operations (§1 of `sheet-strangers-reading-2026-12-23.md`)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. The rule is owned by "Settle the kernel mark judgment". The proposal reads Fib(F, F′) := ∀(m : (E, W ▸ E′), s : m ; p′ ≡ pr ; p, Inv(c_m)), and it has two operations, (DESC-po, maps) and (DESC-lax, maps), each stating Inv of one comparison of map objects.*

## Verdict

**Right, with one repair (D1-a, the side of the parameter) and one precision (D1-b, how Inv is an entry).** With these, the two operations give back the families at every level and in both variances, for maps between any two fibrations over the glued base. The map objects exist as limits, without a universe.

## 1. They give the families at every level

- *Levels from the operation.* Level 1 is the operation at W = ⊤. Level k + 1, for k-cells, is the operation at W = Dᵏ: a W-point of Fib(F, F′) is a k-cell between maps of fibrations. "Inv of a map of objects" contains uniqueness in every dimension, so the prescribed boundary needs no separate statement. The reader's point that the old levels never named it is right, and this form removes the problem.
- *The operation from the levels.* For each W, apply level 1 in its H1 form (any two fibrations, `reviews/homs-of-glued-objects-check-2026-12-23.md` H1) to F and the vertical cotensor V_W(F′). This holds naturally in W, because V_W commutes with base change: (ι_B*V_W F′ = V_W ι_B*F′). That gives an inverse on W-points for every W, which is an inverse of objects. ✓
- *V_W(F′) is a fibration.* Its algebra is α′ pointwise: (d, f) ↦ α′ ∘ (d, const f). The unit a′ and Inv(α′·ρ′) are inherited pointwise. This needs D1-a.
- *Both variances.* The cartesian forms are the images under the duality that reverses cells of every dimension (H6 of the same review). That duality keeps the order of ⊗, so it keeps D1-a. Eight symbols in all. ✓
- *(DESC-lax, maps).* The target {(h₀, h₁, σ)} has σ : h₁ ∘ tr_i(F) ≡ tr_i(F′) ∘ h₀ as an ≡ in context W. That is right: both hⱼ preserve transport, so the square is pseudo.
- *(DESC-po, maps).* The maps to P use c_F : j*F_B → k*F_C, which is invertible. ✓ This takes the place of e (D2).

## 2. The repair

> **D1-a (the parameter goes on the left).** Fib(F, F′) has to be ∀(m : (W, E ▸ E′), …), with source W ⊗ E. It cannot be (E, W ▸ E′), with source E ⊗ W.

- With W on the left, a W-point is a cell of 𝒦(W, –) between maps out of E, and V_W is the right adjoint of W ⊗ –. Then the transport cells ρ′ · d of V_W(F′), for d : W → E′, are maps W ⊗ I → TE′. These are exactly the 1-cells of V_W(TE′), so V_W(F′) carries the algebra of §1.
- With W on the right, the 1-cells of V_W(F′) are maps I ⊗ W → E′, while ρ′ · d is W ⊗ I-shaped. The fibration structure of V_W(F′) then needs a comparison of I ⊗ W with W ⊗ I, which the kernel does not have. So the soundness and equivalence arguments do not apply as written.
- This is the same condition as R4 of `reviews/alpha-lift-cocartesian-check-2026-12-23.md` ("the context sits on the left of ⊗") and point 1 of `reviews/groupoid-on-the-right-check-2026-12-23.md` ("keep the parameter on the left"). The linearity condition of (last) holds on either side.

## 3. The map objects exist without a universe

- Fib(F, F′) is a cone over the apex W with entries m (linear in W), s (an ≡) and Inv(c_m). It is the hom of two *given* fibrations, not a classifier, so no universe is involved.
- **D1-b (Inv as entries).** Write Inv(c_m) as the pair c′ : α′ ∘ Tm ≡ m ∘ (W ⊗ α), r : |c′| ≡ c_m. These are ≡-entries, which cones already allow (the reader's s is one), and Fib(X) already uses this form for Inv(α·ρ). By Lemma E⁺ (`invertible-cells-by-coherence.md` §4, through (eqv)), the pair is a property. So the cone is the sub-object of preserving maps, and no full-sub-object former is needed.
- Here Tm means (m, pr) : W ⊗ TE → TE′, with the [I, X] component constant in W. The term c_m := α′ · Tm · ρ is then a definite term in context W.
- *Not blocked by `full-subobjects.md` Theorem 1.* That theorem says that the full sub-object of *invertible arrows* of Y is not a marked cotensor, a statement at points. The entries here carry the invertibility data, so they do not cut out a full sub-object. This is the same form that Fib(X) already has.

## 4. Smaller points

- The reader's note about the terms ι_B*, tr_i and c is right: the sheet has to name the place where they are written out, since an operation's type must be a definite term.
- "Sound, by straightening" holds in Cat_ω at every W, naturally in W, provided D1-a is applied.

## 5. Addendum: P as all maps over A

*The refinement from "Settle the kernel mark judgment", relayed by the coordinator: P := Map_A(j*E_B, k*E′_C), all maps over A, and likewise the σ of (DESC-lax, maps) lives in all maps over S.*

**Right, and needed for (DESC-lax).**
- *(DESC-lax, maps).* tr_i(F) : i₀*F → i₁*F is the arbitrary map h of the gluing, so h₁ ∘ tr_i(F) and tr_i(F′) ∘ h₀ are maps over S that need not preserve transport. So σ has to be an ≡ in Map_S(i₀*F, i₁*F′) = ∀(m : (W, i₀*E ▸ i₁*E′), s : over S). In Fib(–, –) it would not be well typed. With all maps it is.
- *(DESC-po, maps).* Over the ≡ the pullback is the same either way. Fib(G, G′) → Map_A(G, G′) is monic, because Inv(c_m) is a property (D1-b). Both legs into P land in Fib, being restrictions of preserving maps along an invertible c_F. A pullback over a monic sub-object equals the pullback over the larger object. So taking P = Map_A changes nothing, and it makes the two rows uniform.
- *Existence.* Map_A(–, –) is the slice hom, the cone without the Inv entry, so it is a limit as well. D1-a applies to it in the same way (parameter on the left).

Verdict unchanged: right, with D1-a and D1-b.
