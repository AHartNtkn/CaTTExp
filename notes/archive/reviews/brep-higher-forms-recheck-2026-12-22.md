# Recheck: BREP's higher forms (`r222-full-kernel.md` §4.3) against the current rules

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the coordinator's request. Rules: spec §9.3 with derived η, derived (C1), (C3), (C4), and the cone cells u, w at Φ ≠ X_i. By argument, sketch level. **Independence:** I wrote the first check of §4.3, whose transport lemma and mapping-space form the section uses. Two other threads have read those. This recheck does not use the transport lemma (§1), so R1, R3 and R4 are new and should get another reader.*

**Verdict: the conclusion of §4.3 survives the rule changes, and one new piece is needed.**
- The cone part does not mention BREP's rules, so it is unaffected (R1).
- The step from cones to the comparison maps c uses only β at the variable model and Λ on cells. It uses neither η nor the cone rule (R2). The section did not say this.
- The cells u and w are new heads, and §4.3 gives no action for them. They have one, by R3.
- §4.8 cites §4.3 "run at the shape Θ" for (C4) and (C5). That needs T to be natural in Θ, which nobody had stated. It holds, by R4.

> **R1, R3 and R4 read by a second reader, 2026-12-22 (`conservativity-reduction-check-2026-12-22.md` §6): they hold, with three changes.**
> - R1: for directed k-transfors, use A(Θ) → A(Tr_k(Θ; c)) in place of the cone.
> - R3, step 1: the cited proof of (N_Δ) adds an operation w : Y → S(X) that the current rule for positive contexts does not admit. Along rec_X no such context is needed: ν comes from L := Λ_Δ(t[X] ∘ S(rec_X)) with apex S(G), β at X and at G, and u at Φ = S′. Step 2 then follows from w at Φ = S′ and interchange.
> - R4, last bullet: at diagram cells of dimension ≥ 2 the commutation of Cone(σ) with Φ(h) is not literal. It holds up to the naturality of the lids' coherences along h.

*Two lists share names.* The spec's (C1)–(C4) are coherence clauses of the BREP **rule**. The (C1)–(C5) of the r6 prompt and of §4.8 are conditions on **actions** on cylinders. Below, "(C4)" means the second list.

## R1. The cone part, in a shorter form

Let X be an algebra, for example the terms over Γ, Δ. A(Θ) → A(Cone(Θ; c)) is a cofibration and X is fibrant. So restriction
```
ρ_Θ : Map(A(Cone(Θ; c)), X)  →  Map(A(Θ), X)
```
is a fibration of spaces. Its fibre at θ is the space of cones on θ. A(Cyl(Θ)), with its cylinder cells `inv`, is a cylinder object for A(Θ): the pairs (h¹, h̃) contract (`brep-compound-faces-2026-12-22.md` §4, Step 1, without the cone). So `inv` cylinders, modifications and higher cells are the paths and higher cells of the base.

**T is fibre transport of ρ_Θ.** Indeed φ is the end-1 copy on Θ, and r φ ~ id with r a weak equivalence. This says that φ is joined to the end-0 inclusion over the tautological path. Such a φ is unique up to contractible choice, by the lifting property.

Fibre transport is coherent at every level. That is (F1), (F2), (C2′) and all their higher forms, for every finite Θ, with no list of whiskers and no ELid. ELid over pasting contexts enters only to compare r on compound faces with coherences, as in the earlier review. Apex naturality is the same statement: whiskering a cone by an apex cell is a map of fibrations over the same base.

## R2. From cones to c

c_C := Λ(T_C π_θ), where C is a cylinder over Γ, Δ. Write P(f) := π_{X,Δ} ∘ f, from maps W → ∀Δ.Φ over Γ to cones over Γ, Δ. (BREP-intro) with (BREP-β), and Λ on cells with prescribed boundary, say that every cone, and every cone cell between P(f) and P(g), lifts along P with a comparison, in every dimension. That is essential surjectivity at every level, so P is an equivalence of mapping spaces.

So c_C is the preimage of T_C π_θ, and
`P(c_D ∘ c_C) ~ T_D(π_{θ′}) ∘ c_C ~ T_D(π_{θ′} ∘ c_C) ~ T_D T_C π_θ`.
Every coherence of T lifts to one of c.
- *η.* Only the comparison c_ρ ≅ 1 at a reflexivity cylinder meets it: P(1) ~ π. The derived η at f = 1 is the lift of β there, so it is the cell that this argument gives. With the old primitive η, agreement with it would have been one more condition.
- *The cone rule* is not used, because Δ is fixed and every leg is at the variable model.
- *The rule's old coherence clauses* are not used. They are derived from the same property of P.

## R3. The other formers of BREP at a change of θ (Δ and Θ fixed)

An action is needed for each head, not only for the object ∀Δ.Φ.
- *π.* The cell π_{θ′} ∘ c_C ≅ T_C π_θ is β.
- *Λ, on maps and cells, with its comparisons.* An `inv` cylinder of bodies from c to c′ over C gives c_C ∘ Λc ≅ Λc′ by Λ on cells, since both have cones joined to T_C c. It is coherent by R2.
- *cone_h at Φ = X_i.* Two `inv` cells of model morphisms with the same ends out of μΔ are joined, at every level (`chosen-cells.md` §3.1). So the action exists and is coherent as soon as the ends match.
- *The pair (u, w) at Φ ≠ X_i.* This is the new piece. Transport (u, w) along C, and compare it with (u′, w′).
  1. *Transport.* T_C is applied to u : Φ(rec_X)·π_G ≅ π_{X,Δ}. To give a cell of the type of u′, one needs
     `ν : T_C(Φ(rec_X)·q) ≅ Φ′(rec_X)·T_{C[G]}(q)`,
     which is naturality of the components of C along the strong model morphism rec_X. This is (N_Δ) of `brep-bound-context-2026-12-22.md` §4. **It is available here**, because the components of C are maps, and cells between maps, from θ(x) to θ′(y), and every object of a cone target is `lim`. For a k-cell component use the apex Y ⊗ Dᵏ in that proof.
     *No circle:* that proof uses the cone rule at a single-object target S′. There Φ(h) is S′(h), which needs naturality only of the arrows inside S′.
  2. *w.* T_{C[G]} applied to w, with ν at G and at κ, gives the cell for the transported u. The ν's fit along the composite of rec_G and κ, because they are cells of cones natural in the model morphism, by the derived (C3) of the rule.
  3. *Comparison.* The space of pairs (u′, w′) is contractible. Evaluation at G is an equivalence from cells over u′ to cells over u′[G], at every level (`chosen-cells.md` §3.2, with the two-sided inverse of π_G). So the transported pair is joined to (u′, w′), and all higher forms follow.

So every former of BREP has a coherent action at changes of θ. Before this, the claim covered the object former, π and Λ only.

## R4. Changes of Θ (§4.8, step 5)

A weak identity is a substitution σ with fillers. It gives a map of algebras A(Θ) → A(Θ′), and Cone(σ) extends it literally. So restriction along Cone(σ) is a map of fibrations from ρ_{Θ′} to ρ_Θ over σ* : θ′ ↦ σ[θ′]. Then J_σ is this map on fibres, followed by transport along the path from σ[θ′] to θ.
- *Naturality.* A map of fibrations commutes with transport, coherently at every level. This is the missing step: `T_{σ·Ξ′}(p[Cone(σ)]) ~ T_{Ξ′}(p)[Cone(σ)]`. "§4.3 at the shape Θ" speaks of one Θ and does not contain it.
- *(C3), (C5).* Cone(σ₂ ∘ σ₁) is the composite literally, so composites and their coherences reduce to transport.
- *(C4).* A cell Ξ : σ ⇒ σ̃ is a path between σ* and σ̃*. It gives J_σ ~ J_σ̃ when the two paths to θ are joined over it. That condition is part of what a cell between changes of (Θ, θ) is, and §4.8 should say so.
- *u and w* at a change of Θ: Cone(σ) commutes with Φ(h) literally on objects and arrows, by precomposition, so R3 applies after it.

The choice of σ stays open, as §4.8 says.

## What this does not cover

- Changes of Δ at a general Φ, (C3)–(C5). At Φ = X_i they are K1 of `desc-change-of-gamma-check-2026-12-22.md`. §3.6 has a sketch for general Φ that uses BREP-cone along m. It should be reread with cone_m as the composite of u, w and the X_i case. Owner: "Settle what the surface may identify".
- Sufficiency (Conjecture 4.1″), and condition 3 of §4.5.
- Everything rests on the model structure on marked algebras cited in `brep-modification-2026-12-22.md` §3. Nothing here is formalized.
