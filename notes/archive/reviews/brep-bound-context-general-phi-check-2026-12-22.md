# Check: changes of Δ at a general cone target (`r222-full-kernel.md` §3.6, the reread of PR 1776)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, asked by the author, "Settle what the surface may identify". Sketch level, by argument.*

**Verdict: CORRECT WITH FIXES, applied to the note.** Lemma 2, (F1) and (F2) survive the current cone rule, as the paragraph says. The action on (u, w) needs a step that the paragraph leaves out (L1). Corrections from an earlier check had not been carried into the section (L3).

## What holds

- *Lemma 2.* For m : σ → τ the composite Φ(m)·π_σ ≅ Φ(m)·Φ(rec_σ)·π_G ≅ Φ(rec_τ)·π_G ≅ π_τ uses u⁻ at σ, the X_i case at m, and u at τ. It has BREP-cone's type and is `inv`. The trick is applied a second time to Q = Φ₁(m) ∘ R[r]⁻¹. That needs Φ₁(m) natural in the apex and stable under substitution. It is, since the composite is an instance of u and of cone in every context.
- *η.* Derived, `inv`, with β's triangle, which is what "BREP-η and Λ on cells" needs.
- *(F2).* For φ : m ⇒ m₁, the X_i case at m is joined to the paste of φ with the X_i case at m₁ (`chosen-cells.md` §3.1). Apply Φ and conjugate by u.

## L1. The transported pair (u, w)

"The pair transported along (s, R) is joined to the pair of Δ₂" presupposes that the transport has the type of (u₂, w₂). This is not automatic. u₁ is about the generic model G₁ of Δ₁ and its leg rec₁, and u₂ is about G₂ and rec₂. The carriers differ.

*Repair.* Factor c_{s,T} as c_{s,id} : ∀Δ₁.(Θ, θ₁) → ∀Δ₂.(Θ, θ₁[s]), followed by the change of θ along the cylinder θ₁[s] ⇒ θ₂ over Δ₂. The second factor is R3 of `brep-higher-forms-recheck-2026-12-22.md`. For the first:
1. Let k := c_{s,id} at the targets X_i. It is an `inv` strong morphism G₁ → s ∘ G₂ of models of Δ₁. By β, rec₂ ∘ k ≅ rec₁[s] on carriers.
2. Put h := rec₁[s] ∘ k⁻ : s ∘ G₂ → s. It is a strong morphism of models of Δ₁ with carrier rec₂. *This avoids applying s to the morphism rec₂.* That would need naturality of the conjugating cells of s, whose sources may be only `acc`, where (N_Δ) is open.
3. The cone cell of k gives π_{s∘G₂} ≅ Φ₁(k)·π_{G₁}. So u₁[s] becomes a cell Φ₁(h)·π_{s∘G₂} ≅ π_s, and β turns π_s into π ∘ c_{s,id}.
4. What remains is `Φ₁(h)·q ≅ Φ₁[s](rec₂)·q`: the action of θ₁ along h, as a morphism over Δ₁, against the action of θ₁[s] along rec₂, over Δ₂. It is proved by induction on the expressions in θ₁.
   - *An object* S′ is `lim`. Its action is built from the actions on the objects and arrows inside it, which are smaller.
   - *An arrow or cell* f between such objects. Its naturality comes from (N_Δ) for `lim` objects, that is, from β and the cone cells for the cone f ∘ w over the enlarged bound context. Over Δ₁ this uses Λ₁(f ∘ w), and over Δ₂ it uses Λ₂(f[s] ∘ w). By β the two are joined through c_{s,id} for the enlarged contexts, at the single-object target S′. That is this statement at S′, whose expression does not contain f.
5. w is transported in the same way. The comparisons between model morphisms that it needs start at a generic model, so they are joined by `chosen-cells.md` §3.1.

Now the uniqueness of (u₂, w₂) applies, at every level, as the paragraph says.

## L2. Wording

The composite cone_m does not contain w. w is needed only to make the pair unique.

## L3. Corrections not yet carried into §3.6

From `r222-further-steps-check-2026-12-22.md` §3:
- *Coherence.* "Joined by `inv` cells, so the space of choices is contractible" does not follow. The reason is that f ↦ π ∘ f is an equivalence at every level, so comparisons are determined by the cone-level cells they lift.
- *From cylinders to pairs (s, R).* This needs the coherent action of the heads in Δ and θ, by induction on formation order. (C1) is enough only for the existence of c.
- *(C2′)* at changes of Δ: the reflexivity cylinder gives a cell (s, R) ⇒ (id, id), then (F2) and η.

Also, the bullets headed "Third reading" belong to §4.3, where they already stand, and "Open. (F1) and (F2)" is out of date.

## Consequence

With R1–R4 of the recheck and §4.8, BREP has a coherent action at changes of θ, Θ and Δ, for every cone target, at sketch level. So the "Not established" sentence on BREP in item 6 of the r6 prompt is out of date. What stays open is the choice of weak identity for Θ (§4.6). A reader other than me and the author should read L1 with R3.

## Correction (2026-12-22, after the third reading)

Step 4 of L1 cites (N_Δ) for "the cone f ∘ w over the enlarged bound context". That context, Δ with w : Y → S(X), is not admissible when S contains fixed objects (`reviews/brep-actions-r1-r4-l1-third-reading-2026-12-22.md` M1). The step is repaired without it:
- Put L₁ := Λ_{Δ₁}(f ∘ S(rec₁)) and L₂ := Λ_{Δ₂}(f[s] ∘ S(rec₂)), at the single-object target S′. β joins them through c_{s,id}, over Δ₁ and Δ₂ themselves.
- Naturality of f along rec₁ and of f[s] along rec₂ is then the argument of `reviews/conservativity-reduction-check-2026-12-22.md` §6 (β at X, u, β at G). Along rec₁[s] it is substituted by s.
- h = rec₁[s] ∘ k⁻ also needs naturality along k⁻. The map k : G₁ → s ∘ G₂ is joined to rec₁ at the model s ∘ G₂, by the uniqueness of maps out of G₁. So the same argument gives naturality along k, and along k⁻ because k is `inv`.

L1's conclusion is unchanged.
