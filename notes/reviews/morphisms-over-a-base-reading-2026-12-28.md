# Reading of `morphisms-by-contraction.md` §8a: morphisms of structures over a base

*2026-12-28, at bf92f31ab, against the sheet after S155, S157 and S158. Thread "Verify the repaired inner interchange proof". On paper, by argument; no program was run.*

**Verdict.** The statements hold for every signature of the sheet: composition, determination, change of structure, uniqueness and (nat-c). The proof in §8a has two gaps. M-1 is a step that the sheet's condition on C does not cover. M-2 is a kind of entry that is left out, in last signatures, and there the sheet itself lacks a clause. One lemma closes both, from the present rules, with no new strength.

## 1. The two gaps

**M-1. Determination at El and at the values.** §8a says: "It is a type w ≡ w′ of terms of ⋆, which (nat) allows, so determination applies there." Determination for t, t′ : C is (nat) at the type t ≡ t′, one level up. For C := (w ≡ w′) the sheet allows C itself, and does not say that it allows cells ≡ between two elements of C.
- At El one can do without it. The component is a map E_σ → σ_X ×_{τ_X} E_τ, its source is over Γ, and its target is covariant. (E is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻.) Inverse data are a property.
- At a value w = U(Ψ) one cannot. Its total object is not covariant, so determination at (W(σ) ▸ W(ρ)) is refused.

**M-2. Cells of a cone that lie in ⋆.** §8a treats the bases under a carrier, which occur in first signatures only. A last signature has another use of ⋆: a cell r : u → v or u ≡ v between families over W. N ↓ X with P := ⋆ is an example, and so is E = ⊤ ↓ X. A morphism has a component at r,
```
h_r : (S⃗(1) ; σ_r)⟨h⟩ ≡ S⃗(h) ; τ_r,        C = ( h ; u[τ] → h ; v[τ] ),   a cell of families over σ_W
```
For → this C is not allowed in (nat) by the sheet: ⋆ is no covariant expression, and the clause for terms of ⋆ has only ≡. So the type of h_r is not given at all, and (lift) and (unit) for X.N over ⋆ use it. The note `rules-typed-at-every-signature.md` has the same gap, and my reading of it missed this. It treats the source H, but not the morphisms of H's own signature. `structures-over-a-base.md` §5 says that ≡ "has to stay" in the clause, for fear of a contravariant place of w. With the sources over Γ, and w one of the terms allowed today, that fear is unfounded, by the lemma.

## 2. The lemma that closes both

> **Lemma F.** Let w, w′ be terms of ⋆ over Δ^σ, or such terms after a map, with sources over Γ. Let C be w → w′, w ≡ w′, or a type of cells ≡ of any dimension over one of these. Then (nat) and (nat-β) hold at C, and so does determination. This is derived from the present clause.

*Proof.* Let w₀ := w[A, σ, 1_σ], a family over Γ. The present clause at w₀ ≡ w gives c_w := refl⟨h⟩ : w₀ ≡ w, with c_w ≡ refl at 1_σ by (nat-β). The same for w′.
- For p : w₀ → w₀′ put p⟨h⟩ := c_w⁻¹ · p · c_{w′}. At 1_σ it is ≡ p. For ≡ the same.
- For t, t′ : C put t₀ := c_w · t · c_{w′}⁻¹, and t₀′ in the same way. They are maps w₀ → w₀′ over S⃗, so multimaps between total objects over Γ. For these (nat) applies as it stands: the source is over Γ, and the target is over Γ. So t₀ ≡ t₀′ if they agree at 1_σ, and then t ≡ t′. The cell that says that t₀ ≡ t₀′ lies over S⃗ has its target over Γ too.
- Higher cells ≡ go the same way. ∎

At ⋆⁻ the maps go from w₀′ to w₀. Nothing else changes.

*For the sheet.* The component h_r needs a type on the sheet. Proposed, in the condition on C: "C may also be a type w → w′ or w ≡ w′, or a type of cells ≡ between such cells, with sources over Γ, where w and w′ are terms of ⋆ (§8), or such terms after a map." By Lemma F this adds no strength (standard 14). Without it, h_r would have to be written with c_u and c_v, which puts moves back into the type of a morphism.

## 3. The entries of §8a one by one

| Entry | Result |
|---|---|
| p : X → B, o_d, o_r over an object | Holds. All sources are carriers or covariant, the target is B. The induction does not see whether an entry is first or last |
| El at ⋆⁺ and ⋆⁻ | Holds, with M-1. (f ; g)_El has the right type literally up to (f_X ; g_X) ; El ≡ f_X ; g_X ; El, a cell of pullbacks, which should be named. **M-3:** (c′) at El is the unit law of base change, and the component of 1_τ at El is base change along 1. (nat-β) alone does not give it |
| Total objects in sources | Holds, with M-1. **M-4:** (c) for W is not "just the composite given for El". There the composite is a definition. Here κ_w(f ; g) ≡ κ_w(f) · f^\*κ_w(g) has to be proved. It is determination by Lemma F, and at g = 1_τ it is the chosen cell, which step 3 of §8 uses. Also, the projection form of W(h) is only for w = U(Ψ). For w = t ; G the object W is covariant, W(h) = 1_W⟨h⟩, and (c) is step 1 of §8 |
| o_d, o_r over ⋆, with the cells over S⃗ of S158 | Holds. The target is E, which is covariant, at both signs. At ⋆⁻ o_r is about maps S ×_v E → E. ω occurs only substituted |
| Cells of dimension ≥ 2 | Holds. A directed one is an arrow with the source (S⃗, Dʲ), and S(h) is left out at Dʲ, which is over Γ. The entries ≡ for its boundary, and entries ≡ between cells ≡, are cells between maps into E. Composite ends occur only substituted, as in §8 |
| Lift data used in a source | Holds. S is covariant, and step 1 applies at (S(A) ▸ S(C)). The lifts have no component |
| Ψ over Core(Z) | Holds. **M-5:** say why it is the kernel's own (nat). An object over Core(Z) is one with an entry p into an object over Γ, and every operation and cell has its cell over the projection. So this is the first row of this table, for a last Ψ too. A place Y ×_{Core(Z)} K is an extension X.N at a groupoid. If the carrier lies over ⋆ too, add the row El |
| Last signatures, cells in ⋆ | Missing (M-2). With Lemma F the case is that of a cell entry whose target is over Γ: T(h) is left out |

**The consequences.** (nat-c), change of structure and uniqueness follow as in §§8 and 9. (unit) has no condition on C, so uniqueness at El and at r needs no lemma. For the first, read El's component as the map of total objects with its inverse data, since the sheet says "C is a type of multimaps, or of cells between multimaps".
