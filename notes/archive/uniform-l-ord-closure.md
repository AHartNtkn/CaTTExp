# `ord` closure under object formers in uniform L (S61, as mathematics about uniform L)

> **Archived 2026-12-22.** `ord` under object formers, about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.

*Thread "Prove ord closure for Gray tensor and DESC", 2026-12-16. S61 was closed as moot for the kernel once the kernel switched to two-tier L (`two-tier-redecisions.md` §2). This note records what the thread found, as facts about uniform L (`uniform-l-alternative.md`). Nothing in the kernel waits on it. The work stopped at that point. Statuses are given per claim.*

The setting: uniform L with chapters 7–9 and the contextual reading of `ord` (`object-marks.md` §9.2), in strict algebras of an admissible theory. Here Θ is the pasting context D² ∨₀ D², with α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z, and ι(α, β) is its elementary inner interchanger. [2] is ⟦D¹ ∨ D¹⟧.

## 1. Two transfer lemmas [proved; Agda over an abstract interface]

- **Retracts.** A retract of an `ord` object is `ord`. The reason: post-composition sends contextual inner letters to contextual inner letters and identities to identities.
- **Free objects are universal for their letters.** Suppose ⟦Θ⟧ is `ord`, or merely has ι(α, β) trivial. Then every object C has ι(α′, β′) trivial for every pair of 2-cells composable along a point. The proof uses strict LIFT₀ and (PW) for ι, which holds in the base B. A slot version gives the same in every hom 𝒦(X, C): an interchanger in a hom is a slot restriction x ∘ ⟦σ_ι⟧, and ⟦σ_ι⟧ is trivial.

Agda: `Uniform/OrdClosureFormers.agda`, Part 2 (`retract-ord`, `free-ord⇒ι`, `tensor⇒ι`). The independent honesty review passed with fixes, and the fixes are applied.

## 2. Gray tensor: refuted relative to any model with one directed inner interchanger [proved, paper + Agda combinatorics]

⟦Θ⟧ is a retract of [2] ⊗ [2]:
- i sends α ↦ a₁ ⊗ b₁ and β ↦ a₂ ⊗ b₂. These two squares are composable along the vertex (1, 1).
- r is the grid in ⟦Θ⟧ that sends a₁ ⊗ b₁ ↦ α and a₂ ⊗ b₂ ↦ β. The other two squares go to identities, and the edges of one direction in each half collapse to units.
- r ∘ i is the identity on generators.

This is checked by evaluation, including boundaries and orientation, with mutation tests (Part 1). [2] is `ord`, by (O-pd) at n = 1 and `trunc 1 ⇒ ord`. So a clause "A, B `ord` ⇒ A ⊗ B `ord`" makes ⟦Θ⟧ `ord`. By §1, it then makes every elementary inner interchanger in every object trivial. The clause is therefore unsound in every model of uniform L in which one object has a directed elementary inner interchanger. Two-tier L proves ⟦[2]⟧ ⊗ ⟦[2]⟧ `ord`, so this is the closed-object theorem that separates the two kernels. The cylinder A ⊗ ⟦D¹⟧ fails the same way in any model where ⟦D² ∨₀ D¹⟧ is `ord` (⟦Θ⟧ is a retract of it ⊗ ⟦D¹⟧), but that hypothesis is not derivable.

## 3. (O-pd) at dimension 2 already collapses uniform L's non-`ord` models [argued]

(O-pd) makes ⟦Θ⟧ `trunc 2`. ι(α, β) has level 3, so (T-inv) derives `ι(α, β) inv`. In the strict reading the clause was proved in, where cells above level n are identities, ι(α, β) is an identity. By §1, every elementary inner interchanger of every object, in every hom, is then invertible, and trivial in the strict reading. So uniform L with chapters 7–9 *as stated* has no model with directed inner interchange: none of the free V-algebras, and not the E13 loop model. Keeping such models would mean restricting (O-pd) to n ≤ 1. The thread made that edit and then reverted it, because under two-tier L the clause is sound as stated.

A related gap: (O-colim)'s proof uses the k-core. In a V-algebra the k-core need not be closed under ι, because an interchanger of invertible inputs need not be invertible. So that proof does not transfer to non-`ord` models either.

## 4. DESC total spaces [argued]

glue of the descent data of id_S is S itself, by DESC₀ and DESC_{≥1}. So "glue^μ_Γ[γ] `ord` for `ord` pieces" implies that colim^μ_Γ[γ] is `ord` for `ord` vertices.
- At μ = none, the lax colimit of the constant ⟦[2]⟧ over [2] is ⟦[2]⟧ ⊗ ⟦[2]⟧, so the clause fails exactly as in §2.
- At μ = all, by DESC-univ, the clause is equivalent to closure of `ord` under pseudo colimits. That is the open colimit question of S36(b). It fails in any model where ⟦D²⟧ is `ord` and some object has a directed ι.

## 5. ∀Δ.Φ [argued, level 0]

∀Δ.Φ ≃ lim_Θ θ[μΔ/X, η] is derivable from BREP and INIT, with no span translation:
- u is the leg π_η.
- v is Λ(Φ(rec_X) ∘ cone).
- u v ≅ 1 follows from BREP-β and INIT-J2.
- v u ≅ 1 follows from BREP-cone at rec_X and BREP-η.

Suppose every sort is declared `ord`, the bases are `ord`, and every cotensor is by a shape. Then the right side is a genuine lax limit of `ord` objects, and ∀Δ.Φ is `ord` by (T-lim), (O-init) and invariance under equivalence in the weak reading. With X unmarked the claim fails: Φ = X gives ⟦Θ⟧, which by §2 is not `ord` in a model with a directed ι.

## 6. Internal homs (Prop. 2 of `kernel-uniform-vs-two-tier.md`) [argued]

A row is composition in a different slot, so it commutes with slot restriction. Hence ord(C) ⇒ ord(A\C) and ord(A\ᵐC). The proof applies directly here, because the time slot stays in the rightmost gap.

For C/A, the slot moves to a middle gap. So the claim needs `ord` read at every gap, as `inv` and `trunc` already are (chapter 8, §8.1). With that reading, all three homs close. With the rightmost reading alone, closure under `/` is equivalent to "rightmost `ord` implies `ord` at every gap", which is open.

## Open items

None owned. Under the two-tier kernel all of these are moot, since every object is ordinary. They matter only if uniform L is taken up again, and they are recorded in `uniform-l-alternative.md`'s scope by this note.
