# Do lax cotensors send pushouts of shapes to pullbacks, derivably, in a CaTT-style theory with lax limits?

## Background

**Semantics.** Cat_ω is the (∞,1)-category of (∞,ω)-categories (the inductive ones; the coinductively complete ones are also of interest), with the lax Gray tensor ⊗ and its right adjoints. For a finite ω-category K (in practice a finite loop-free Steiner complex: a globe Dⁿ, its boundary ∂Dⁿ, a Gray tensor of such), the *lax cotensor* [K, Y] is defined by Map(W, [K, Y]) ≃ Map(W ⊗ K, Y), with W on the left; this orientation is fixed throughout, and it matters since Dᵐ ⊗ Dⁿ ≅ (Dⁿ ⊗ Dᵐ)^op. Write Cⱼ := [Dʲ, –], I := D¹, E := ∂I = 1 ⊔ 1.

Since ⊗ preserves colimits in each variable, [–, Y] sends colimits of shapes to limits. In particular Campion's suspension formula (A. Campion, *The Gray tensor product of (∞,n)-categories*, arXiv:2311.00205, Lemma 3.8),

  ΣA ≃ (I ⊗ A) ⊔_{E ⊗ A} E,

gives, for A = Dʲ (so ΣA = D^{j+1}),

  C_{j+1}Y ≃ [I ⊗ Dʲ, Y] ×_{[E ⊗ Dʲ, Y]} [E, Y],          (★)

naturally in Y and in the globe (Σσ_j = σ_{j+1} for the collapses σ_j : Dʲ → Dʲ⁻¹). Here [E, Y] = Y × Y and the map [E, Y] → [E ⊗ Dʲ, Y] = (C_jY)² is the iterated degeneracy at both ends.

**The theory T.** A dependent type theory in the style of CaTT (Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017), with these rules. Universal properties are witnessed by invertible cells; there are no definitional β/η equalities beyond CaTT's.

1. *Terms and cells.* Types are objects; for objects W, Y the terms of type W → Y and the higher cells between them form a weak ω-category 𝒦(W, Y) (the lax hom), with composition along objects. Every coherence is an instance of one rule `coh` over a pasting context Γ, with type t → u, in two cases:
   - (operation) t uses exactly the source-boundary variables of Γ and u the target-boundary variables, and the term is a full-support cell of the free Gray ω-category on Γ;
   - (coherence) t and u each use every variable of Γ and have the same image in the free Gray ω-category on Γ.

   Whiskerings and composites across objects are decided in the free Gray ω-category on the context. Only the coherence case is invertible; the Gray interchanger is an operation, not invertible.
2. *Finite lax limits.* For every finite diagram context Θ (a finite computad whose generators are labelled by objects and by terms/cells between them), there is an object lim Θ with:
   - legs;
   - for a cone over Θ with apex W, a map Λ(cone) : W → lim Θ;
   - invertible cells β : legs ∘ Λ(cone) ≅ cone;
   - Λ on cells in every dimension, with prescribed boundary: for maps (or k-cells) f, f′ into lim Θ and a modification μ between the cones legs ∘ f and legs ∘ f′, a cell Λ(μ) : f ⇒ f′ with an invertible comparison legs ∘ Λ(μ) ≅ μ (pasted with the β's at the boundary).

   η is not a separate rule: η_f := Λ(β) between Λ(legs ∘ f) and f, so its triangle with β is Λ's comparison. Naturality of Λ in the apex is likewise Λ of the evident modification.

   *Cones.* A cone over Θ with apex W is given by an explicit cone context, by induction on the generators of Θ: for a generator x of dimension 0, p_x : W → x; for a generator t of dimension m ≥ 1, p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} (⋯ (p_{σᵐt} ∗₀ t))) (Mikhail, Thm 3.3). When a boundary of a generator is a composite rather than a generator, the component at that composite is pasted from the components of its factors by coherences. For constant diagrams over a globe Dⁿ, a cone with apex W is an n-cell of 𝒦(W, Y).

   *Marks.* A generator of Θ may be marked; a cone must then have an inv component there (partially lax limits). The pseudo pullback is the limit of a cospan with both arrows marked.

   *Cotensors and restriction.* The lax cotensor of Y by a finite computad K is C_K Y := lim over K° of the constant diagram at Y (K° reverses every direction); with this convention, cones with apex W over that diagram are the maps W ⊗ K → Y in the fixed orientation. Restriction along a map of computads K → K′, sending generators to composites, is Λ of the restricted cone C_{K′}Y → C_K Y, so that every comparison map below is a term of T.
3. *Invertibility marks.* A judgment `t inv` on cells, closed under: coherences of the coherence case are inv; whiskerings and composites of inv cells are inv; every inv cell has destructors (a left and a right inverse with inv counits), and the inverses are inv; the comparison cells β of rule 2 and the comparisons of Λ on cells are inv; Λ of a modification whose components are inv is inv.
4. *The probe comparison.* For finite pasting shapes Δ, Θ there is a derivable equivalence C_Δ C_Θ Y ≃ C_{Δ⊗Θ} Y, natural in Y, in the orientation fixed above. For Δ, Θ globes, C_{Dⁿ}Y is the lax cotensor of rule 2.

A map u : A → B in T is a *derivable equivalence* if there are v : B → A and cells v ∘ u ⇒ 1, u ∘ v ⇒ 1, both derivably inv, given by terms of T uniform in the objects (here: in Y).

The problem: (★) is true semantically, and in T both sides exist (the left by rule 2, the right by rules 2 and 4), with an evident comparison map from left to right (restriction along the collapse I ⊗ Dʲ → D^{j+1} with the two ends degenerate, paired with the endpoints). A point of the pseudo pullback on the right is an I ⊗ Dʲ-shaped cell whose two ends are only *invertibly isomorphic* to degenerate ones, so an inverse must transport along those invertible cells and then compare the collapsed cylinder with the globe D^{j+1}.

## Questions

1. **(Main.)** Let Θ = Θ₁ ⊔_{Θ₀} Θ₂ be a pushout of finite loop-free Steiner complexes along an inclusion Θ₀ ⊆ Θ₁ and an arbitrary map Θ₀ → Θ₂, and assume the square is also a pushout in Cat_ω (as it is for (★), by Campion's Lemma 3.8), with all four complexes loop-free Steiner. Is the comparison

     C_Θ Y → C_{Θ₁} Y ×_{C_{Θ₀} Y} C_{Θ₂} Y   (pseudo pullback)

   a derivable equivalence in T, uniformly in Y? If not in general, give the most general class of such pushouts for which it is, or prove that it fails for some pushout in every theory with only rules 1–4 (for instance by a model of rules 1–4 whose lax limits satisfy β and Λ on cells but in which restriction C_{Θ₁}Y → C_{Θ₀}Y has no transport along invertible cells).
2. **(Fallback.)** The same for (★): Θ = D^{j+1}, Θ₁ = I ⊗ Dʲ, Θ₀ = E ⊗ Dʲ, Θ₂ = E, for every j ≥ 1.
3. If the answer needs one further rule, which is the weakest one in the style of rules 1–4 (a coherence rule over a larger class of contexts, a transport rule for cones along invertible boundary cells, or a strictification statement), and is it sound in Cat_ω?

## What is known

- The semantic statement holds (colimit preservation of ⊗; Campion, Lemmas 3.6, 3.8, 3.12–3.13 for the decompositions of I ⊗ ΣA and ΣA; Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, for Steiner pushouts and the Gray cylinder formula, Prop. B.1.6). Strict pushouts of computads need not be ∞-pushouts in general (the Eckmann–Hilton computad), which is why Question 1 assumes the square is one.
- A syntactic definition of lax cones and lax limits over finite computads in CaTT is given by T. J. Mikhail, *A type-theoretic definition of lax (∞,∞)-limits*, arXiv:2412.13310 (explicit cones, Thm 3.3). We found no statement there or elsewhere that these limits turn pushouts of contexts into pullbacks derivably.
- When Θ₀ = ∅ the statement is immediate: the cone context of a disjoint union is the concatenation.
- The difficulty is not the existence of the comparison but its inverse: rules 1–4 give no operation that moves a cone along invertible cells at its boundary (a homotopy-extension or isofibration property of restriction C_{Θ₁}Y → C_{Θ₀}Y), and no coherence comparing a collapsed cylinder with a globe as cones. In any model where lim interprets genuine lax limits the comparison is an equivalence, and in strict Gray models restriction along an inclusion is a folk fibration; so a negative answer needs a model that separates derivability from truth, such as a term model or one with non-standard Λ.

## Why it matters

The answer decides whether the property "cells over invertible cells are invertible above level k" can be characterised by one cotensor square with its use rule derived at every level.

## Literature

Campion, arXiv:2311.00205 (semantics of the decomposition); Mikhail, arXiv:2412.13310 (lax limits in CaTT, no gluing result found); Finster–Mimram 2017 (CaTT); Ara–Maltsiniotis (Steiner joins and the Gray cylinder). Nothing found that settles derivability.
