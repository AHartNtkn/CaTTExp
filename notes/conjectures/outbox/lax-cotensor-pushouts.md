# Do lax cotensors send pushouts of shapes to pullbacks, derivably, in a CaTT-style theory with lax limits?

## Background

**Semantics.** Cat_ω is the (∞,1)-category of (∞,ω)-categories (the inductive ones; the coinductively complete ones are also of interest), with the lax Gray tensor ⊗ and its right adjoints. For a finite ω-category K (in practice a finite loop-free Steiner complex: a globe Dⁿ, its boundary ∂Dⁿ, a Gray tensor of such), the *lax cotensor* [K, Y] satisfies Map(W, [K, Y]) ≃ Map(W ⊗ K, Y). Write Cⱼ := [Dʲ, –], I := D¹, E := ∂I = 1 ⊔ 1.

Since ⊗ preserves colimits in each variable, [–, Y] sends colimits of shapes to limits. In particular Campion's suspension formula (A. Campion, *The Gray tensor product of (∞,n)-categories*, arXiv:2311.00205, Lemma 3.8),

  ΣA ≃ (I ⊗ A) ⊔_{E ⊗ A} E,

gives, for A = Dʲ (so ΣA = D^{j+1}),

  C_{j+1}Y ≃ [I ⊗ Dʲ, Y] ×_{[E ⊗ Dʲ, Y]} [E, Y],          (★)

naturally in Y and in the globe (Σσ_j = σ_{j+1} for the collapses σ_j : Dʲ → Dʲ⁻¹). Here [E, Y] = Y × Y and the map [E, Y] → [E ⊗ Dʲ, Y] = (C_jY)² is the iterated degeneracy at both ends.

**The theory T.** A dependent type theory in the style of CaTT (Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017), with these rules. Universal properties are witnessed by invertible cells; there are no definitional β/η equalities beyond CaTT's.
1. *Terms and cells.* Types are objects; for objects W, Y the terms of type W → Y and the higher cells between them form a weak ω-category 𝒦(W, Y) (the lax hom), with composition along objects. Every coherence is an instance of one rule `coh` over a pasting context, with CaTT's side condition (each side uses every variable), decided for whiskerings and composites across objects in the free Gray ω-category on the context (so the Gray interchanger is a coherence, and is not invertible).
2. *Finite lax limits.* For every finite diagram context Θ (a finite computad whose generators are labelled by objects and by terms/cells between them), there is an object lim Θ with: legs; for a cone over Θ with apex W, a map Λ(cone) : W → lim Θ; invertible cells β : legs ∘ Λ(cone) ≅ cone and η : f ≅ Λ(legs ∘ f); Λ on cells (a modification between cones gives a cell between the Λ's). Cones over Θ are given by an explicit cone context built from Θ by induction on its generators (for constant diagrams over a globe Dⁿ, a cone with apex W is an n-cell of 𝒦(W, Y)). The lax cotensor of Y by a finite computad K is C_K Y := lim over K° of the constant diagram at Y (K° reverses every direction). Pseudo pullbacks are finite limits.
3. *Invertibility marks.* A judgment `t inv` on cells, closed under: coherences of the coherence case are inv; whiskerings and composites of inv cells are inv; every inv cell has destructors (a left and a right inverse with inv counits), and the inverses are inv; the comparison cells β, η of rule 2 are inv; Λ of a modification whose components are inv is inv.
4. *The probe comparison.* For finite pasting shapes Δ, Θ, maps W → C_Δ C_Θ Y and maps W → C_{Δ⊗Θ} Y correspond (via a structure map between the free objects on Δ, Θ and on their Gray tensor Δ ⊗ Θ of contexts), with inverse cells inv. For Δ, Θ globes, C_{Dⁿ}Y is the lax cotensor of rule 2.

A map u : A → B in T is a *derivable equivalence* if there are v : B → A and cells v ∘ u ⇒ 1, u ∘ v ⇒ 1, both derivably inv, given by terms of T uniform in the objects (here: in Y).

The problem: (★) is true semantically, and in T both sides exist (the left by rule 2, the right by rules 2 and 4), with an evident comparison map from left to right (restriction along the collapse I ⊗ Dʲ → D^{j+1} with the two ends degenerate, paired with the endpoints). A point of the pseudo pullback on the right is an I ⊗ Dʲ-shaped cell whose two ends are only *invertibly isomorphic* to degenerate ones, so an inverse must transport along those invertible cells and then compare the collapsed cylinder with the globe D^{j+1}.

## Questions

1. **(Main.)** Let Θ = Θ₁ ⊔_{Θ₀} Θ₂ be a pushout of finite loop-free Steiner complexes along an inclusion Θ₀ ⊆ Θ₂ (so that it is also a pushout in Cat_ω). Is the comparison

     C_Θ Y → C_{Θ₁} Y ×_{C_{Θ₀} Y} C_{Θ₂} Y   (pseudo pullback)

   a derivable equivalence in T, uniformly in Y? If not in general, give the most general class of such pushouts for which it is, or prove that it fails for some pushout in every theory with only rules 1–4 (for instance by a model of rules 1–4 in which the comparison is not an equivalence).
2. **(Fallback.)** The same for (★): Θ = D^{j+1}, Θ₁ = I ⊗ Dʲ, Θ₀ = E ⊗ Dʲ, Θ₂ = E, for every j ≥ 1.
3. If the answer needs one further rule, which is the weakest one in the style of rules 1–4 (a coherence rule over a larger class of contexts, a transport rule for cones along invertible boundary cells, or a strictification statement), and is it sound in Cat_ω?

## What is known

- The semantic statement holds (colimit preservation of ⊗; Campion, Lemmas 3.6, 3.8, 3.12–3.13 for the decompositions of I ⊗ ΣA and ΣA; Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, for Steiner pushouts and the Gray cylinder formula, Prop. B.1.6).
- A syntactic definition of lax cones and lax limits over finite computads in CaTT is given by T. J. Mikhail, *A type-theoretic definition of lax (∞,∞)-limits*, arXiv:2412.13310 (explicit cones for globular contexts, a conjectured general cone formula). We found no statement there or elsewhere that these limits turn pushouts of contexts into pullbacks derivably.
- The difficulty is not the existence of the comparison but its inverse: rules 1–4 give no operation that moves a cone along invertible cells at its boundary (a homotopy-extension or isofibration property of restriction C_{Θ₂}Y → C_{Θ₀}Y), and no coherence comparing a collapsed cylinder with a globe as cones.

## Why it matters

The answer decides whether a one-square datum (a section of a comparison map between lax cotensors) can define "relatively groupoidal above level k" for a map in such a theory, with its use rule ("a cell is invertible as soon as its image is") derived at every level. At level k the use rule is immediate; each further level is exactly one instance of (★). A positive answer to Question 1 removes a primitive invertibility rule; a negative one says which extra rule is needed.

## Literature search (2026-12-22)

Campion 2311.00205 (semantics of the decomposition); Mikhail 2412.13310 (lax limits in CaTT, no gluing result found); Finster–Mimram 2017 (CaTT); Ara–Maltsiniotis (Steiner joins and the Gray cylinder). Search terms: CaTT lax limit pushout, Gray cotensor suspension type theory, Steiner pushout cotensor derivable. Nothing found that settles derivability.
