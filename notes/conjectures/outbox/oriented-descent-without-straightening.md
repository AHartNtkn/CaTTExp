# Oriented descent for all maps, derived from descent axioms without straightening

## Background

Work in Cat_ω, the (∞,ω)-categories (the inductive or the coinductive model). We use the following notation and facts.
- **Gray tensor.** ⊗ is the (lax) Gray tensor product of (∞,ω)-categories (Campion–Kapulkin–Maehara; Loubaton). ⟦D¹⟧ is the walking arrow 0 → 1. For an n-cell α and the generating arrow i of ⟦D¹⟧, the boundaries obey ∂^±(α ⊗ i) ∋ α ⊗ ∂^{(−1)^n ±} i. In particular, for an arrow β : b → b′, the 2-cell β ⊗ i goes from the upper path u_b ; (β ⊗ 1) to the lower path (β ⊗ 0) ; u_{b′}, where u_b := b ⊗ i.
- **Mixed cells and C1′.** A mixed cell of A ⊗ W is α ⊗ w with α and w both of positive dimension. *Fact (C1′):* the comparison A ⊗ W → A × W is the localisation at the mixed cells, i.e. maps A × W → X are exactly the maps A ⊗ W → X sending every mixed cell to an invertible cell.
- **Partially lax colimits.** For a finite computad (polygraph) Γ, a marking μ (a set of positive-dimensional generators of Γ) and a diagram γ, colim^μ_Γ γ is the partially lax colimit: lax along unmarked generators, pseudo along marked ones. For an unmarked edge h : x → y, its contribution is the Gray cylinder γ(x) ⊗ ⟦D¹⟧, glued to γ(y) along γ(x) × {1} via γ(h).
- **Cocartesian fibrations** are in the sense of Gepner–Heine (arXiv:2608.02592). The axioms below use the following parts of the definition: cocartesian lifts of arrows (a left adjoint with invertible unit to the comparison [⟦D¹⟧, E]^♮ → (p ↓ X)^♮ of marked cotensor and marked comma); fibred hom maps Hom_E(x, y) → Hom_X(px, py) that are cartesian fibrations, recursively with alternating variance; and whiskering preserving distinguished cells.

**Axioms.** Only these may be used. In particular there is no straightening, no object classifying (∞,ω)-categories or fibrations, and no functor category into Cat_ω.
- (DESC₀) For every finite Γ, marking μ and diagram γ, and every family of cocartesian fibrations E_x → γ(x) with cocartesian transport functors along the generators of Γ (lax along unmarked ones, invertible along marked ones), there is a glued cocartesian fibration over colim^μ_Γ γ restricting to the given data.
- (DESC_{k+1}, cocartesian) For μ arbitrary: k-cells over the colimit between glued fibrations, whose restrictions to the pieces are cocartesian functors with invertible comparisons, are glued uniquely from their restrictions.
- (DESC, μ = all) For pseudo colimits (μ marks everything): maps over the colimit, at every level and for *all* maps, are glued uniquely from their restrictions. Base change along a cocartesian fibration preserves pseudo colimits (descent/universality).
- (DJ) For every object x of C, the slice x ↓ C → C is the free cocartesian fibration on a point over x. (Yoneda: maps x ↓ C → Q over C are the objects of Q_x.)
- (C1′) as above.
- Ordinary finite limits and colimits, and pullbacks of cocartesian fibrations.

**Known results (by straightening, which is not available here).**
- For cocartesian E, E′ → S = colim^μ_Γ γ, the maps E → E′ over S (all maps, not only cocartesian ones) are the compatible families consisting of maps θ_x : E_x → E′_x over γ(x) and, along each unmarked edge h, a map (γ(x) ⊗ ⟦D¹⟧) ×_{γ(x)} E_x → h*E′_y over γ(x) with the given ends. Higher generators give higher coherences. This follows from Loubaton's straightening and the representing property of oriented colimits (Loubaton arXiv:2406.05425; Gepner–Heine, Fib. Cor. 2.3.24, Col. Thm 3.4.6, Thm 4.7.3).
- Two naive readings fail. Comparisons read as Gray cells E_x ⊗ ⟦D¹⟧ → E′ fail on a single edge: 1_I over ⟦D¹⟧, with I the walking arrow. Comparisons read as natural transformations fail over the oriented colimit of I → 1 (the free directed triangle).

## Questions

**Q (main).** From the axioms above alone, derive the all-map oriented descent statement in the "Known results" bullet, for every finite Γ and every marking μ, at every level of cells. Alternatively, show that it is not derivable: give a model of the axioms (for instance a sub-class of fibrations, or a different ambient category) in which it fails.

Equivalently, by base change: derive the **relative Gray collage formula.** For cocartesian fibrations E₀, E₁ → B and any functor t : E₀ → E₁ over B, the fibration over B ⊗ ⟦D¹⟧ glued from (E₀, E₁, t) has total space
  ((B ⊗ ⟦D¹⟧) ×_B E₀) ⊔_{E₀ × {1}} E₁.
State this for cocartesian t if needed, which is the case DESC₀ covers. We would like a derivation that also handles maps *into* such a fibration, i.e. maps (B ⊗ ⟦D¹⟧) ×_B X → F over B ⊗ ⟦D¹⟧ with 0-end r correspond to maps (B ⊗ ⟦D¹⟧) ×_B X → (B ⊗ ⟦D¹⟧) ×_B F₁ with 0-end (transport) ∘ r.

**Sub-steps we have isolated.** Our in-house attempt reduces Q to the following two. Either may be answered separately.
1. **Pushouts along cosieves.** Let X ↪ Z be a full cosieve (the preimage of 1 under some Z → ⟦D¹⟧) and f : X → Y any functor. Derive, from the axioms, that T = Z ⊔_X Y has T(z, z′) = Z(z, z′), T(y, y′) = Y(y, y′), T(y, z) = ∅, and T(z, y) ≃ the colimit (coend) of Z(z, x) × Y(fx, y) over x in X, as hom (∞,ω−1)-categories. If this needs an additional axiom, identify the weakest natural one. A candidate is "every functor to ⟦D¹⟧ is exponentiable", or descent over ⟦D¹⟧ for arbitrary maps to ⟦D¹⟧.
2. **Fibrewise localisation.** For a cocartesian X → B, show that X ⊗ ⟦D¹⟧ → (B ⊗ ⟦D¹⟧) ×_B X is the localisation at the mixed cells w ⊗ i with w vertical (lying over an identity of B), using C1′ fibrewise and descent.

**Fallback.** The case B = ⟦D¹⟧ with E₀, E₁ having (∞,1)-categorical fibres, provided the argument visibly uses only the axioms.

## What would count as a solution

A derivation from the axioms, or a model of the axioms where the statement fails, or a reference that proves it under hypotheses implied by the axioms.

## Literature search (2026-12-22)

The statement itself is known via straightening (Loubaton; Gepner–Heine). For (∞,1)-categories, exponentiability of every functor to [1] is due to Ayala–Francis (arXiv:1702.02681), and it gives sub-step 1 in that case. We found no derivation of sub-step 1 or Q for (∞,ω)-categories that avoids straightening.
