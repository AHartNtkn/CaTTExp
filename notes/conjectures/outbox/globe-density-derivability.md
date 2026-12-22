# Is "every object is the image of its globes" derivable from limits, colimits, the Gray tensor and initial algebras?

## Background

**Ambient.** Coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504) with the lax Gray tensor ⊗. Dⁿ is the n-globe, σ_n : Dⁿ → Dⁿ⁻¹ the collapse of the top cell, I = D¹, J the walking invertible arrow, ⊤ terminal. For a cell a : Dⁿ → X (n ≥ 1), a ⊗ e is the image of the top cell of Dⁿ ⊗ I along a ⊗ I. A *cell* of level k between maps X → W is a map X ⊗ Dᵏ → W.

**The formers.** Constructions are finite terms in object variables. Universal properties are witnessed by maps and invertible higher cells, never by strict equations, and every construction is stable under substitution.
1. *Limits* of finite diagrams, with lax, pseudo or strict cone cells chosen per cell. This includes lax cotensors [K, –] (maps X → [K, Z] are maps X ⊗ K → Z), pseudo cotensors [K, –]^♮ (maps X × K → Z) and the comparison j : [K, Z]^♮ → [K, Z].
2. *Colimits* of finite diagrams.
3. *Gray-closed and cartesian structure:* ⊗, both residuals, ×, cartesian exponentials. The product is the localisation of ⊗ at the mixed cells.
4. *Full sub-objects on points:* for a term c(x) in a generic point x : ⊤ → L, the full sub-object of L on the points where c(x) is invertible, k-groupoidal, n-truncated, or a conjunction of these.
5. *Initial algebras* of finite strictly positive signatures, possibly with several sorts, sorts over fixed bases (a structure map X → B, operations over B), operations whose sources are finite limits of the sorts with fixed objects, and **cell constructors**. An example of a cell constructor is the propositional truncation ‖A‖ = μ(X, g : A → X, r : π₁ ≃ π₂ on X × X).
6. *Localisation at an object-indexed family of arrows* (for w : W → [I, E]^♮, the pushout of E ← W × I → W × J), and in higher dimensions likewise.

**Known constructions in this language.**
- *The groupoid core* K(B) := B ×_{[I, B⊗I]} [I, B⊗I]^♮ (the pullback of j along the unit). Maps X → K(B) are the maps X → B sending every cell of dimension ≥ 1 to an invertible cell, because X × I is X ⊗ I localised at the mixed cells and the cylinder with both ends collapsed is the suspension. Then M(A, B) := K(B^A) ≃ Map(A, B), the mapping space as an object.
- *The globe family.* With N the initial algebra of zero and successor, an initial algebra over N gives U → N with fibres Uₙ = Dⁿ (iterated suspension, a finite pushout fibrewise). The family of collapses σ is built in the same way. For a family P → N, the object with fibres M(Pₙ, B) is a finite pullback of mapping spaces over decidable equality on N.
- *Images.* For v : A → B, Im_B(v) := μ(X over B, s : A → X over v, r : π₁ ≃ π₂ in the slice on X ×_B X). Its models are exactly the monos into B through which v factors, so Im_B(v) is the image. If C → B is mono, v factors through it, and every globe of C lifts to A over B, then Im_B(v) ≃ C.
- *Consequently*, in coinductively complete (∞,ω)-categories, the k-core is Im_Y(∐_{j<k} M(Dʲ, Y) × Dʲ → Y), and more generally every wide sub-object cut out by invertibility at a definable set of levels is an image of a family of globes.

**The principles in question.** For an object W let ev_W : ∐ₙ M(Dⁿ, W) × Dⁿ → W be the evaluation of the internal family of all globes of W, indexed over N through U.
- **(D) Density.** The structure map Im_W(ev_W) → W is an equivalence, naturally in W.
- **(C) Collapse.** An invertible n-cell a : Dⁿ → W (n ≥ 1) factors through σ_n, with an invertible comparison, uniquely up to higher cells.

Both are true in coinductively complete (∞,ω)-categories. (D) is statement "Im_B(v) ≃ C" above with C = W, and (C) is completeness. (D) also holds in strict ω-categories, where K(Z) is the set of objects of Z, and pointwise in diagram categories Fun(E, 𝒞). (C) fails in strict ω-categories.

**Why it matters for derivations.** Suppose h : W → Y sends every cell of dimension ≥ k to an invertible cell. To build the lift W → Im_Y(…) *within the language*, one maps Im_W(ev_W) into the pullback of the image along h by the recursor, and then needs a map W → Im_W(ev_W). That map is (D). Turning "h sends an n-cell to an invertible cell" into "the image globe factors through D^{k−1}" is (C).

## Questions

1. **(Main.)** Is (D) derivable from the formers, as a construction d_W : W → Im_W(ev_W) uniform in W with invertible cells exhibiting it as inverse to the structure map? Or is it independent? For independence, give a structure that interprets formers 1–6 with their universal properties but has an object W for which Im_W(ev_W) → W is not an equivalence. State the most general form the answer gives, for example: which extensionality principle (density of globes, Θ-density, or a cotensor-detection axiom) is the weakest addition that derives (D).
2. **(The same for completeness.)** Is (C) derivable from the formers when they are read in coinductively complete (∞,ω)-categories, or is it independent of their universal properties? Does (D) imply (C), or (C) imply (D), in the presence of the formers?
3. **(Fallback.)** Either question restricted to the formers without item 4, or without cell constructors in item 5.

## Why it matters

Both principles are extensionality statements: an object is generated by its cells, and invertible cells are degenerate. A language with limits, colimits, the Gray tensor and initial algebras defines the wide sub-objects cut out by invertibility (cores of every level). It proves their universal property only if it can decompose an arbitrary object into its cells. If (D) is derivable, such sub-objects need no primitive comprehension former. If (D) is independent, the minimal principle that recovers it is the price of dropping one.

## What would count as a solution

A uniform construction of d_W and its inverse cells. Or a structure interpreting the formers in which (D) or (C) fails, with the verification that each former keeps its universal property there. Or a reference.

## Literature

Θ-density of strict and weak ω-categories (Berger, *A cellular nerve for higher categories*, Adv. Math. 2002; Ara, *Higher quasi-categories vs higher Rezk spaces*, J. K-Theory 2014) and completeness of Θ-spaces (Rezk, *A Cartesian presentation of weak n-categories*, Geom. Topol. 2010) are external statements about the ambient. No internal version in a type theory without universes is known to us.
