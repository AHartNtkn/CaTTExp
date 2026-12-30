# Exponentiable functors of (∞,ω)-categories

## Setting

Cat is the ∞-category of univalent (∞,ω)-categories, the limit of the ∞-categories of (∞,n)-categories along the functors that discard non-invertible top cells. Dᵏ is the walking k-cell, and ∂Dᵏ its boundary. ⊗ is the Gray tensor product, and [D¹, B] is the (∞,ω)-category with maps W → [D¹, B] the maps W ⊗ D¹ → B. A globular sum is an iterated gluing S = D^{k₀} ⊔_{D^{i₁}} D^{k₁} ⊔ … ⊔_{D^{i_r}} D^{k_r}, where each D^{i} is included as an iterated target on its left and as an iterated source on its right.

A functor p : U → B is **exponentiable** if pullback p* : Cat/B → Cat/U has a right adjoint. As Cat is presentable, this says that p* preserves colimits.

For functors f : X → B and g : Y → B the lax comma X ↓ Y is X ×_B [D¹, B] ×_B Y. A cocartesian fibration over B is meant in the sense that corresponds to functors from B to (∞,ω)-categories, and a cartesian one is its dual.

## What is known

- For (∞,1)-categories, p is exponentiable iff for every arrow a : u → u′ of U and every factorisation p(a) = g ∘ f, the ∞-category of factorisations of a over (f, g) is weakly contractible (Conduché, Giraud; Ayala and Francis, *Fibrations of ∞-categories*, arXiv:1702.02681, Lemma 1.11).
- Discrete Conduché functors of (∞,ω)-categories are exponentiable. These are the functors right orthogonal to Dᵏ⁺¹ → Dᵏ and to the compositions Dᵏ → Dᵏ ⊔_{Dⁱ} Dᵏ, i < k (Loubaton, arXiv:2406.05425, Theorem 2.2.2.10).
- Cocartesian and cartesian fibrations are exponentiable (Gepner and Heine, *Colimits in oriented category theory*, arXiv:2608.02592, Theorem 4.7.3; for marked categories Loubaton, arXiv:2406.05425, Theorem 3.2.3.15).
- p is exponentiable iff for every globular sum S and every S → B, the pullback U ×_B S is the colimit of the pullbacks of U to the discs of S (Gepner and Heine, same paper, Proposition 4.7.6). So the condition concerns only the composition of cells.
- Exponentiable functors are closed under composition and pullback.
- {0 < 2} → [2] is not exponentiable. The functor {0 < 2} → [2] is also U → U ↓ B for p the identity of D¹.

## Questions

1. **Characterise the exponentiable functors of (∞,ω)-categories by factorisations of cells.** Find a condition of this form, for all 0 ≤ i < k at once: for every k-cell a of U and every way to write p(a) as a composite of two k-cells of B along an i-cell, a certain space or (∞,ω)-category of factorisations of a over it is contractible. The condition should be equivalent to exponentiability, and give the known one for (∞,1)-categories. Say what the morphisms between two factorisations are when U has directed cells above dimension i. In particular, is it enough to ask the condition on globular sums above for sums of two discs D^j ⊔_{Dⁱ} Dᵏ?
2. **Construct the right adjoint from fibrations.** Let p : U → B be exponentiable and C an (∞,ω)-category. Give a construction of the (∞,ω)-category Z → B with Map_{/B}(W, Z) ≃ Map(W ×_B U, C) that uses only:
   - finite limits, and [D¹, –];
   - the right adjoints to pullback along cocartesian and cartesian fibrations;
   - colimits of finite diagrams, and sequential colimits;
   - the (∞,ω)-category whose objects are a given family of (∞,ω)-categories over a space and whose homs are the functors between them;
   - sub-objects given by a class of cells closed under composition.

   Or prove that some exponentiable p has no such construction that is natural under pullback in B.

*If the general case of 2 is out of reach,* answer it for discrete Conduché functors.

## What would count as an answer

For 1, a theorem with proof, or a functor that meets the condition and is not exponentiable. For 2, a construction with a proof of its universal property, or a proof that there is none. A precise reference is enough for either.
