# Does the nerve over Gray tensors of globes turn the Gray tensor into Day convolution?

## Setting and notation

- **Strict ω-categories and the Gray tensor.** ωCat is the category of strict ω-categories and strict ω-functors. ⊗ is the (lax) Gray tensor product of strict ω-categories (Crans 1995; Al-Agl–Steiner 1993; Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668, Appendix A). It makes ωCat a biclosed monoidal category with unit the point 𝟙.
- **Steiner complexes.** For an augmented directed complex K (Steiner, *Omega-categories and chain complexes*, 2004), ν(K) is the associated strict ω-category. On complexes with a loop-free unital basis (strong Steiner complexes) ν is fully faithful, and ν(K ⊗ L) ≅ ν(K) ⊗ ν(L), where K ⊗ L is the tensor of complexes with the Leibniz boundary (Steiner 2004; Ara–Maltsiniotis 1607.00668, App. A). λDⁿ denotes the complex of the n-globe: one basis cell top in degree n and cells sᵢ, tᵢ in each degree i < n, with ∂⁻ = s_{d−1} and ∂⁺ = t_{d−1} on every cell of degree d ≥ 1.
- **The site 𝒢.** 𝒢 is the full subcategory of ωCat on the objects ν(λD^{n₁} ⊗ … ⊗ λD^{n_k}), k ≥ 0, n_i ≥ 0 (the empty tensor is 𝟙). 𝒢 is closed under ⊗, so ⊗ restricts to a monoidal structure on 𝒢. It contains the globes Dⁿ = ν(λDⁿ) and the cubes ν(λD¹)^{⊗k}, together with all strict ω-functors between them (faces, degeneracies, connections, diagonal composite paths, and so on).
- **Day convolution.** Psh(𝒢) is the category of presheaves of sets on 𝒢. ⊛ is the Day convolution of the monoidal structure ⊗ on 𝒢:
  (X ⊛ Y)(C) = ∫^{K, L ∈ 𝒢} 𝒢(C, K ⊗ L) × X(K) × Y(L).
  It is biclosed, and y(K) ⊛ y(L) ≅ y(K ⊗ L).
- **The nerve.** N : ωCat → Psh(𝒢), N(A)(C) = ωCat(C, A). Since N(A) ⊛ N(B) is a coend, the maps ωCat(K, A) × ωCat(L, B) → ωCat(K ⊗ L, A ⊗ B), (f, g) ↦ f ⊗ g, induce a natural comparison
  μ_{A,B} : N(A) ⊛ N(B) → N(A ⊗ B),
  which makes N lax monoidal (with N(𝟙) = y(𝟙)). More generally there is μ_{A₁,…,A_k} : N(A₁) ⊛ … ⊛ N(A_k) → N(A₁ ⊗ … ⊗ A_k).

## What is known

1. **Representables.** For A = K, B = L in 𝒢, μ_{K,L} is the isomorphism y(K) ⊛ y(L) ≅ y(K ⊗ L). This uses that N restricted to 𝒢 is the Yoneda embedding.
2. **Closures.** Each object of 𝒢 is a strong Steiner complex, so for K ∈ 𝒢 and B ∈ ωCat, [y(K), N(B)](L) = N(B)(K ⊗ L) = ωCat(K ⊗ L, B) ≅ ωCat(L, Hom_lax(K, B)). So [y(K), N(B)] ≅ N(Hom_lax(K, B)), and the internal homs of Day convolution send nerves to nerves. For general X, [X, N(B)] is a limit of such, so it is again a nerve because N preserves limits.
3. **Cubical nerve.** The cubes of 𝒢 with all strict maps between them include faces, degeneracies and connections. By Al-Agl–Brown–Steiner (*Multiple categories: the equivalence of a globular and a cubical approach*, Adv. Math. 170, 2002), strict ω-categories are equivalent to cubical ω-categories with connections, and the cubical nerve is fully faithful. Since every globe Dⁿ is a retract in 𝒢 of the cube (D¹)^{⊗n}, it follows that N is fully faithful.
4. **Surjectivity on cells looks plausible.** Take n-cells, i.e. C = Dⁿ. An n-cell of A ⊗ B is a pasting of cells a ⊗ b. In small cases it lifts to a single map Dⁿ → K ⊗ L with K → A and L → B, by taking K and L to be cubes that carry "thin" connection squares. For example, the 1-cell (a₁ ⊗ 1)(1 ⊗ b₁)(a₂ ⊗ 1)(1 ⊗ b₂) of A ⊗ B, for composable 1-cells a₁, a₂ in A and b₁, b₂ in B, is the image of an edge path in the 4-cube D¹⊗D¹⊗D¹⊗D¹. Here K = D¹ ⊗ D¹ → A is the thin square with bottom a₁, right a₂, left identity and top a₂a₁, and L → B is the same for b₁, b₂. In the same way, the coend identifies (a₂a₁) ⊗ 1 with the path through the thin square, via the strict map D¹ → D¹ ⊗ D¹ that picks the composite path. No general argument is known to us, and injectivity is unclear. Distinct representatives of one cell of A ⊗ B must be joined by a zigzag of maps of 𝒢, and it is not clear this holds for identifications such as interchange.
5. **A related folklore claim.** It is sometimes said that "the Day convolution of nerves is not a nerve". We do not know a reference or a counterexample for this site. If μ were an isomorphism, the Day convolution of nerves would be the nerve of the Gray tensor.

## Why it matters

Presheaves on Gray tensors of globes, with Day convolution, give an elementary, fully constructive semantics of directed type theories with a tensor and two closures. In this semantics every construction is checked by finite computation with chain maps. Interpreting such a theory in strict ω-categories with the Gray tensor is much harder to formalize. A positive answer would make the elementary semantics agree exactly with the strict ω-categorical one, tensors included. It would also give every cell set (X ⊛ Y)(Dⁿ) of nerves the composition of a strict ω-category, preserved by all natural maps. A negative answer would show exactly which cells or identifications are missing.

## Questions

**Q1 (main).** Is N strong monoidal, i.e. is μ_{A,B} : N(A) ⊛ N(B) → N(A ⊗ B) an isomorphism of presheaves on 𝒢, for all strict ω-categories A and B? If not, give a counterexample and determine the set of objects C ∈ 𝒢 at which μ_{A,B}(C) is bijective for all A, B. In particular: is μ(Dⁿ) bijective for every globe Dⁿ? When a component fails, say whether it fails to be surjective or to be injective.

**Q2.** For every k and all strict ω-categories A₁, …, A_k, is μ_{A₁,…,A_k}(Dⁿ) : (N(A₁) ⊛ … ⊛ N(A_k))(Dⁿ) → ωCat(Dⁿ, A₁ ⊗ … ⊗ A_k) a bijection for every n? This does not follow from the case k = 2 by induction if N(A₁) ⊛ N(A₂) is not a nerve. If yes, then for every presheaf of the form N(A₁) ⊛ … ⊛ N(A_k), the globular set of its values at globes carries the strict ω-category structure of A₁ ⊗ … ⊗ A_k, and every natural map between two such presheaves acts on it by a strict ω-functor. Is that last statement true?

**Q3 (fallback).** Q1 and Q2 when the A_i are themselves in 𝒢, or are free strict ω-categories on finite globular pasting diagrams, and n ≤ 2.

A proof, a counterexample, or a published reference settles a question.

## Literature search (2026-12-16)

Searches for Day convolution of nerves against the Gray tensor (nerve strong monoidal; cubical nerve and Gray tensor) found nothing that settles this. Related: Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal* (arXiv 1909.13564); Campion–Kapulkin–Maehara, *A cubical model for (∞, n)-categories* (arXiv 2005.07603), which uses Day-convolution-type geometric products on cubical sets with connections; the nLab entries on the Gray tensor product and Day convolution.
