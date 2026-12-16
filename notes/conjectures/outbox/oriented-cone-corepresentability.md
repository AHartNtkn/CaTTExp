# Corepresenting families of lax cones in oriented categories

## Setting and notation

- **Cat_(∞,ω)** is the ∞-category of (∞,ω)-categories, in the coinductively complete theory. **⊗** is Campion's Gray tensor product on it (arXiv 2311.00205, Theorem A). It is biclosed, preserves colimits in each variable, and agrees with the Steiner tensor on strongly loop-free Steiner complexes (Cor. 3.5). Orientation: in D¹ ⊗ D¹ the source of the 2-cell traverses the second factor first (Ara–Maltsiniotis; Gepner–Heine's ⊠). Fun^oplax(B, −) is the right adjoint of (−) ⊗ B.
- **𝒪** is the ∞-category of oriented categories of Gepner and Heine (*Oriented Category Theory*, arXiv 2510.10504). Informally, an oriented category X has objects, hom (∞,ω)-categories X(a, b), and composition X(a, b) ⊗ X(b, c) → X(a, c) along the Gray tensor, not the cartesian product. Cat_(∞,ω) embeds in 𝒪 (as the oriented categories satisfying a strict interchange law). The inclusion does not preserve pushouts: gluing two copies of the suspension Σ[1] end to end gives far hom [1] × [1] in Cat_(∞,ω) but [1] ⊗ [1] in 𝒪.
- **∞Cat**, Cat_(∞,ω) regarded as an oriented category through its lax (Gray) self-enrichment: the hom from A to B is Fun^oplax(A, B), or the lax variant. Fix the convention that makes the cotensor below correct.
- A **finite computad** A is a finite cell complex: generators attached one at a time along boundary spheres. A has a free oriented category Free_𝒪(A), built by the corresponding iterated pushouts in 𝒪.
- A **strongly loop-free Steiner complex** S (for example a globe Dⁿ, the composable pair D¹ ∨ D¹, a globular sum Dⁿ ∨_j Dⁿ, or any Gray product of these) has a free strict ω-category ν(S), which is also its free (∞,ω)-category. A **strict map** u : S → S′ means a strict functor ν(S) → ν(S′). It may send generators to composites, for example D¹ → D¹ ∨ D¹, i ↦ a ∗₀ b.

**Lax cones.** Let X be an oriented category, c an object of X and D : Free_𝒪(A) → X a functor. Suppose the representable X(c, −) is a functor of oriented categories into ∞Cat (this is part of the question). Then the composite X(c, D−) is an ∞Cat-valued diagram, and we write LaxCone_X(c, D) for its lax limit in ∞Cat. Concretely, it is built by cell attachment: one pullback L_{j−1} ×_{Fun^oplax(∂Dᵏ, H)} Fun^oplax(Dᵏ, H) per generator of A of dimension k, with H = X(c, D b). An n-cell of LaxCone_X(c, D) is then an "n-transfor of lax cones": per generator of dimension k, a map Dⁿ ⊗ Dᵏ → H with prescribed restriction to Dⁿ ⊗ ∂Dᵏ.

**The presentation.** For S as above, A a finite computad and c a fresh object, the cellular **relative Gray join** Tr_S(A; c) is the following computad, written here as an (augmented) chain complex. Take S ⊗ (c ⋆ A), with ⋆ the Steiner join, relative to the fixed part F = {c} ⊔ A: the cells e ⊗ x with e positive-dimensional and x ∈ F are killed, and the cells v ⊗ x for vertices v of S and x ∈ F are identified with x. Its generators are F together with one block {e ⊗ (c ⋆ t) : e a basis cell of S} for each generator t of A. (When A's boundaries are composite, the block's boundaries are composites in the free algebra, but the block structure is the same.) For S = D⁰ this is the cone computad. For S = Dⁿ its maps into a target are n-transfors between two cones. For S = D¹ ∨ D¹ they are two composable transfors.

## What is known

1. **The (∞,ω) case.** If one computes in Cat_(∞,ω) instead of 𝒪, the free (∞,ω)-category on Tr_S(A; c) is the pushout (S ⊗ Y) ⊔_{S ⊗ Y_F} Y_F, with Y the free (∞,ω)-category on c ⋆ A and Y_F the one on F. The proof is cellular induction on the generators of A: ⊗ preserves pushouts, and the local pieces S ⊗ (c ⋆ Dᵐ) relative to {c} ⊔ Dᵐ are strongly loop-free Steiner, hence homotopical (Campion 2311.00200). This expression is functorial in strict maps S → S′. It is not the right answer in 𝒪, because the interchanger of a component e ⊗ (c ⋆ x) with a 2-cell of A must not be invertible.
2. **Representability for diagrams in ∞Cat.** For D : Free(A) → ∞Cat, the cell-attachment lax limit L satisfies: the (∞,ω)-category of maps from an object c into L is LaxCone(c, D), and its n-cells are exactly the maps out of the free object on the cellular presentation Tr_{Dⁿ}(A; c). The ingredients are mixed currying, Fun^oplax(B, Fun^oplax(C, Z)) ≃ Fun^oplax(C ⊗ B, Z) by associativity of ⊗ (Gepner–Heine Notation 3.1.3), and the fact that representables preserve limits.
3. **Models.** Oriented categories are presented by a model structure on algebras for a globular coherator whose composition is Gray-oriented. That model structure is cofibrantly generated, every object is fibrant, and free algebras on finite computads are cofibrant, with cellular attachments homotopy pushouts. Its homotopy theory is 𝒪.
4. **Enriched Yoneda (possibly relevant).** Gepner–Heine, *Colimits in Oriented Category Theory* (arXiv 2608.02592), give an enriched Yoneda embedding and lemma for V-enriched ∞-categories (Thm 2.1.15, Lemma 2.1.16), treat oriented categories as Gray-enriched, and show C ⊠ D is the oriented colimit of the constant functor D → ∞Cat at C (Thm 4.3.7). Whether this yields Q1 directly, in particular the naturality in strict maps of S that send generators to composites, is not known to us.
5. **Invertibility.** For every (∞,ω)-category X, X ⊗ (Dⁿ → ℰⁿ) is the localization of X ⊗ Dⁿ at the atoms x ⊗ τₙ, where ℰⁿ is the walking n-equivalence. The same holds in the other variable.

## Questions

**Q1 (main).** For every finite computad A, every strongly loop-free Steiner complex S and every oriented category X, is there an equivalence of spaces

  Map_𝒪(Free_𝒪 Tr_S(A; c), X) ≃ { (c, D, φ) : c an object of X, D : Free_𝒪(A) → X, φ : S → LaxCone_X(c, D) in Cat_(∞,ω) },

natural in X and natural in strict maps u : S → S′? On the right-hand side u acts by precomposition. The equivalence should also be compatible with restriction to subcomplexes T ⊆ S. Equivalently: does the functor X ↦ {(c, D, φ)} send X to a space corepresented by Free_𝒪 Tr_S(A; c), functorially in S? Part of the question is whether X(c, −) is a functor of oriented categories into ∞Cat, i.e. an enriched Yoneda lemma for oriented categories. If Q1 fails, give a counterexample, and say which structure on S (for example, only maps sending generators to generators, or only cubes) restores it.

**Q2.** Is there a tensoring of 𝒪 over Cat_(∞,ω), (S, Z) ↦ S ⊛ Z, with Map_𝒪(S ⊛ Z, X) ≃ Map_{Cat_(∞,ω)}(S, Fun_𝒪(Z, X)) for a suitable (lax) functor (∞,ω)-category Fun_𝒪(Z, X)? If so, is Free_𝒪 Tr_S(A; c) the relative tensor S ⊛ Free_𝒪(c ⋆ A) ⊔_{S ⊛ Free_𝒪(F)} Free_𝒪(F), and does Q1 follow?

**Q3 (fallback).** Q1 for A a globular pasting diagram, or for A of dimension ≤ 2, with S ∈ {D¹, D¹ ∨ D¹}.

A proof, a counterexample, or a published reference settles a question.
