# Gray tensor products with an ∞-groupoid factor

## Setting

Work in Cat_ω, the ∞-category of (∞,ω)-categories. Any of the standard models will do, for example complicial sets or the Campion–Kapulkin–Maehara cubical model. Let ⊗ be the lax Gray tensor product, which is associative, unital and not symmetric. Let × be the cartesian product. There is a natural comparison map X ⊗ Y → X × Y.

An *∞-groupoid* is an (∞,ω)-category in which every cell is invertible, that is, a space. Write E¹ for the walking equivalence, which is contractible, and S⁰ = {0, 1} ⊂ E¹ for its endpoints.

**What is known.**
- For 2-categories, the pseudo Gray tensor A ⊗_p B → A × B is a biequivalence (Gordon–Power–Street, *Coherence for tricategories*, 1995).
- In the lax Gray tensor, a lax interchange cell between an invertible cell and any cell is invertible.
- When one factor is a space, the comparison is expected to be an equivalence.

## Questions

**Q1 (main).** Let K be an ∞-groupoid and X any (∞,ω)-category. Prove that the comparison maps X ⊗ K → X × K and K ⊗ X → K × X are equivalences, naturally in X and K. Hence X ⊗ K ≃ K ⊗ X naturally. If this fails, identify the largest class of K for which it holds.

**Q2.** Deduce the relative form. For any X, Y and any ∞-groupoid K with a subspace K₀ ⊂ K, the composite equivalence

  X ⊗ K ⊗ Y ≃ X ⊗ Y ⊗ K,

obtained from Q1 and associativity, restricts on X ⊗ K₀ ⊗ Y to the evident identification X ⊗ K₀ ⊗ Y ≅ X ⊗ Y ⊗ K₀. This is immediate if K₀ is discrete.

As a consequence, the space of such equivalences relative to K₀ is contractible when K is contractible, for example K = E¹ with K₀ = S⁰.

**Q3 (fallback).** Prove Q1 for K = E¹. Equivalently, show that the cotensor by E¹ commutes with the lax internal homs: Fun^{lax}(X, Y)^{E¹} ≃ Fun^{lax}(X, Y^{E¹}) and the same on the other side.
