# Are equivalences of (∞,∞)-categories detected on finite-dimensional cells in every fixed point of enrichment?

## Setting

Let 𝒮 be the ∞-category of spaces. For a presentable, cartesian closed ∞-category 𝒱, let 𝒱-Cat be the ∞-category of complete (univalent) 𝒱-enriched ∞-categories, with the cartesian product. A **fixed point** is such a 𝒱 with a product-preserving equivalence Φ : 𝒱 ≃ 𝒱-Cat. So each X in 𝒱 has a space of objects X₀ = Map(1, X), and for objects x, y a hom object X(x, y) in 𝒱, and X is determined by these data.

Define the disks in 𝒱 by D⁰ := 1, and Dⁿ⁺¹ := the 𝒱-category with two objects 0, 1 and homs 𝒱(0, 1) = Dⁿ, 𝒱(0, 0) = 𝒱(1, 1) = 1, 𝒱(1, 0) = ∅. The space of n-cells of X is Map(Dⁿ, X), for each natural number n.

Let I := D¹. An object K is a **groupoid object** if the constant map K → Fun(I, K) is an equivalence.

**Known.**
- The (∞,∞)-categories with inductively defined equivalences, Cat_ω := lim(… → Cat_(∞,2) → Cat_(∞,1) → 𝒮) along the maximal sub-(∞,n)-category functors, form a fixed point. It is initial among presentable fixed points, with left adjoints as maps (Goldthorpe, arXiv:2307.00442). The version with coinductive equivalences is also a fixed point, and is a localisation of Cat_ω.
- In both, a map is an equivalence if it is an equivalence on spaces of n-cells for all n.
- In any fixed point, a map that is an equivalence on spaces of objects and on all hom objects is an equivalence. This does not give the statement about cells, because the reduction from a map to its maps of homs does not end.

**A heuristic for a counterexample.** An object P with one object, whose hom is again of the same kind, and so on, has exactly one n-cell for every n. It need not be 1. For example, one may think of a commutative monoid placed "in dimension ω": P = P⁰ with Pᵐ ≃ the hom object of Pᵐ⁻¹ at its only object. Sequences of this kind occur as categorical spectra. The question is whether they can be objects of a fixed point.

## Questions

1. **Main question.** Is it true in every fixed point 𝒱 that a map X → Y is an equivalence if Map(K × Dⁿ, X) → Map(K × Dⁿ, Y) is an equivalence for every groupoid object K and every natural number n? Give a proof, or a fixed point in which it fails.
2. If it can fail, can 𝒱 also be chosen with the following further structure, all of which Cat_ω has?
   (a) A closed monoidal structure ⊗ with unit 1 that extends the Gray tensor product of the disks.
   (b) For a map p : E → S, the notion of cocartesian fibration defined by a lift for the lax comma object p ↓ S. Fibrations over a pushout of S correspond to compatible fibrations over the pieces. Fibrations over the Gray cylinder S ⊗ I correspond to pairs of fibrations over S with an arbitrary map between their total objects over S.
   (c) For each family of objects of L closed under equivalence, a full subobject of L with exactly these objects.
3. If it always holds given (a)–(c), which of these are used?

*Fallback.* Answer question 1 for the fixed points that are ∞-categories of sheaves on a site which contains the disks, or classify the presentable fixed points.
