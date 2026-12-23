# Does a Gray tensor product force (∞,∞)-categories to be determined by their finite-dimensional cells?

## 1. Setting

𝒮 is the ∞-category of spaces. 1 and ∅ are the terminal and the initial object of the category at hand. For a presentable, cartesian closed ∞-category 𝒱, let 𝒱-Cat be the ∞-category of complete (univalent) 𝒱-enriched ∞-categories, with the cartesian product. A **fixed point** is such a 𝒱 with an equivalence 𝒱 ≃ 𝒱-Cat. So an object X of 𝒱 has a space of objects Map(1, X), and for objects x, y a hom object X(x, y) in 𝒱.

For A in 𝒱 let ΣA be the 𝒱-category with two objects 0, 1 and homs ΣA(0, 1) = A, ΣA(0, 0) = ΣA(1, 1) = 1, ΣA(1, 0) = ∅. Read it as an object of 𝒱, by the equivalence. A map f : A → B gives Σf : ΣA → ΣB. Put D⁰ := 1, Dⁿ⁺¹ := ΣDⁿ and I := D¹.

Let Cat_ω be the (∞,∞)-categories with inductively defined equivalences: the limit of … → Cat_(∞,2) → Cat_(∞,1) → 𝒮 along the functors that take the maximal sub-(∞,n)-category. It is the initial one among presentable fixed points and left adjoints (Goldthorpe, arXiv:2307.00442). So each fixed point 𝒱 has a canonical functor J : Cat_ω → 𝒱, which preserves colimits and finite products and is compatible with the equivalences.

The **groupoid objects** are the largest class of objects K of 𝒱 such that every 1-morphism of K is invertible and every hom object K(x, y) is again in the class. The colimits of constant diagrams at 1 are examples. We call them the spaces in 𝒱. An **n-cell** of X with parameters in K is a map K × Dⁿ → X. Say that **cells detect equivalences** in 𝒱 if every map f : X → Y for which

  Map(K × Dⁿ, X) → Map(K × Dⁿ, Y)

is an equivalence, for all groupoid objects K and all natural numbers n, is itself an equivalence.

**Known.** Cells detect equivalences in Cat_ω, already with K a space. In any fixed point, a map that is an equivalence on spaces of objects and on all hom objects is an equivalence.

## 2. Without a tensor, cells need not detect equivalences

*A sketch.* Let 𝒱₀ := Fun(Fin, 𝒮), the presheaves on the category Finᵒᵖ, which is the free category with finite products on one object g. A colimit-preserving functor out of 𝒱₀ that preserves finite products is the same as a choice of an object, the image of g. Let φ : 𝒱₀ → 𝒱₀-Cat be the one with φ(g) = Σg. Let 𝒱 be the colimit, among presentable ∞-categories and left adjoints, of 𝒱₀ → 𝒱₀-Cat → (𝒱₀-Cat)-Cat → …. The right adjoints in this chain preserve filtered colimits, so 𝒱-Cat is the colimit of the chain without its first term. Hence 𝒱 is a fixed point. Let G be the image of g. Then G ≃ ΣG.

Let S := colim (∅ → Σ∅ → Σ²∅ → …). Then S ≃ ΣS, and there is a map S → G. It is an equivalence on Map(K × Dⁿ, –) for all groupoid objects K, by induction on n:
- An object of 𝒱 without points is ∅. So if x, y in K lie over 0 and 1 under a map K → ΣY, then K(x, y) = ∅, because a point of it would be an equivalence between 0 and 1. Hence a map K → ΣY is a decomposition of K into two pieces.
- A map K × Dⁿ⁺¹ → ΣY is a decomposition of K into three pieces with, on the third piece K′, a natural family of maps K′(x, y) × Dⁿ → Y. Such families form a limit of spaces Map(K″ × Dⁿ, Y), with K″ a finite product of hom objects of K′, again a groupoid object.

But S → G has no section: G is compact, so a section would factor through some Σᵏ∅. As G ≃ ΣᵏG, there are 2k maps G → Σᵏ∅, and each factors through Dʲ for some j < k. If the identity of G factored through Dʲ, then after passing j times to the hom object from 0 to 1 the identity of G would factor through 1. But G has two objects that are not equivalent.

**What is excluded in general.** Let f : X → Y be a map in a fixed point with an equivalence f ≃ Σf of arrows. By the same induction on n, f is an equivalence on Map(K × Dⁿ, –) for all K and n. So if cells detect equivalences, then every X with X ≃ ΣX has S → X an equivalence.

## 3. The structure in question

A **Gray structure** on a fixed point 𝒱 consists of the following.

(a) A monoidal structure ⊗ on 𝒱 with unit 1 that preserves colimits in each variable, and a monoidal structure on J : (Cat_ω, ⊗) → (𝒱, ⊗), where Cat_ω has the Gray tensor product (the one with I ⊗ I the square that is filled by a non-invertible 2-cell).

(b) *Lax transformations are maps of total objects.* 𝒱 is cartesian closed, so it is enriched in itself, and is a large 𝒱-category. We extend ⊗ to large 𝒱-categories in a larger universe. Functors S → 𝒱, for S in 𝒱, are 𝒱-functors. For Y in 𝒱, or a large 𝒱-category Y, let Y^I be the object with Map(W, Y^I) = Map(W ⊗ I, Y). It has two projections to Y, source and target. For F : S → 𝒱 let ∫F → S be the pullback, along F, of the target projection of the part of 𝒱^I with source 1. The condition: for F, F′ : S → 𝒱, the space of functors S ⊗ I → 𝒱 that restrict to F and F′ at the two ends is equivalent to Map_{/S}(∫F, ∫F′), by the map that composes 1 → F(s) with F(s) → F′(s).

In Cat_ω, (b) is the correspondence between lax natural transformations and arbitrary maps of the associated cocartesian fibrations. If the orientation conventions in (b) are off by a duality, please correct them. This does not affect the question.

**The tensor alone is compatible with an object G ≃ ΣG.** Let G := "lim" (… → D² → D¹ → D⁰) in Pro(Cat_ω^c), where Cat_ω^c are the compact objects and Dⁿ⁺¹ → Dⁿ collapses the top cell. Then ΣG ≃ G, and Map(Dᵐ, G) ≃ Map(Dᵐ, S) for every m, with S as in section 2, formed in Cat_ω. The map S → G is not an equivalence: a map G → S factors through some Dⁿ, so G → S → G is not the identity. Let 𝒫 ⊂ Pro(Cat_ω^c) be a small full subcategory that contains Cat_ω^c and G and is closed under finite colimits and the levelwise ⊗. Then Ind(𝒫) is presentable, Cat_ω embeds in it, and ⊗ extends to a tensor that preserves colimits in each variable. *But Ind(𝒫) does not seem to be a fixed point.* The homs of an object glued from cells are infinite colimits of words in the cells. A map from G into such an object may use words whose length grows with the level, and in a 𝒱-category it would factor through words of bounded length.

## 4. Questions

1. **Main question.** Let 𝒱 be a fixed point with a Gray structure (a), (b). Do cells detect equivalences in 𝒱? Give a proof or a counterexample. A counterexample has to have both the equivalence 𝒱 ≃ 𝒱-Cat and the tensor, since each of them alone is compatible with G ≃ ΣG.
2. *A possible route to a counterexample.* Consider presentable, cartesian closed 𝒱 with a second monoidal structure ⊗ that preserves colimits in each variable, and with a colimit-preserving functor from Cat_ω that is monoidal for × and for ⊗. Is there, functorially in such 𝒱, a Gray tensor product on 𝒱-Cat? Its value on ΣA and ΣB would be built from A, B, ×, ⊗ and I, as ΣA ⊗ I is in Cat_ω. Then one could start from the free such 𝒱₀ on one object g and iterate g ↦ Σg, as in section 2. If it exists, does the resulting fixed point satisfy (b), and is S → G still not an equivalence there?
3. *Fallback.* Please check section 2 and the last paragraph of section 3, or correct them.
