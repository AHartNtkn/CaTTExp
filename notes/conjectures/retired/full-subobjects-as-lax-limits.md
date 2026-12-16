# Full sub-objects cut out by a property of objects: are they lax weighted limits?

## Setting

Let ω**Cat** be the category of strict ω-categories and strict ω-functors, and ⊗ the lax Gray tensor product of Ara–Maltsiniotis (equivalently Steiner's, on strong Steiner complexes). The internal hom for ⊗ makes ω**Cat** a closed monoidal category. Let 𝒦 be ω**Cat** enriched over itself by this hom: Hom_𝒦(A, B) = Fun_lax(A, B), whose 1-cells are lax transformations, 2-cells are lax modifications, and so on.

Let Dⁿ be the n-globe, and let J be the free-living isomorphism (two objects, mutually inverse 1-cells, no other non-identity cells).

For an ω-category Y, write [D¹, Y] := Fun_lax(D¹, Y), the lax arrow object. Its objects are the 1-cells of Y. A 1-cell from ζ₁ : x₁ → y₁ to ζ₂ : x₂ → y₂ is a triple (u : x₁ → x₂, ū : y₁ → y₂, Σ : ū ζ₁ ⇒ ζ₂ u), a "lax square".

Let **Inv(Y)** ⊂ [D¹, Y] be the **full** sub-ω-category on the 1-cells of Y that are invertible (strictly or weakly; both readings are of interest).

Two facts are known:
- *(F1)* The restriction Fun_lax(J, Y) → [D¹, Y] along D¹ → J lands in squares whose filler Σ is invertible: lax naturality at an invertible 1-cell is invertible. So Fun_lax(J, Y) is not Inv(Y). In the walking 2-cell Y = (f ⇒ g : 0 → 1), the square (g, f, f ⇒ g) from 1₀ to 1₁ is a 1-cell of Inv(Y) that is not in the image.
- *(F2)* Inv(Y) represents the 𝒦-functor W ↦ {lax transformations α : F ⇒ G : W → Y such that every component α_w, w an object of W, is invertible}. Its 1-cells between two such α are all lax modifications. This mentions the objects of W, and no single hom Fun_lax(Φ, Y) does so directly.

"Weighted limit" means a 𝒦-enriched weighted limit: for a small 𝒦-category 𝒟, a diagram D : 𝒟 → 𝒦 and a weight Φ : 𝒟 → ω**Cat**, {Φ, D} is the object representing W ↦ [𝒟, ω**Cat**](Φ, Hom_𝒦(W, D–)), where the functor category uses enriched (strict) natural transformations. Include also *marked* (partially lax) limits: the weight carries a set of marked cells, and cone components at marked cells must be invertible, as in Lack–Shulman's limits for F-categories (tight/loose morphisms, arXiv:1104.2111) and Verity's complicial marked objects.

## Questions

1. **(Main.)** Characterise the full sub-objects of objects of 𝒦 that are weighted limits, possibly marked. Precisely: let S be a property of objects of Hom_𝒦(⊤, –)-shaped data that is stable under invertible cells, for instance "the 1-cell is invertible", or "the component of a given cell is invertible". When is the full sub-ω-category of a weighted limit L(Y) on the objects satisfying S again a weighted limit of a diagram built from Y, naturally in Y? In particular, prove or refute:
   **Conjecture.** There is no weighted limit, marked or not, of any finite diagram in 𝒦 built from Y, that is isomorphic to Inv(Y) naturally in Y ∈ 𝒦.
   If the conjecture is false, give the weight and diagram. If it is true, identify the obstruction. The expected one: weighted limits preserve some property, such as "every 1-cell between objects in the image of the restriction from a marked shape has invertible filler", that full sub-objects on a property of objects violate.

2. If the answer to 1 is negative, what is the smallest enriched-categorical structure that adds such sub-objects? One candidate is an extra marking flavour: a cell of the weight marked "invertible at objects only", whose cone component must be invertible only after whiskering by each object of the apex, with cone morphisms unrestricted. Is that structure a known one, for example in Lack–Shulman's F-categories, in rigged or enhanced settings, or in complicial sets? Is the 𝒦-functor W ↦ {cones invertible at objects of W} always representable in ω**Cat**?

3. *(Fallback, only if 1 is out of reach.)* The same questions in the 3-category of strict 2-categories, strict 2-functors, lax transformations and modifications, with Gray's tensor, for Y a 2-category.

## Known results to use

- The Gray tensor and its duals: (A ⊗ B)^op ≅ B^op ⊗ A^op and (A ⊗ B)^co ≅ B^co ⊗ A^co, where op reverses cells of odd dimension and co reverses cells of even dimension (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, Appendix A).
- Fact (F1) is elementary: if c : F ⇒ G is lax and u is invertible with inverse v, whisker the naturality cell at v by G u and F u and compose with the cell at u. The two cells are mutually inverse when 2-cells form a preorder, and the general case follows the same way.
- Lack–Shulman, *Enhanced 2-categories and limits for lax morphisms*, Adv. Math. 229 (2012), arXiv:1104.2111: limits in F-categories, where tight morphisms are preserved and loose ones are lax.
