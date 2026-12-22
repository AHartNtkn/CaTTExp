# Do homs between points determine truncation?

## Setting

Write 𝒞 for coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504), with the lax Gray tensor ⊗. Dᵏ is the k-globe and ⊤ the terminal object.

A **model** is a presentable (∞,1)-category 𝒦 with the structure below. 𝒞 is the intended one.

1. **Gray structure.** A biclosed monoidal structure ⊗ on 𝒦 with unit ⊤, and a colimit-preserving monoidal functor 𝒞 → 𝒦 that preserves ⊤. The images of the globes are again written Dᵏ. For objects W, C, a *k-cell of 𝒦(W, C)* is a map W ⊗ Dᵏ → C. For k ≥ 1 it is *invertible* if it factors through W ⊗ Dᵏ → W ⊗ Dᵏ⁻¹, the collapse of the top cell. A *point* of C is a map ⊤ → C, and a *cell of C* is a cell of 𝒦(⊤, C). For points x, y of C, Hom_C(x, y) is the fibre over (x, y) of the lax cotensor [D¹, C] → C × C, where maps W → [D¹, C] are maps W ⊗ D¹ → C.
2. **Groupoids.** C is *k-groupoidal* if every cell of 𝒦(W, C) of dimension ≥ k is invertible, for every W. A *groupoid* is a 1-groupoidal object.
3. **Descent.** p : E → S is a *cocartesian fibration* if 1-cells of S lift to cocartesian 1-cells of E, stably under a parameter W, and the maps on homs are fibrations with the dual lifting property, at every level. Pullback along a cocartesian fibration preserves colimits. Cocartesian fibrations over a colimit S = colim Sᵢ are the same as compatible families of cocartesian fibrations over the Sᵢ, with equivalences as transition maps. Cocartesian fibrations over a lax colimit of a graph of objects are the same as families with arbitrary maps as transitions along the arrows. The same holds for those maps between fibrations over S that preserve cocartesian cells at every level and are compatible with the transitions up to invertible cells, and likewise for the higher cells between such maps.

   *Free fibrations.* For a point a of C, the lax slice a ↓ C → C is the free cocartesian fibration on a, and C ↓ a → C is the free one of the dual variance. Their fibres over y are Hom_C(a, y) and Hom_C(y, a). This follows from the definition and the lax cotensor, and so does the version for a map q : W → C in place of a. With descent it computes homs out of a, or into a, in a glued object.
4. **Full sub-objects.** For a property φ of points of C that is invariant under equivalence and is one of "a given cell c(x) is invertible", "a given object D(x) is k-groupoidal" or "a given object D(x) is n-truncated" (defined below), with c or D a construction in x, there is a mono Full(C; φ) → C. A map h : W → C factors through it as soon as h ∘ w has φ for every point w of W. Every cell between maps into Full(C; φ), taken in C, lifts. Conversely, every *point* of C that factors through Full(C; φ) has φ. (Nothing is asserted about φ over other objects W → Full(C; φ).)
5. **Wide sub-objects.** For k ≥ 1 and a set S ⊆ {1, …, k − 1} of dimensions there are monos Sub(C; S) → C and Sub(C; S, k) → C.
   - A map h : W → C factors through Sub(C; S) as soon as h sends every j-cell **of W**, j ∈ S, to an invertible cell.
   - It factors through Sub(C; S, k) if, in addition, h sends every cell of 𝒦(X, W) of dimension ≥ k to an invertible one, for every X.
   - The inclusions themselves have these properties.
6. **Mixed cells.** For u : X ⊗ Dⁱ → P and v : Dʲ ⊗ Y → Q with i, j ≥ 1, the *mixed cell* u ⊗ v is X ⊗ Dⁱ ⊗ Dʲ ⊗ Y → P ⊗ Q. A map P ⊗ Q → Z *inverts* it if, for the induced map Dⁱ ⊗ Dʲ → X\(Z/Y), the top cell of Dⁱ ⊗ Dʲ goes to an invertible (i + j)-cell. Here X\(Z/Y) is the two-sided internal hom: maps V → X\(Z/Y) are maps X ⊗ V ⊗ Y → Z.
   - The comparison P ⊗ Q → P × Q is the localisation at the mixed cells: maps P × Q → Z are the maps P ⊗ Q → Z that invert all of them.
   - Let p, q ≥ 1. Suppose every cell of P of dimension j with 1 ≤ j < p is invertible, every cell of Q of dimension j with 1 ≤ j < q is invertible, and Z is (p + q)-groupoidal. Then every map P ⊗ Q → Z inverts all mixed cells.
   - If P or Q is a groupoid, every map P ⊗ Q → Z inverts all mixed cells, for every Z.

**Truncation.** Let P_m(C) be the object of parallel pairs of (m − 1)-cells of C, the lax cotensor of C by ∂Dᵐ. For n ≥ 0, C is *n-truncated* if it is (n + 1)-groupoidal and the universal pair over P_{n+2}(C) has a filler. Equivalently, for every W, cells of 𝒦(W, C) above dimension n are invertible and any two parallel (n + 1)-cells of 𝒦(W, C) are joined by a cell. In 𝒞 these are the (n, n)-categories.

## Questions

**1 (main).** Let n ≥ 1, and suppose Hom_C(x, y) is (n − 1)-truncated for all points x, y of C. Is C n-truncated, in every model? Give a proof from 1–6, or a model and an object C where it fails. If it fails, give the weakest additional principle that implies it.

A proof should be finitary if possible: it should use the universal properties for finitely many diagrams, and not a colimit indexed by the points of C.

**2 (fallback).** The same question for C = the free object on a finite pasting diagram of dimension n (a finite globular sum of globes of dimension ≤ n). Here descent, with the free fibration x ↓ C, already computes Hom_C(x, y), for a fixed vertex x and y varying over C. By the item "Cells of generated objects" below, C is (n + 1)-groupoidal. So the question is only about fillers: is the map [Dⁿ, C] → [∂Dⁿ⁺¹, C], which sends an n-cell to the boundary of its identity, a mono? We have an argument, at the level of a sketch, for dimensions 1 and 2. The first open case is dimension 3, for example C = D³.

## What is known

- The statement is true in 𝒞. The homs between points determine the space of maps Dᵏ → C for each k, and hence C.
- For n = 0 the analogous statement is false: D¹ has (−1)-truncated homs.
- **Cells of generated objects are the expected ones (sketch).** Write ι : 𝒞 → 𝒦 for the functor of item 1. Then ι[Dᵐ, K] ≃ [Dᵐ, ιK] for every K in 𝒞 and every m. So if K is an (∞, n)-category, ιK is (n + 1)-groupoidal. In particular the free object on a pasting diagram of dimension n is (n + 1)-groupoidal in every model.
  - ι preserves finite products. One shows this first for posets, then for D¹ × D¹ by item 6, then for suspensions and colimits.
  - By descent, ι sends the free fibration x ↓ K → K at a vertex to the free fibration x ↓ ιK. The free fibration q ↓ K on a map q : Q → K preserves colimits in q, so the same holds for every q in 𝒞. (Objects of 𝒞 are colimits of globes, not of points, so this step also needs the statement for maps Dᵏ → K. We expect the same descent argument to give it, but have not written it.) For q = 1_K this gives ι[D¹, K] ≃ [D¹, ιK].
  - Iterating gives cubes, and Dᵐ is a retract of a cube.
  - The argument does not apply to ∂Dᵐ, which is not a retract of a cube. The object [∂Dᵐ, ιK] is a pullback. For m = 1 it is a product, and ι preserves it. For m ≥ 2 we do not know. If ι preserves it for every m, Question 2 has a positive answer, since the mono condition is then the image of the same condition in 𝒞.
- **It holds for the free object C on a pasting diagram of dimension 1 or 2 (sketch).** Let x₀, …, x_k be the vertices of C, and let the generating homs between consecutive vertices be linear orders [m].
  - *Slices.* The lax slice C ↓ x_j → C is contravariant over C, with fibres F_i that are finite products of the generating homs, or ∅.
  - *Contravariant families glue maps.* Let X be a finite fibre product over C of such slices. For an object Z let D_Z(X) → C be the object whose maps from W → C are the maps W ×_C X → Z. It is a cocartesian fibration, with fibre Z^{X_i} at x_i. By item 3, maps between the fibres of X and Y that are compatible with the actions of the generating homs, up to invertible cells, give maps D_Z(Y) → D_Z(X), naturally in Z, and hence a map X → Y over C.
  - *A meet.* The orders [m] have binary meets, with projections m ∧ m′ → m and m ∧ m′ → m′ and an invertible diagonal cell m ≅ m ∧ m. These glue to a meet on C ↓ x_j over C. Two parallel cells u, v of dimension ≥ 1 into C ↓ x_j over C are then isomorphic: the two projections compare u ∧ v with u and with v, through the same invertible cells on the common boundary. So Hom_C(x, x_j) is 1-truncated for a generic x : W → C. Descent in the second variable gives the same for a generic pair, and so C is 2-truncated.
  - In dimension 3 the generating homs are 2-dimensional. They have no meets, only their homs do, and we do not see how to glue those.
- **It holds when C is a groupoid (sketch).** The argument uses that D² is 3-groupoidal, which is one of the results above. Call this (D2).
  - *Monos are detected on points.* Let T be a groupoid and S → T a mono through which all points factor. Then S ≃ T, given (D2). Let P be T × D¹ with its arrow inverted over S. Base change along a point t : ⊤ → T is along a cocartesian fibration, because every cell of T is invertible. So it preserves the colimit P. Every 1-cell of P is invertible, because it lies over a point t of T, and there S_t ≃ ⊤ and the fibre of P is ⊤. Let L be T × D² with its 2-cell inverted over S, and Z := Sub(L; ∅, 3), which is 3-groupoidal. By (D2) the maps T × D² → L and S × D¹ → L factor through Z. So the collapse T × (D¹ ⊗ D¹) → T × D² → Z extends to a map P ⊗ D¹ → Z. By 6 with (p, q) = (2, 1) it inverts the mixed cell, so T × D² → L factors through T × D¹. Hence L ≃ T × D¹ over T. Now compare the homs from the target 1-cell to the source 1-cell. In T × D¹ it is T, over T. In L it is S: by the free fibrations of item 3 and descent along the pushouts that define L and P, Hom_L(0, 1) ≃ P and Hom_P(1, 0) ≃ S. So S ≃ T.
  - *Families over groupoids.* Let g : X → Y be a map over a groupoid B that is an equivalence at every point of B. The object of inverse data for g over B exists by 3, and is a mono into B through which every point factors. So g is an equivalence.
  - Apply this over C × C to the fibrewise (n − 1)-truncation of [D¹, C].
- Given (D2), the same argument over the groupoid core of C shows, for every C satisfying the hypothesis, that Hom_C(x, y) is (n − 1)-truncated over U for all maps x, y : U → C with **U a groupoid**. What is missing is the passage from groupoids U to arbitrary W.
- The statement holds in every model that consists of ω-categories internal to an ∞-topos. There, objects are determined by maps out of U ⊗ Dᵏ with U a groupoid.
- In general, objects need not be determined by such maps. Take pairs of an object of 𝒞 and a class of distinguished arrows, containing the equivalences and closed under composition, with maps that preserve the class. This structure appears to satisfy 1, 2, 4, 5 and 6, but it violates 3. Over D² = ΣD¹, the fibres ⊤ and D¹ with the identity action do not glue to a cocartesian fibration, as one sees by restricting along W ⊗ D¹ → D², where W is D¹ with its arrow distinguished. We know no model that satisfies 3 and in which the U ⊗ Dᵏ do not determine objects.
- Models that fail to be models: the arrow category of 𝒞 violates 6 (take P = (∅ → D¹), which has no cells of its own). Functors from objects of 𝒞 to spaces violate descent over lax colimits.

## Why it matters

In a formal language for (∞,ω)-categories whose constructions are given by universal properties, truncation can be a structure on an object: a filler for the universal parallel pair. Such a structure has to be constructed for each object. A hypothesis about homs between points is what one can usually verify, by descent or by an encode–decode argument. If the main question has a positive answer, "n-truncated" can be proved from such computations, for example for free objects on pasting diagrams, with no further axiom. If the answer is negative, one principle about points has to be added, and we want the weakest.

## What would count as a solution

A proof of 1 from the listed structure, a countermodel with the verification that 1–6 hold in it, or a reference.

## Literature

- C. Barwick and C. Schommer-Pries, *On the unicity of the theory of higher categories* (arXiv:1112.0040), characterise (∞,n)-categories by axioms that include generation by cells. Generation is what the models above are not assumed to have, and with it the statement is immediate.
- L. Martini, *Yoneda's lemma for internal higher categories* (arXiv:2103.17141), treats categories internal to an ∞-topos, where equivalences are tested on families over all objects of the topos and not on global points.
- F. Abellán and L. Martini, *(∞,2)-Topoi and descent* (arXiv:2410.02014), is the closest treatment of descent that we know.
- We found no statement of the question itself in a brief search.
