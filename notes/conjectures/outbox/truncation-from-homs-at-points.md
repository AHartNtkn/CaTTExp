# Do homs between points determine truncation?

## Setting

Write 𝒞 for coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504), with the lax Gray tensor ⊗. Dᵏ is the k-globe and ⊤ the terminal object.

A **model** is a presentable (∞,1)-category 𝒦 with the structure below. 𝒞 is the intended one.

1. **Gray structure.** A biclosed monoidal structure ⊗ on 𝒦 with unit ⊤, and a colimit-preserving monoidal functor 𝒞 → 𝒦 that preserves ⊤. The images of the globes are again written Dᵏ. For objects W, C, a *k-cell of 𝒦(W, C)* is a map W ⊗ Dᵏ → C. For k ≥ 1 it is *invertible* if it factors through W ⊗ Dᵏ → W ⊗ Dᵏ⁻¹, the collapse of the top cell. A *point* of C is a map ⊤ → C, and a *cell of C* is a cell of 𝒦(⊤, C). For points x, y of C, Hom_C(x, y) is the fibre over (x, y) of the lax cotensor [D¹, C] → C × C, where maps W → [D¹, C] are maps W ⊗ D¹ → C.
2. **Groupoids.** C is *k-groupoidal* if every cell of 𝒦(W, C) of dimension ≥ k is invertible, for every W. A *groupoid* is a 1-groupoidal object.
3. **Descent.** p : E → S is a *cocartesian fibration* if 1-cells of S lift to cocartesian 1-cells of E, stably under a parameter W, and the maps on homs are fibrations with the dual lifting property, at every level. Pullback along a cocartesian fibration preserves colimits. Cocartesian fibrations over a colimit S = colim Sᵢ are the same as compatible families of cocartesian fibrations over the Sᵢ, with equivalences as transition maps. Cocartesian fibrations over a lax colimit of a graph of objects are the same as families with arbitrary maps as transitions along the arrows. The same holds for maps between fibrations over S and their higher cells.
4. **Full sub-objects.** For a property φ of points of C that is invariant under equivalence and is one of "a given cell c(x) is invertible", "a given object D(x) is k-groupoidal" or "a given object D(x) is n-truncated" (defined below), with c or D a construction in x, there is a mono Full(C; φ) → C. A map h : W → C factors through it as soon as h ∘ w has φ for every point w of W. Every cell between maps into Full(C; φ), taken in C, lifts.
5. **Wide sub-objects.** For k ≥ 1 and a set S ⊆ {1, …, k − 1} of dimensions there are monos Sub(C; S) → C and Sub(C; S, k) → C.
   - A map h : W → C factors through Sub(C; S) as soon as h sends every j-cell **of W**, j ∈ S, to an invertible cell.
   - It factors through Sub(C; S, k) if, in addition, h sends every cell of 𝒦(X, W) of dimension ≥ k to an invertible one, for every X.
   - The inclusions themselves have these properties.
6. **Mixed cells.** Suppose every cell of P of dimension j with 1 ≤ j < p is invertible, every cell of Q of dimension j with 1 ≤ j < q is invertible, and Z is (p + q)-groupoidal. Then every map P ⊗ Q → Z sends the mixed cells u ⊗ v (u a cell of 𝒦(X, P), v a cell of 𝒦(Y, Q), both of dimension ≥ 1) to invertible cells.

**Truncation.** Let P_m(C) be the object of parallel pairs of (m − 1)-cells of C, the lax cotensor of C by ∂Dᵐ. For n ≥ 0, C is *n-truncated* if it is (n + 1)-groupoidal and the universal pair over P_{n+2}(C) has a filler. Equivalently, for every W, cells of 𝒦(W, C) above dimension n are invertible and any two parallel (n + 1)-cells of 𝒦(W, C) are joined by a cell. In 𝒞 these are the (n, n)-categories.

## Questions

**1 (main).** Let n ≥ 1, and suppose Hom_C(x, y) is (n − 1)-truncated for all points x, y of C. Is C n-truncated, in every model? Give a proof from 1–6, or a model and an object C where it fails. If it fails, give the weakest additional principle that implies it.

A proof should be finitary if possible: it should use the universal properties for finitely many diagrams, and not a colimit indexed by the points of C.

**2 (fallback).** The same question for C = the free object on a finite pasting diagram of dimension n (a finite globular sum of globes of dimension ≤ n). Here descent already computes Hom_C(x, y), for a fixed vertex x and y varying over C.

## What is known

- The statement is true in 𝒞. The homs between points determine the space of maps Dᵏ → C for each k, and hence C.
- For n = 0 the analogous statement is false: D¹ has (−1)-truncated homs.
- **It holds when C is a groupoid.**
  - *Monos are detected on points.* Let T be a groupoid and S → T a mono through which all points factor. Let P be T × D¹ with its arrow inverted over S. Then P is 2-groupoidal and every 1-cell of P is invertible. By 6 with (p, q) = (2, 1), applied to P ⊗ D¹ → ΣP, the generic arrow T × D¹ → P is invertible. So S ≃ T.
  - *Families over groupoids.* Let g : X → Y be a map over a groupoid B that is an equivalence at every point of B. The object of inverse data for g over B exists by 3, and is a mono into B through which every point factors. So g is an equivalence.
  - Apply this over C × C to the fibrewise (n − 1)-truncation of [D¹, C].
- The same argument over the groupoid core of C shows, for every C satisfying the hypothesis, that Hom_C(x, y) is (n − 1)-truncated over U for all maps x, y : U → C with **U a groupoid**. What is missing is the passage from groupoids U to arbitrary W.
- So the statement holds in every model that consists of ω-categories internal to an ∞-topos. There, objects are determined by maps out of U ⊗ Dᵏ with U a groupoid.
- Objects need not be determined by such maps if 5 and 6 are left out. Take pairs of an object of 𝒞 and a class of distinguished arrows, containing the equivalences and closed under composition, with maps that preserve the class. This model does not refute the statement: the class restricts maps W → C but not the cells between them.
- Models that fail to be models: the arrow category of 𝒞 violates 6 (take P = (∅ → D¹), which has no cells of its own). Functors from objects of 𝒞 to spaces violate descent over lax colimits.

## What would count as a solution

A proof of 1 from the listed structure, a countermodel with the verification that 1–6 hold in it, or a reference.
