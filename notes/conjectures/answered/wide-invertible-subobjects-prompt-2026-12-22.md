# Which wide sub-objects cut out by invertibility are definable from limits, colimits and the Gray tensor?

## Background

**Ambient.** Work in (∞,ω)-categories, coinductively complete (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504), with the lax Gray tensor ⊗. Dⁿ is the n-globe, I = D¹ the walking arrow with generator e, J the walking invertible arrow, ⊤ the terminal object. ΣY is the suspension. A cell is *invertible* in the coinductive sense. For a cell a : Dⁿ → X (n ≥ 1), the *mixed cell* a ⊗ e is the image of the top cell of Dⁿ ⊗ I along a ⊗ I.

The cartesian product is a localisation of the Gray tensor: κ : A ⊗ B → A × B is the localisation at the images of the mixed generators along all globe maps into A and B (C1′; for B = I these are exactly the cells a ⊗ e, a of dimension ≥ 1).

**Wide sub-objects.** For a set S ⊆ {1, 2, 3, …} of levels, let Y_S ⊆ Y be the sub-(∞,ω)-category with all objects, and, in each dimension n, the n-cells whose faces are in Y_S and which are invertible if n ∈ S (no condition if n ∉ S). A map h : X → Y factors through Y_S, uniquely, iff h sends every cell of X of dimension n ∈ S to an invertible cell. Examples:
- S = {1, 2, …}: the groupoid core Y^≃.
- S = {k, k+1, …}: the *k-core* c_{k−1}Y, the maximal sub-(∞, k−1)-category, right adjoint to the inclusion of (∞, k−1)-categories (k-groupoidal objects).
- S = {1, …, p}: the *p-low core*, all cells of dimension ≤ p invertible, the rest arbitrary.

**The formers.** A construction Y ↦ C(Y) is *definable* if it is a finite term in the object variable Y built from the following, together with a definable map ι_Y : C(Y) → Y. Universal properties are witnessed by maps and invertible higher cells, and every construction is stable under substitution.
1. *Limits* of finite diagrams of objects and maps, with lax, pseudo or strict cone cells chosen per cell of the diagram. This includes commas, the lax cotensors [K, –] (maps X → [K, Z] are maps X ⊗ K → Z) and the pseudo cotensors [K, –]^♮ (maps X → [K, Z]^♮ are maps X × K → Z), and the map j : [K, Z]^♮ → [K, Z] given by precomposition with κ.
2. *Colimits* of finite diagrams.
3. *Gray-closed and cartesian structure:* A ⊗ B, the residuals A\B and B/A (right adjoints to A ⊗ – and – ⊗ A), the product A × B and the cartesian exponentials.
4. *Full sub-objects on points:* for a term c(x) built from a generic point x : ⊤ → L, the full sub-object of L on the points for which c(x) is invertible, k-groupoidal, n-truncated, or a conjunction of these.
5. *Initial algebras* of finite strictly positive signatures, with parameters.
6. *Localisation at an object-indexed family of arrows:* for w : W → [I, E]^♮, the pushout E[w⁻¹] of E ← W × I → W × J. Its maps out are the maps out of E that invert w(p) for every point p of W. (There is no localisation at an arbitrary set of cells: the family must be indexed by an object, through the pseudo cotensor.) Higher-dimensional families likewise, with Dⁿ and the walking invertible n-cell in place of I and J.

## What is known

- **The groupoid core is definable.** Y^≃ ≃ Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮, the pullback of j along the unit η : Y → [I, Y ⊗ I]. *Proof.* j is mono (by C1′, Map(X × I, Z) → Map(X ⊗ I, Z) is the inclusion of the components inverting the mixed cells), so h : X → Y lifts iff h(a) ⊗ e is invertible in Y ⊗ I for every cell a of X of dimension ≥ 1. If b is invertible, b ⊗ e is invertible: by completeness b's globe factors through the collapse Dⁿ → Dⁿ⁻¹. Conversely, the cylinder with both ends collapsed is the suspension (Gepner–Heine, op. cit., §1.4–1.5, up to a duality), and Y ⊗ I → ΣY sends b ⊗ e to Σb, which is invertible iff b is. In strict ω-categories this fails (the strict product makes mixed cells identities).
- **Consequently, localisation at point-indexed families of cells is definable.** For instance, the localisation L_k Y of Y ⊗ I at all a ⊗ e with dim a < k is item 6 with index ⊔_{j<k} [Dʲ, Y]^≃, since a family indexed by a groupoid lands in the pseudo cotensor.
- **The k-core by the same cellwise argument.** c_{k−1}Y is the pullback of η along the pseudo-in-degrees-≥ k cotensor (maps X ⊗ I → Z inverting a ⊗ e for dim a ≥ k). That cotensor is not among the formers. The gap condition of × is all or nothing.
- **A candidate for the k-core.** P_k Y := Y ×_{[I, L_k Y]} L_k Y, with the constant-arrow map on the right. A map h : W → Y lifts, uniquely, iff q(h(a) ⊗ e) is invertible in L_k Y for every cell a of W (q the localisation). So P_k Y = c_{k−1}Y for all Y iff the **reflection statement** holds: *for n ≥ k and a : Dⁿ → Y whose faces of dimension ≥ k are invertible, if q(a ⊗ e) is invertible in L_k Y then a is invertible.* It holds at k = 1 for every (∞,1)-category and for every suspension Σ B; it holds at (Σ B, k) iff it holds at (B, k − 1); and it holds at every level for products of Bⁿ M (M a commutative monoid). At k = 1 for general Y it is open, although the core is definable by the pullback above. A detector of the form Y ⊗ I → ΣY → Z, with Y → Z(s, t) sending objects to equivalences and cells of dimension < k to invertible cells, cannot separate split monomorphisms. A natural test case is the walking adjunction at k = 2: inverting the components and the naturality cells at f and u constrains the cell η ⊗ e through the triangle identities.
- **What cannot work.** No construction that acts on lax transformations of its argument (a comparison C([I, B]) → [I, C(B)] compatible with evaluations and ι) yields a groupoid with a point over each point. The test is the walking 2-cell. Pseudo cotensors, – ⊗ A and –/A are outside this class.

## Questions

1. **(Main.)** For which sets S of levels is Y ↦ Y_S definable from formers 1–6? Either give, for every S (or for every upward-closed S and every S = {1, …, p}), a term with ι and a proof of the universal property, or prove that some Y_S is not definable and identify the invariant of definable constructions that it violates. In particular, decide the reflection statement above for all Y and all k ≥ 2 (which would make P_k the k-core), or give a counterexample, together with whatever other definition of c_{k−1} it leaves.
2. **(Graded pseudo cotensors.)** Equivalently for the k-core, is the cotensor [I, Z]^{(k)} (maps X ⊗ I → Z inverting a ⊗ e for dim a ≥ k), or the localisation of X ⊗ I at those cells, definable for every k? The same question for the cells of dimension ≤ p, which give the p-low core by the same pullback.
3. **(Fallback.)** The k-core at k = 2, or the reflection statement for the walking adjunction at k = 2.

## Why it matters

A language with limits, colimits, the Gray tensor and initial algebras can define the groupoid core, through the gap between the Gray tensor and the cartesian product. Whether it can also cut out the maximal sub-(∞, k−1)-category, or the sub-object with invertible low cells, decides whether these cores, which define what it means for an object to be an (∞, k)-category or to have invertible low-dimensional cells, need a primitive comprehension on cells.

## What would count as a solution

A definable term for each S (or for each upward-closed S and each {1, …, p}) with a proof of its universal property; or a counterexample to the reflection statement with an argument that some Y_S is not definable; or a reference that settles either.

## Literature

Directed type theories that need cores add them as primitives or modalities: Gratzer–Weinberger–Buchholtz, *Directed univalence in simplicial homotopy type theory* (arXiv:2407.09146), use ♭; *A judgmental construction of directed type theory* (arXiv:2510.17494) has a primitive A^♭. Neither treats the k-cores. Campion (arXiv:2311.00205) and Gepner–Heine (arXiv:2510.10504) give the cylinder and suspension calculations used above.
