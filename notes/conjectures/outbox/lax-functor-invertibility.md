# Detecting invertible cells of lax functor (∞,ω)-categories by their Gray atoms

## Setting and notation

Work in Cat_(∞,ω), the ∞-category of (∞,ω)-categories, with *coinductive* equivalences: a k-cell is invertible if it has an inverse up to invertible (k+1)-cells, coinductively. Equivalently, work in the coinductively complete (hypercomplete) theory.

Let ⊗ be Campion's Gray tensor product on Cat_(∞,ω) (arXiv 2311.00205, Theorem A). It is the unique biclosed monoidal structure for which the inclusion of Gray cubes is strong monoidal. Restricted to strongly loop-free Steiner complexes, it is the Steiner tensor (Cor. 3.5). Orientation: in D¹ ⊗ D¹ the 2-cell's source traverses the second factor first. This agrees with Ara–Maltsiniotis and with Gepner–Heine's ⊠ (arXiv 2510.10504, §2.8). Write Fun^lax(X, −) for the right adjoint of X ⊗ (−) and Fun^oplax(X, −) for the right adjoint of (−) ⊗ X. A map W → Fun^lax(X, Z) is the same as a map X ⊗ W → Z.

Dⁿ is the n-globe, with top cell τₙ. ℰⁿ is the walking coinductive n-equivalence: Dⁿ with τₙ freely made invertible. Equivalently, it is the pushout of Dⁿ along the inclusion of the forward cell into the free walking equivalence (Fujii–Hoshino–Maehara, arXiv 2511.09849, and Ozornova–Rovelli–Walde, arXiv 2603.11005, Def. 5.14). Let u : Dⁿ → ℰⁿ be the inclusion.

For an (∞,ω)-category X, call the *atoms over τₙ* the cells x ⊗ τₙ of X ⊗ Dⁿ, for x ranging over all cells of X (all dimensions, objects included). When X is a Steiner complex, these are generators of the Steiner tensor.

## What is known

1. **Invertible input gives invertible atoms.** X ⊗ u : X ⊗ Dⁿ → X ⊗ ℰⁿ sends every atom x ⊗ τₙ with dim x ≥ 1 to an invertible cell. The objects' atoms x ⊗ τₙ (x an object) are sent to invertible cells too, since they are images of τₙ. (In the Steiner case: tensoring a collapse with the other factor sends the total atom to an identity on the smaller box.)
2. **The 2-categorical case.** In strict 2-categories, an equivalence in the 2-category of lax transformations has invertible components and invertible naturality cells, and conversely. For X = D¹ and n = 1 in Cat_(∞,ω), the same holds: a lax transformation whose component and naturality cell are invertible is invertible in Fun^lax.
3. **Recursive (boundary-inclusive) version.** An r-cell of Fun^lax(B, C) is "strong" (factors through the cartesian product) iff its adjunct inverts **all** mixed cells, including those on boundary faces. Inverting the mixed cells over the top cell alone does not suffice for strongness. Counterexample: B = D¹, C = D³, a modification between two strong transformations that is not strong.
4. **Strict case.** The folk model structure on strict ω-categories is monoidal for the Gray tensor (Ara–Lucas, arXiv 1909.13564).
5. **(∞,2) case.** Gagna–Harpaz–Lanari and Haugseng (arXiv 2002.01037) treat lax transformations of (∞,2)-categories.

## Questions

**Q1 (main).** For every (∞,ω)-category X and every n ≥ 1, is X ⊗ u : X ⊗ Dⁿ → X ⊗ ℰⁿ the localization of X ⊗ Dⁿ at the set of atoms {x ⊗ τₙ : x a cell of X}? That is, for every Z, is restriction along X ⊗ u an equivalence from Map(X ⊗ ℰⁿ, Z) onto the union of components of Map(X ⊗ Dⁿ, Z) consisting of maps that send every atom to an invertible cell? Equivalently: is an n-cell σ of Fun^lax(X, Z) invertible iff its adjunct X ⊗ Dⁿ → Z inverts every atom x ⊗ τₙ? If the answer is no, give a counterexample, and the smallest set of cells whose inversion does give X ⊗ ℰⁿ.

**Q2.** The same for the other variable: is u ⊗ X : Dⁿ ⊗ X → ℰⁿ ⊗ X the localization at {τₙ ⊗ x}? Equivalently, is invertibility in Fun^oplax(X, Z) detected by the atoms?

**Q3 (fallback, only if Q1 is out of reach in general).** Q1 for X a strongly loop-free Steiner complex (for instance a globe Dᵐ or a Gray product of globes), where the atoms are generators.

A proof, a counterexample, or a published reference settles a question.
