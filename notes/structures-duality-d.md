# The duality D on the rows of Core/Structures.v

*2026-12-23, thread "Encode BREP β on cells and telescopes". Argument level, unchecked. It plans the Rocq statement of D for the structure rows and names the step where a syntactic statement fails.*

D := D_{≥2} reverses every cell of dimension ≥ 2 and keeps objects and maps (`kernel-duality.md` §0). In Rocq, D is the map `dual` of `Core/ContractDuality.v`. Its coherence images are the dual coherences, and every other former needs an image: a term at the dual index whose type is the D-image of the row's result (the hypothesis `others` there).

## 1. What goes through as it stands

On a signature, D keeps carriers and operations and reverses a cell r : u → v to r : v → u, and G : r ⇛ r′ to G : r′ ⇛ r (`kernel-duality.md` §2.1). The checks of `Structures.v` read only the shapes and the ends' classes, so D E is a signature exactly when E is.

For (form), (gen) and (lift), the row at D ix is the D-image of the row at ix, literally:
- (form): the result is ⋆;
- (gen): the result is A[gs], and D(A[gs]) = (D A)[D gs] with D gs the generic structure of D E;
- (lift): the result is U → X_i or X_i → U, which D keeps.

So the image of such a former is the former at the dual index. The proof is the one of `Core/StructuresNatural.v` with `reverse` allowed to be true (`Core/StructuresDual.v`, for an index with no base).

## 2. Where the rows and D disagree

The lift cell, (unit), (unit-β), (nat) and (nat-β) have results or arities with cells of type ≡ between maps (the components h_e). D swaps the ends of each of them: D(a ≡ b) = D b ≡ D a at dimension ≥ 2. The row at the dual index writes the component the other way round. There are three places where the two differ.

1. **Ends of ≡ swapped.** The component (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e goes to S(h) ; τ_e ≡ (S(1) ; σ_e)⟨h⟩. The image of a lift cell can be the inverse coherence of the former at D ix, which is a term. The same holds for the arguments of (nat) at its component positions.
2. **Different coherences of the same type.** D of the whiskering S(h) ◃ r[τ] (`whiskL`) is the dual coherence, over the context with r : g ⇒ f. The row at the dual index writes `whiskL` with its ends exchanged, over the context with r : f ⇒ g. These are two terms of one type with different indexes. They are joined by a cell of type ≡ (contraction), but they are not equal.
3. **Formers inside types.** The type of a lift cell and the arity of (nat) contain a (nat) former p⟨h⟩ applied to the components. D sends it to its own image, whose arguments are the inverted components, and inverses of inverses are not the components themselves. The row at the dual index contains the (nat) former applied to the components directly. Items 1 and 2 are repaired by a term in front. Here the difference is inside a type, so the image of the outer former would need a cell between two applications of one former to arguments that are joined by cells of type ≡. That is the former's naturality in its arguments, along ≡.

So for these formers there is no image with the type that `others` asks for, unless the kernel derives the congruence of item 3:

> **(cong)** For a former F and substitutions s, s′ into its arity that agree up to cells of type ≡ entrywise, there is a cell F[s] ≡ F[s′], and a term t of a type A[F[s]] gives a term of A[F[s′]].

For (nat) itself, F[s] ≡ F[s′] along s ≡ s′ at the morphism positions is (nat) along a cell h ≡ h′, which follows from (nat) (`naturality-along-directed-cells.md`, the invertible case). The transport of t along it is (nat) again, at the type A, when A is covariant in the position. So (cong) holds for the formers that matter here, at argument level. A Rocq proof would use the derived (nat) along ≡.

## 3. The plan in Rocq

1. Generalise the map lemmas of `Core/StructuresNatural.v` to maps that reverse dimensions ≥ 1. Then D for (form), (gen) and (lift), with images the formers themselves. **Done for an index with no base:** `Core/StructuresDual.v`, `dual_rows`, machine-checked. The index with a base (`based`) is built with `comp_ty`, so it meets the same obstacle as item 3.
2. Derive (nat) along a cell h ≡ h′ of morphisms in Rocq, as a term built from (nat) and (nat-β) (with the comparison of 1_σ). Then the transport of item 3.
3. The images of the lift cell, (unit), (unit-β), (nat) and (nat-β): the former at the dual index, with the inverse coherence (item 1), `mv` along the joining cells (item 2), and the transport of step 2 (item 3).
4. The mirror waits for cells that record their gap (S127).

If step 2 fails, the duality holds only up to ≡ of types, and the kernel is not closed under D syntactically. That would be a finding about the rows of `Structures.v`, which fix one orientation of each component.
