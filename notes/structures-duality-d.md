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

(cong) is (nat) along a cell of type ≡, which follows from moving along ≡ (`open-issues.md` S111, first sentence; the open part of S111 is about directed cells only). In the kernel, the move is one coherence of the contraction rule:
- Its context is the arity of F, extended by s′ and by cells k_e : s_e ≡ s′_e at the positions where s and s′ differ.
- Its type is F[s] ≡ F[s′].
- Contracting each pair (s′_e, k_e) leaves F[s] ≡ F[s], whose two sides are equal. So the rule's test on what is left after contraction (`accept` in `Core/ContractNatural.v`) has to admit this pattern, a former with extra heads on both sides.

The transport of a term of A[F[s]] to A[F[s′]] is the same kind of coherence, at the type A.

**In the Rocq kernel this coherence is not available.** `Core/Kernel.v` gives the coherence rule `in_patterns := tree_extra as_multimap`, and `extra_with` (`Core/PlanarRule.v`) admits only multimap heads. A structure former such as (nat) cannot appear in the type of a coherence. So with the present table, the lift cell, (unit), (unit-β), (nat) and (nat-β) have no D-image of the type that `others` asks for by this route. The argument-level "it follows" of S111 needs a derivation of (cong) at structure formers. There are two ways to get one.

| | (a) Structure heads in patterns | (b) Rows that do not fix an orientation |
|---|---|---|
| Change | `in_patterns` also admits the structure heads, with the contraction test on what is left | Each ≡-component of (nat), the lift cell and (unit) is an entry of either orientation, read from the index, as `rel d` does for the entries of a signature |
| D on the rows | By the contraction coherence above | Literally: the row at the dual index has the swapped orientation, so D of a row is the row at D ix, as for (form), (gen), (lift) |
| Cost | An addition to the coherence rule. By standard 14 it has to give a wanted result. It would give (cong) for every former, not only the case here | Twice as many component shapes in `Structures.v`. Item 2 (two different coherences of the same type) remains and needs the same treatment for `whiskL` |
| Rule 14 | Burden of proof is on the addition | Questions the earlier choice that fixed one orientation, which is what rule 14 asks first |

Option (b) comes first by rule 14, because the obstacle comes from a choice made in the rows. Next step: check whether item 2 disappears as well when `whiskL` is read with its orientation from the index (`whiskL3` already takes d1, d2).

## 3. The plan in Rocq

1. Generalise the map lemmas of `Core/StructuresNatural.v` to maps that reverse dimensions ≥ 1. Then D for (form), (gen) and (lift), with images the formers themselves. **Done for an index with no base:** `Core/StructuresDual.v`, `dual_rows`, machine-checked. The index with a base (`based`) is built with `comp_ty`, so it meets the same obstacle as item 3.
2. Try (b): give the ≡-components of the rows an orientation read from the index, and check whether D of each row is then the row at D ix. Otherwise take (a).
3. The images of the lift cell, (unit), (unit-β), (nat) and (nat-β): the former at the dual index, with the inverse coherence (item 1), `mv` along the joining cells (item 2), and the transport of step 2 (item 3).
4. The mirror waits for cells that record their gap (S127).

Without (a) or (b), the duality holds only up to ≡ of types, and the kernel is not closed under D syntactically. That would be a finding about the rows of `Structures.v`, which fix one orientation of each component.
