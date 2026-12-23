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

**The sheet and Rocq both have this coherence.** It is the general case of (coh′) (`spec/kernel-summary.md` §4). That case exists for types A that contain other formers. Δ contracts along the cells k_e to Γ₀, and A[κ] = (F[s] ≡ F[s]) is A₀[ρ] for the pattern Θ = (x : B), A₀ = (x ≡ x), with ρ := F[s]. In Rocq it is the row `via_name` of `coh_rows_with` (`Core/Contract.v`). That row asks for A[κ] = B[ρ] with `is_pattern P b`, and puts no condition on the heads in A. The restriction to multimap heads (`in_patterns`) is only for the plain case (coh). *Correction:* an earlier version of this paragraph read only that case and concluded that the move was unavailable. That was wrong.

So the images exist, with exactly the types that `others` asks for. Each one is the former at the dual index, with a coherence of the case `via_name` before or after it, because a coherence's type is written out in full.

## 3. The plan in Rocq

1. Generalise the map lemmas of `Core/StructuresNatural.v` to maps that reverse dimensions ≥ 1. Then D for (form), (gen) and (lift), with images the formers themselves. **Done for an index with no base:** `Core/StructuresDual.v`, `dual_rows`, machine-checked, for the kernel's rows (`kernel_dual_rows`), with extended carriers among the sources: D sends N ↓ X to X ↓ N. The index with a base (`based`) is built with `comp_ty`, so it meets the same obstacle as item 3.
2. Write (cong) and its transport as rows `via_name` of the kernel's table, and check them in Rocq. **Done:** `Core/FormerAlongEqv.v`. (cong) is one `via_name` coherence, for a former of an object (`cong_ok`) and of a map (`congG_ok`). The transport needs no row of its own: it is the term composed with (cong), or with (cong) whiskered, by coherences of the first form, whose arguments contain F[f], F[f′] and (cong). It is checked for the types F[s] ≡ y (`tr_eqv_ok`), F[s] → y (`tr_arr_ok`) and a cell G[s] ; g ≡ h between maps (`tr_cell_ok`). Each has a test that the untransported type is refused.
3. The images of the lift cell, (unit), (unit-β), (nat) and (nat-β): the former at the dual index, with the inverse coherence (item 1), `mv` along the joining cells (item 2), and the transport of step 2 (item 3). **Checked at an example** (`Core/StructuresDualExamples.v`): the first structure of (P, X, z : P → X, s : X → X). There D is given these images:
   - (form), (gen) and (lift) go to themselves;
   - (nat) and (unit) go to themselves with each component turned back;
   - a lift cell goes to itself turned.

   At z the turned cell has the dual type (`lc2_dual`). At s it does not (`lc3_turned_wrong`): its type has (nat) at the component of z, which D turns twice. Composed with (nat) moved along turn(turn(c)) ≡ c, it has the dual type (`lc3_dual`). That cell, `twice`, is a term of the kernel (`Core/TurnTwice.v`), by induction on c from the β-cell of turn. At this example, item 3 of §2 needs no new rule: (cong) and `twice` are both derived. (nat) and (unit) also check there (`nat_dual`, `unit_dual`). Their images are the former at the dual index with each component turned back, where the ends of each turn are read after the earlier arguments have been turned. That reading is what makes (unit) work: in its arity the component at s has (nat) at the component at z in its type.

   So at this example the recipe is:
   - a former goes to itself at the dual index, with its components turned back;
   - when its result is a cell of type ≡, that cell is turned and then moved, by (cong), along the cells that join each twice-turned component to the original one.

   Left:
   - (unit-β) and (nat-β). (unit-β) is checked at the example (`Core/StructuresDualBeta.v`, `unit_beta_dual`). Its result has (unit) at the lift cells, and the image of the lift cell at s carries its own move, so the move of (unit) is dependent: the cell at s is taken against the component at s transported along the cell at z. That move is one coherence of the second form contracting both cells (`cdep`). After contraction, its type is the pattern c : x ≡ y at a non-dependent move, built from the β-cell of the move of (nat), coherences of the first form, and a non-dependent move of (unit). With the plain inverse throughout, the joining cells are the coherences c ≡ inv(inv(c)). (nat-β) is checked at the example too (`Core/StructuresDualNatBeta.v`, `nat_beta_dual`). Its result has (nat) at the components of the identity, which are (nat-β) cells at smaller indexes, cells between maps (positions 8 and 9 of its arguments differ under D). So its image needs their images first: the one at z is inverted, and the one at s, whose type has (nat) at z, is moved like the lift cell at s. The move of (nat) is then dependent as for (unit-β). Every former whose result is a cell that D reverses has to be inverted and moved, not only given inverted components. The recipe for a former F at an index is therefore:
     - if D does not reverse the result of F: F at the dual index, with its components inverted;
     - if it does: inv(trans(M, F′)), where F′ is F at the dual index over its arity, and M moves F back along its components, joined to their double inverses.

     The joining cell of a component s_e is s_e ≡ inv(D s_e). When s_e is a former whose own image is moved, this is again a move, of that former along its own components. So the general construction is by induction on the depth of the components; the example has depth 1 at the lift cells and at (unit-β), and depth 2 at (nat-β). So each kind of structure former has an image of the dual type at one index of the example.
   - A simpler choice of turn: the plain inverse (X, Y, f g : X → Y, c : f ≡ g) ⊢ g ≡ f is a coherence of the first form, and so is inv(inv(c)) ≡ c (`inv_ok`, `inv_twice_ok`), which turn(turn(c)) ≡ c is not (`turn_twice_not_plain`). With inv in place of turn, a law between composites of inverses and compositions of cells whose variables form a context that contracts fully (no two parallel cells, no cell from a map to itself) is one coherence of the first form at variables, instantiated afterwards. This is checked for inv(inv(c)) ≡ c only. We expect only the moves of the structure formers to need the second form.
   - The images in general, by induction on the operations. Over the 29 rows of (nat), (nat-β), (unit), (unit-β) and the lift cells of first structures checked in `Core/StructuresExamples.v`, the image without a move (the former at the dual index, components inverted, and the whole inverted when its result is a cell between maps) has the dual type exactly at (nat) at its 7 indexes, at (unit) at C := [τ]_X ≡ h_X over ℕ and at C := h_X ≡ [τ]_X over A × B, and at the lift cell at z (`Core/StructuresDualSurvey.v`, `inverted_rows`, `lift_z_row`). At the other 19 it has the wrong type (`unmoved_rows_wrong`), and so do the other move-free candidates of `move_free_wrong` (bare, turned or inverted as a whole; they coincide at many rows). These are (nat-β), (unit-β), the lift cells at s-like operations, and (unit) at C := the type of the lift cell at s. No lift cell at an s-like operation and no β-former occurs in that last row; its index has (nat), whose image differs from (nat) at the dual index. Of the lift cells of last structures, the image without a move works at two of nine (`last_lift_cells`), and (nat-β) at q = 2 at the small frame needs no move (`natb_small_frame`). The lift cells of based structures are not surveyed. So the general construction is a comparison cell D(t) ≡ t′ for each term t, by induction on t: the identity at a variable, a coherence at a coherence, and at a former the move along the comparison cells of its components.
   - The proof of `others` for them.
4. The mirror waits for cells that record their gap (S127).

If they don't check, the duality holds only up to ≡ of types, and the kernel is not closed under D syntactically. That would be a finding about the rows of `Structures.v`, which fix one orientation of each component.
