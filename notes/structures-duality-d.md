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
   - (unit-β) and (nat-β). Their results have the (unit) or (nat) former at lift cells, and the image of the lift cell at s is not a turned cell, because it carries its own move. The cell that joins the component back is then expected to be dependent: its type depends on the earlier component's move, so one (cong) along several cells has to contract them in order. This is not checked yet.
   - A simpler choice of turn: the plain inverse (X, Y, f g : X → Y, c : f ≡ g) ⊢ g ≡ f is a coherence of the first form, and so is inv(inv(c)) ≡ c (`inv_ok`, `inv_twice_ok`), which turn(turn(c)) ≡ c is not (`turn_twice_not_plain`). With inv in place of turn, a law between composites of inverses and compositions of cells whose variables form a context that contracts fully (no two parallel cells, no cell from a map to itself) is one coherence of the first form at variables, instantiated afterwards. This is checked for inv(inv(c)) ≡ c only. We expect only the moves of the structure formers to need the second form. So the plan for (unit-β), not checked yet, is a move along the components at z and s at once: by the second form, with the cell at s taken against the component at s transported along the cell at z, and after contraction a pattern c : x ≡ y whose argument is the move along the remaining cell between a6 and its transport along refl, which is a non-dependent move.
   - The images in general, by induction on the operations.
   - The proof of `others` for them.
4. The mirror waits for cells that record their gap (S127).

If they don't check, the duality holds only up to ≡ of types, and the kernel is not closed under D syntactically. That would be a finding about the rows of `Structures.v`, which fix one orientation of each component.
