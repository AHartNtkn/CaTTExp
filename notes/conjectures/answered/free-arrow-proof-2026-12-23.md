# Proof notes on the free arrow as input

These notes compare [the proposed rule](free-arrow-2026-12-23.md) and [the sheet](../../../spec/kernel-summary.md) at the level of derivable rules. In §§1–4 remove both (tensor) and the disk part of *Inputs beside the carrier*. Retain the two residuals on lists, ordinary first and last structures, (nat) with its comparison, the planar coherence rule and the rules for ≡. Add the proposed free arrow rule Rⱼ for j ≥ 0. We use no descent, detection of equivalences by cells, product comparison or assumption about the terminal object.

Write Bₖ for the ordinary first object ⟦Dᵏ⟧, ηₖ for its generic globe and I for B₁. We count dimensions **in** the multimap judgment, starting with maps in degree zero. For lists L,R and target Z put

    M       = M(L,R;Z)                           gap after L
    A(X)    = multimaps (L,X,R ▸ Z)
    Sₖ      : A(Bₖ) → Gₖ(M)                     evaluate at ηₖ.

Sₖ exists by planar coherence. The old (shape) asks that Sₖ be an equivalence for every choice of L,R,Z. With both lists empty this is already the ordinary first structure of the globe. Indeed the preservation cells of a morphism are the restriction comparisons, using (nat) to identify transport with postcomposition, as in [sheet §6](../../../spec/kernel-summary.md). We will never curry a directed cell using just the residual rule for maps.

## 1. What an equivalence of data means

For a substitution E from a telescope A to a telescope B, write E : A ≃ B if for each b the list

    a : A,   κ : Path_B(E a,b)

has a centre and contraction. All parameters are left free. Path on a list is a list of ≡ cells. For a new entry y : Y(x) over a prefix x, extend p : Path(x,x′) by move_Y(p,y) ≡ y′. Use the computation cell for moving at reflexivity as the reflexive component. All the lists below have fixed object parameters. These paths, their actions on terms and their groupoid laws are finite applications of [induction on ≡](../../ind-without-marks.md), including its form with later variables.

* A contraction k from a centre z gives the sheet's dependent (unit). Move the given term along k(z)⁻¹ · k(h). At z, cancellation and the computation of moving give (unit-β). Conversely apply (unit) to the path from the lift, extending the reflexive components successively using (unit-β). See [the one-path proof, §1](kernel-assumptions-2026-12-23.md).
* A two-sided homotopy inverse suffices. For clarity write f : A → B, g : B → A, η : gf ≡ id and ε : fg ≡ id, with gf meaning g after f. Replace εᵦ by
  ```
  ε′ᵦ = ε_{fgb}⁻¹ · f(η_{gb}) · εᵦ .
  ```
  Then ε′_{fa} ≡ f(ηₐ) by naturality of ε and η, which is path induction. For (a,p : fa ≡ b) the path from gb to a is g(p)⁻¹ · ηₐ. Its f-image followed by p is ε′ᵦ by naturality of ε′. This is the required second component from (gb,ε′ᵦ) to (a,p). Thus the specified comparisons are included in uniqueness.
* In a square commuting by a path, equivalences on the two total contexts and the two bases induce equivalences on corresponding fibres. Insert the image under the first map and its path to the intermediate value, then contract that based path pair. This also proves closure under composites and passage from entrywise equivalences to a telescope equivalence.

For the relative reading of Rⱼ with j > 0, the boundary is two copies of the preceding globe glued on their common boundary, and restriction sends this to the analogous pair of cylinders. Starting with the empty boundary, the previous bullet proves the equivalence there by induction. The fibre over the given boundary can therefore be taken on either side. On the cylinder side the remaining entries are the two j-cells at 0,1 and the mixed (j+1)-cell over them. This explains why no uniqueness condition on the mixed cell itself is appropriate. It is specified input.

## 2. A globe inside a cylinder

Use the right cylinder Qⱼ = Dʲ ⊗ D¹ **of shapes**. Write Cⱼ(M) for its labellings. There is a substitution

    top : Cⱼ(M) → Gⱼ₊₁(M)

taking the top mixed label with its globular faces, which are generally composites. There is a section up to ≡

    pad : Gⱼ₊₁(M) → Cⱼ(M)                 top(pad x) ≡ x.

Here is a construction that keeps the weak boundaries. Work over the generic globe x in one gap, with objects x⁻₀,x⁺₀ in that hom. For a d-generator a of Dʲ let â be the corresponding (d+1)-generator of x, retaining its sign if d < j.

1. On the end 0 give every vertex the value x⁻₀, on the end 1 give it x⁺₀, and every positive generator the iterated identity there.
2. At a vertex a put â across the interval. For d > 0 substitute the labels already made into the displayed two ends of a ⊗ i. Their strict values are the two d-faces of â in the original order. In fact
   ```
   ∂(a ⊗ i) = (∂a) ⊗ i + (−1)^d (a ⊗ 1 − a ⊗ 0).
   ```
   The end terms disappear in positive degree. On vertices the boundary is 1 minus 0. This gives the assertion down the entire tableau, or directly by the [right cylinder formula, §5.3.1](../../../spec/05-derived-constructions.md#531-cylinders-by-a-formula).
3. Take the **operation** over the subglobe of â at those written ends. Its value is â. At the top this can have a different written type from x. Compare their globes from dimension zero up. After aligning the faces, the two terms have the same value and use the whole corresponding subglobe, so the **coherence** case supplies ≡. This gives top(pad x) ≡ x, with all its face comparisons.

For j = 1 draw the interval vertically. This puts identities on the bottom and top edges and the two arrows of the 2-globe on the left and right. The filler has units in its source and target. It is the operation at these padded ends. Sending it literally to the given 2-cell would be ill typed. The choice of a **right** interval is useful here. Putting the interval on the left gives a minus sign on the suspended differential.

### A compatibility used below

For h : (L,Y,R ▸ Z), let h act by plugging points and cells of Y into its slot. It acts on globe labels, and on the cylinder labels in §2. We need two facts.

* Evaluating a composite on the generic two inputs and evaluating first and then applying h give paths of labellings.
* Applying h to pad(x) gives pad(h x) up to a path of labellings.

Here are details about the use of coherence in these facts. Choose the ends in Qⱼ as ordinary pastings in one hom, with variables the earlier generators. For any such pasting term t, compare applying h to t with doing t on the images. Do this by induction on terms. For a variable use the chosen comparison on its label. For a coherence over a globular pasting P, first work with the generic P and one outer vertex h. Whisker the entries of P. Its boundaries are variables, so this gives the diagram of whiskered entries by the operation case. Compare the two evaluations of the coherence there, first on its faces. After moving along their comparisons the two expressions have the same strict value in that planar tree. Both contain h and the support of the original operation or coherence. SC gives the comparison on this support. Substitute the arguments and use the induction comparisons on them. This constructs the comparison also for a composite end in Qⱼ. At the next generator use it to move the whiskered label to the written ends. Thus the action on labels is a substitution and carries paths by congruence.

For the first fact work over the generic tree with the disk, interval, pairing vertex and outer vertex, and compare at each pair of faces on its own subtree. Both strict values graft the same tree and select the same atom. For the second use the generic subglobe of â and h. On an end use just the vertex and h. The two values there are the same iterated identity, and on the mixed entry they are the same whiskered â. In both arguments work in increasing dimension, moving over the comparisons already constructed. Such face moves can be written as pattern coherences on a disk with new parallel faces and ≡ witnesses, contracting back to the disk. They have identity effect on strict values. Where a path on a list is written with dependent transport instead, path induction identifies these moves at reflexivity by (coh-β). Only **after** the generic comparisons are made do we substitute actual terms, such as the pairing or a lift. This uses neither SC over the non-pasting Qⱼ nor a claim that arbitrary terms of equal strict value are joined.

## 3. Recovering (shape) with side inputs

Use the ordinary first object B(V) for one multimap with list V of sources. Substitution of its generic multimap gives

    A(B(V)) ≃ multimaps (L,V,R ▸ Z).

Curry the outer inputs off both sides by the two residuals on lists. In the resulting common target the statement is the ordinary first property of B(V). Uncurrying implements the stated substitution up to planar associativity. This proof uses only maps and their ≡ paths. At V empty it gives S₀, independently of (prod). See [the check of the list argument](../../reviews/kernel-assumptions-sections-1-2-check-2026-12-23.md#21-shape-at-dimension-0).

**Induction.** S₁ is R₀. Suppose Sⱼ holds for every list and target, j ≥ 1. Put T = B(Bⱼ,I), with generic pairing m. There is an equivalence

    E : A(T) ≃ (L,Bⱼ,I,R ▸ Z) ≃ Gⱼ(M(L,I·R;Z)) ≃ Cⱼ(M).
                 plug m            Sⱼ before I          Rⱼ

Write E⁰ for the same construction with empty side lists, specifying its target as needed. Put B = Bⱼ₊₁. Define two maps by ordinary lifts

    u : B → T       classifies top(E⁰(1_T)) by ordinary freeness of B
    v : T → B       is the E⁰-lift of pad(ηⱼ₊₁) in B.

In particular E⁰(v) ≡ pad(ηⱼ₊₁). For side inputs write u* and v* for plugging these maps into the indicated slot. With S = Sⱼ₊₁ we have

    S(u* g) ≡ top(E g)                         g in A(T)            (a)
    E(v* f) ≡ pad(S f)                         f in A(B)            (b)

For (a), the restriction along u evaluates g on the top globe of the generic cylinder by the comparison of its ordinary lift. The first compatibility in §2 identifies that with the top of E g. For (b), first evaluate v, then apply f. Use the path specifying E⁰(v) and the second compatibility in §2. Thus both identities are paths of **whole globes or cylinders**, respectively. With g = v and no sides, (a) gives u followed by v ≡ 1_B by §2 and ordinary freeness.

An inverse to the actual restriction S is

    x ↦ u* (E⁻¹(pad x)).

Restricting this expression gives top(pad x) ≡ x by (a). Starting with f gives u*(v* f) by (b) and the inverse law of E, hence f by the preceding paragraph and planar associativity. Section 1 recovers the comparison-sensitive (unit) and (unit-β). This finishes the induction.

The use of the retract matters. Merely knowing the free disk represents globes **without** sides does not allow one to curry an arbitrary directed cell past L and R. That would assume the induction conclusion.

## 4. Recovering (tensor) at the canonical map

Take E⁰ of §3 at every j. Put Q = ⟦Qⱼ⟧ and let q be its universal labelling. Define two maps as follows.

    c : Q → T      classifies E⁰(1_T)
    d : T → Q      is the E⁰-lift of q.

The label of c at (a,b) is the pairing applied to a and b by first restricting at a and then at b. Over the generic two vertices under m this is joined to the single total operation at (a,b) by SC, in face order as in §2. Thus c is the sheet's comparison up to ≡. The composite c followed by d classifies E⁰(d) ≡ q, so it is ≡ 1_Q. Evaluating d followed by c gives q acted on by c, hence E⁰(1_T). Uniqueness for E⁰ gives d followed by c ≡ 1_T. Apply (eqv) and move along the comparison with the sheet's map. This proves Inv for (j,1) without an appeal to detection by cells.

Here are details of the passage to all shapes. This is the right-handed version of [the disk induction, §1.2](../../reviews/cells-of-structures-design-check-2026-12-23.md#12-k--1-is-enough), read as in [the addendum](../../reviews/cells-of-structures-check-2026-12-23.md#5-addendum-cells-of-structures-design-check-2026-12-23md-12-k--1-is-enough). It does not exchange the two factors.

* An attachment is a pushout along the free boundary of a globe. Mapping out gives an earlier diagram and a cell with prescribed faces, with the comparisons on the overlap. Substituting an extra object on either side preserves such pushouts by currying **maps**. Equivalently, perform each step with arbitrary outside lists, using §3. All unions below are these pushouts.
* Write P = Bₖ ⊗ Bⱼ. Its boundary is the union of ∂Bₖ ⊗ Bⱼ and Bₖ ⊗ ∂Bⱼ over their intersection. Here ∂B denotes the free boundary. Induct on j simultaneously for every k, starting with j = 0 by the empty-list argument and j = 1 above. By the induction hypothesis P attaches a single (k+j)-cell to this boundary. This relative statement follows by using the canonical comparison on the faces, since its restriction is the corresponding comparison there.
* Tensor the attachment on the **right** by I. Relative to (∂P ⊗ I) ∪ (P ⊗ ∂I), this attaches just the top of the cylinder of that (k+j)-cell, by case (k+j,1). Now send each end P to its own copy of Bₖ, collapsing the Bⱼ factor to the corresponding vertex of the suspension. The collapse uses the constant diagram Bⱼ → B₀, constructed by the ordinary first property. The unit here is B₀. To see the resulting object, Bⱼ ⊗ I with its ends collapsed separately is Bⱼ₊₁. On maps out, the old ends carry chosen comparisons with constant diagrams. Contract these pairs. Each a ⊗ i then gives a shifted generator, with its two ends padded by units as in §2. Replacing those ends by their unpadded versions is invertible by transport, in dimension order. This also identifies the collapsed boundary with ∂Bⱼ₊₁. No strict quotient of terms is used.
* By pasting pushouts the new attachment is precisely over the boundary of Bₖ ⊗ Bⱼ₊₁. Its type is the type of the ordered atom (topₖ,topⱼ₊₁). Indeed before collapsing, both ways to form it have the strict value topₖ ⊗ topⱼ ⊗ i. Compare the bracketings by SC over the generic three factors, then substitute the collapse and the face comparisons. The right cylinder preserves the signs on the shifted faces. This proves the assertion for the canonical attachment at (k,j+1).

Finally glue the disks of a pasting context in the order of their generators. On each intersection the same comparison restricts to the face comparison. For lists, tensor the presentation obtained so far with the next factor. Distributing over the attachments reduces each new pair of generators to the disk calculation. The resulting generators are tuples, in input order, and the generic planar tree compares iterated pairing to the one pairing of the list. Thus the inverse laws glue by the same equivalences of data. Different pure presentations of the boundaries are related by moving over the prefix comparisons, using [relative coherence on the strong Steiner boundaries](../../../spec/05-derived-constructions.md#51-relative-coherence-rc) where needed. For one factor the comparison is the recursor on the universal diagram. The empty product assertion about ⊤ is separate.

## 5. The current sheet proves the proposal

Here use the old assumptions again. With Q,T as in §4 there are equivalences

    Gⱼ(M(L,I·R;Z))
        ≃ (L,Bⱼ,I,R ▸ Z)          (shape) in the gap before I
        ≃ A(T)                    the first property of pairing, with sides
        ≃ A(Q)                    precompose with c, by (tensor)
        ≃ Cⱼ(M)                   diagrams as inputs.

For j = 0 one can simply use (shape) at 1. The last line for j > 0 is [the ordinary derivation with side inputs](../../morphisms-by-contraction.md#7-structures-in-multimaps), using the old (shape). Read the composite on a generic multimap with inputs Bⱼ,I. The lower labels plug in the two generic points, and the mixed label is the total operation of the disk entry and i. Reassociating the two evaluations gives the comparisons in §2. Move over the (shape) comparison at the starting globe to obtain exactly Rⱼ. Section 1 transfers the entire lift and contraction, including (unit-β).

The displayed rules are interderivable. Raw terms retain their original equality test. It also supplies soundness in the intended model given [Theorem S](../../shape-form-metatheory.md#1-theorem-s) and the soundness of the retained rules. In particular, putting the free input before the varying gap is now derived by the same argument with (1,j). It uses the other cylinder and its own orientations.

### The simultaneous lift in S123

The questions at the end of [tensor-as-lift](../../tensor-as-lift.md) have the following answers under its displayed-boundary convention.

* **Sides.** For f : (L,Bₖ₁,…,Bₖₘ,R ▸ Z), use a generic vertex with a separate object variable at each slot. Graft the selected nullary globes only at the middle slots. The leaves are L, the ordered adjacent shapes, R. At a tuple of dimension zero this is a multimap. At a positive tuple the gap is always after L. At each tuple use the subglobes down to that tuple. The substituted ends have the two strict values SC requires precisely by the displayed test. The unreplaced leaves add no shape or sign. Substitute f and the generic labels only afterwards. This also explains why the test would fail with a surviving object between two positive factors.
* **Uniqueness in step 3.** Write U for the universal multimap of T and b for the generic diagram of ⟦Ξ⟧. The first lift gives a path from the restriction of U ; d to b, including the comparison for factoring the multimap through U. Postcompose this path with c, using the compatibility in §2 on each face tree. Append the path from the c-image of b to the restriction of U furnished by the ordinary lift defining c. This gives the exact κ needed to compare U ; d ; c with U over the latter restriction, where U itself has reflexivity. Contract both to the centre. Apply ordinary uniqueness for T and the unitors to conclude d ; c ≡ 1.
* **Back to the simultaneous lift.** The composite of §5 with the whole list in place of the pair gives an equivalence by §4 and ordinary diagrams as inputs. Explicitly curry the outside lists on maps, package the middle list by its first object, precompose with the comparison, and read the diagram with the outside lists restored. Use §3 to restore the sides on cells. On generators this is the preceding restriction, so §1 gives the full contraction and its computation. This supplies the uniqueness part as well as the construction by composition with the inverse.

## 6. Checking and scope

A direct rule can use a finite certificate. Display the directed telescope with the three entries per globe generator, and its restriction substitution over the generic planar pattern. Require the endpoints to be the two evaluations, the mixed entry to be the operation on that generator and the generic arrow, and every boundary to be an ordinary pasting over earlier entries. Check the resulting types literally by substitution and SC on the corresponding face tree. Use compatible face templates throughout, for instance [the formulas in §5.3.1](../../../spec/05-derived-constructions.md#531-cylinders-by-a-formula) with explicit brackets and coherences. Checking only the dimensions would accept wrong boundaries. The checker need never infer a presentation of a variable object. Direction, gap and the whole comparison telescope are explicit. Verify the path components in prefix order, then use the ordinary motive and base checks for (unit). All generic checks precede substitution into the ambient context.

For a smaller implementation change, the translation in §5 keeps the existing closed comparison as an implementation of this universal property. The metatheory cost of making the new form primitive includes checking its behaviour inside signatures, in gluing and in the canonicity algorithm. The derivations here do not constitute that audit.

The [finite check](free-arrow-check-2026-12-23.py) uses the repository's strict tableau evaluator. Run `python3 -B notes/conjectures/answered/free-arrow-check-2026-12-23.py` from the repository root. It compares the projected source and target chains at **every** level of all 3,267 atoms for 0 ≤ j ≤ 32 with the corresponding globe atoms or iterated identities. It also checks the uncollapsed boundary chains of the square and the 3-cell in the examples. This tests the signs and the lower-boundary calculation of §2. The general argument, retyping and contraction remain paper proofs.
