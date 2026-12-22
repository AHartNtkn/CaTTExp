# The cells of Fib(S) and Desc^μ are the cells of the straightening theorems

*2026-12-22, ledger S59(a), E11; gap G6 of `kernel-coverage.md`. By "Verify the repaired inner interchange proof". In-house, argument level. **Checked 2026-12-22** (`reviews/desc-cell-match-check-2026-12-22.md`): correct with precisions D1–D4, applied below; the check also covers (I1) above degree one, with precisions V1–V4. It proves the "cell-match assumption" of spec §9.2 and `marks-soundness.md` §11.2, relative to the inputs listed in §1.*

## 0. Statement

(DESC_{k+1}), (DESC-cc) and the `inv` lifts at R_μ were sound under one assumption: that the kernel's componentwise k-cells of Fib(S) and of Desc^μ(Γ; γ) are the cells of the mapping objects in the cited theorems. This note proves what the rules need, directly for the kernel's cells.

**Notation.** S := colim^μ_Γ γ. E, E′ are cocartesian fibrations over S. K is any object; the rules use K = Dᵏ and K = ∂Dᵏ. For a base A and fibrations X, Y over A:
- a *K-cell* X ⇝ Y over A is a map X ⊗ K → Y whose composite to A is X ⊗ K → X → A;
- it is *cc* if its restriction to each vertex of K preserves distinguished cells, and its mixed cell at every distinguished n-cell of X and every m-cell of K (n, m > 0) is invertible. This is the spec's mark `cc`, read at every level, with its faces;
- Map_A(X ⊗ K, Y) is the space of K-cells, and Map^cc_A(X ⊗ K, Y) the subspace of cc ones. The subspace is a union of components.

For a variable v of Γ with 0-source x and 0-target y, W_v := B_v ×_{γ(x)} E_x, and E_v : W_v → E_y is the datum over γ(v) : B_v → γ(y).

**A K-cell of descent data** θ : R_μE ⇝ R_μE′ has a K-cell θ_x : E_x ⇝ E′_x over γ(x) for each object x of Γ, and for each v an *invertible comparison*

    θ_v :  E′_v ∘ (π_v*θ_x)  ≅  θ_y ∘ (E_v ⊗ K)     as K-cells W_v ⇝ γ(v)*E′_y over B_v,

which restricts over ∂B_v to the comparison assembled from the lower variables. It is *cocartesian* if every θ_x is cc. Write Desc^cc_μ(K) for the space of these.

> **Theorem.**
> 1. *(Any μ, cocartesian cells.)* Restriction is an equivalence Map^cc_S(E ⊗ K, E′) ≃ Desc^cc_μ(K), natural in K.
> 2. *(μ marks every positive-dimensional variable, all cells.)* The same holds without cc on both sides.

Naturality in K at ∂Dᵏ → Dᵏ gives the statement for cells with a prescribed boundary, which is (DESC_{k+1}): u, u′ and θ are a point of the target over a point at ∂Dᵏ, and v is the unique lift.

## 1. Inputs

- **(I1)** *The vertical cotensor.* For a fibration Y over A let V_K Y := A ×_{[K, A]} [K, Y], where [K, –] is right adjoint to – ⊗ K. It is a fibration over A of the same variance. A positive cell of it is distinguished iff its values at the vertices of K are, and its mixed cells with positive cells of K are invertible. It commutes with base change. (Answered lax straightening, `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`, first round, Response 2, (5).) The induction above degree one is checked in `reviews/desc-cell-match-check-2026-12-22.md` §1. Three points it adds:
  - (V1) The connecting factor of the hom formula may have the other handedness. The induction is then run over both handednesses at once, and it closes either way.
  - (V2) Whiskering a cell θ of the hom by a square (p, q, e) pastes its mixed cell with an interchange that comes from a cartesian product under composition. That interchange is invertible, so the mixed cell stays invertible, with no hypothesis on e.
  - (V3) So the three inputs of the recursive criterion are there: lifts of 1-cells, homs that are fibrations of the opposite variance, and whiskering by 1-cells.
- **(I2)** *Arrow and product tests.* A map A ⊗ T → Z factors through A × T iff all its positive-positive mixed cells are invertible, and then uniquely. An arrow of a lax mapping object is invertible iff its values at vertices and its mixed cells are. (Same file, round 2, Response 2, §2.)
- **(I3)** *Descent for one map, on spaces.* For fibrations E, F over S, the space of preserving maps E → F over S is the space of families of preserving maps r_x : E_x → F_x, with for each v a path F_v ∘ π_v*r_x ≃ r_y ∘ E_v in the space of **all** maps W_v → γ(v)*F_y over B_v, compatible over ∂B_v. (Straightening on objects and maps, and the representing property of S. This is round 2, Response 2, (6)–(7) at K = ⊤. It uses only Loubaton's Theorem 4.1.4.2 and the pieces of `desc-by-construction.md` §1, step 1.)
- **(I4)** (DESC-univ), and that – ⊗ K preserves colimits.

(I3) has K = ⊤. So no enrichment has to be compared with the kernel's cells, and that comparison was the content of the assumption.

## 2. Two lemmas

**Lemma 1 (a comparison marked `inv` is a path).** Let M be the lax mapping object of maps W_v → γ(v)*E′_y over B_v, so its K-points are K-cells. Let a, b be two K-points. A cell from a to b in the kernel's sense is a map c : K ⊗ I → M (or I ⊗ K → M) with ends a, b. If c is `inv`, with all its faces, then c is a path from a to b in Map(K, M), and every path arises from an essentially unique such c.

*Proof.* The hypothesis says that c is invertible at each vertex of K and that its mixed cells with positive cells of K are invertible. By the product test c factors through K × I. At each vertex the arrow is invertible, so c factors through K × Ĩ, with Ĩ ≃ ⊤ the inverted interval. Both factorisations are unique up to contractible choice. Conversely a path gives such a c. The argument does not depend on the order of the tensor. ∎

- The faces of θ_v are the comparisons of the faces of θ, which are `inv` too. So the hypothesis is what the spec asks: "θ's comparison cells are `inv`, at every dimension".
- A cell of M that is `inv` is invertible as a cell between **maps out of W_v**. It includes its components at every cell of W_v. This is the whole comparison that round 2 §5 shows to be necessary, and not a test at points.

**Lemma 2 (transport of the cotensor).** Let Y be a fibration over A ⊗ I, with ends Y₀, Y₁ over A and transport h : Y₀ → Y₁ over A, which is any map. Then the transport of V_K Y is V_K h : V_K Y₀ → V_K Y₁.

*Proof.* (Round 2, Response 2, §4, written for the kernel's data.) Let λ : Y₀ ⊗ I → Y be the distinguished family with start the inclusion and end h ((FIB-tr)). Every cell λ(y, i), with i the generator of I, is distinguished. Put P := V_K Y₀, with evaluation ev : P ⊗ K → Y₀.
1. Consider λ ∘ (ev ⊗ I) : P ⊗ K ⊗ I → Y. Its cell at (p, κ, i), with κ a positive cell of K, is λ at the cell ev(p, κ), so it is distinguished. It lies over a degenerate cell, because ev is constant in K over A. A distinguished cell over a degenerate one is invertible.
2. Curry P out, to get a map K ⊗ I → [P, Y]_ℓ into the lax mapping object. By the arrow test, a cell of [P, Y]_ℓ is invertible iff its values at the vertices of P and its mixed cells with positive cells of P are. For the mixed cell of κ and i these are the cells at (p, κ, i), for all p, which step 1 supplies. So the product test applies in [P, Y]_ℓ, and the map factors through P ⊗ (K × I). Precompose with I ⊗ K → K × I and curry K. The result is a map λ′ : P ⊗ I → V_K Y over A ⊗ I that starts at the inclusion.
3. λ′ is distinguished, by (I1). At a vertex of K it is λ. Its mixed cell with a positive κ is invertible, since it comes from K × I.
4. Distinguished families with one start agree, by (tr-cc). So the end of λ′ is the transport of V_K Y, and that end is V_K h. ∎

## 3. Proof of the Theorem

**Part 1.**
1. By (I1) and the adjunction, a K-cell X ⇝ Y over A is a map X → V_K Y over A, and it is cc iff that map preserves distinguished cells. So Map^cc_A(X ⊗ K, Y) = Map^pres_A(X, V_K Y), for every A.
2. Take A = S and apply (I3) to the fibration F := V_K E′. This turns Map^cc_S(E ⊗ K, E′) into families (r_x, paths), where r_x : E_x → F_x is a preserving map.
3. *The pieces.* F_x = V_K(E′_x) by base change, so r_x is a cc K-cell θ_x, by step 1 at A = γ(x).
4. *The comparison at v.* F_v is the transport of F along the cocone cell ι_v : B_v ⊗ I → S. By Lemma 2 it is V_K(E′_v). So the path of (I3) is a path

       V_K(E′_v) ∘ π_v*r_x  ≃  r_y ∘ E_v     in the space of all maps W_v → V_K(γ(v)*E′_y) over B_v.

   Uncurry K. It is a path between the K-cells E′_v ∘ π_v*θ_x and θ_y ∘ (E_v ⊗ K). By Lemma 1 it is an invertible comparison θ_v.
5. *Boundaries.* The compatibility over ∂B_v in (I3) is the same condition for ∂B_v → B_v. V_K commutes with this base change, and Lemma 1 is natural in W_v. So it is the kernel's single boundary condition.
6. *Marked v.* A fibration over the localisation at the transversal cell is a fibration over the piece with an extra property, and maps between two such are maps over the piece. So a marked variable adds no datum and no condition here. The spec's requirement that θ's component at κ_v is `inv` holds, because θ_v is invertible as a whole.
7. Every step is natural in K. ∎

**Part 2.** Let μ be full. Then S is the pseudo colimit, whose cocone cells are invertible. By (DESC-univ) E is the pseudo colimit of the E_x along the W_v, and E ⊗ K is the colimit of the E_x ⊗ K along the W_v ⊗ K. So a map E ⊗ K → E′ over S is a family of maps E_x ⊗ K → E′ over S, which are K-cells θ_x : E_x ⇝ E′_x by the pullback property, with a path over each W_v ⊗ K relative to the boundary ∂B_v. The two restrictions to W_v ⊗ K go through ι_x π_v and ι_y γ(v). Transport along the invertible cell ι_v identifies E′_v with the comparison of the two pullbacks of E′. So the path is one between E′_v ∘ π_v*θ_x and θ_y ∘ (E_v ⊗ K). Apply Lemma 1. ∎

## 4. Consequences

- **(DESC_{k+1})** is sound: at a full μ for all cells, by Part 2, and at a partial μ for cocartesian θ, by Part 1. *The kernel's cells of Fib(S)* are by definition the cc cells over S (spec §9.2, finite form), so Part 1 needs no separate match on that side. The components on the lift data are mates, hence determined by the total-space cell.
- **(DESC-cc).** Let θ be cocartesian with filler v. At a partial μ, v is chosen by Part 1, so it is cc. At a full μ, Part 1 gives a cc cell v′ with R_μ v′ ≅ θ, and Part 2 says that fillers are unique, so v ≅ v′ is cc.
- **(LIFT-inv) at R_μ.** Restriction is an equivalence of (∞,ω)-categories onto the cocartesian cells of Desc^μ, since the theorem holds for every K. So it reflects invertibility. The premise is invertibility in Desc^μ, so this also uses that the inverse of a cocartesian cell is cocartesian. That holds because the mixed cells of a composite are pastings of the mixed cells with invertible interchanges (V2), and those of an identity are identities, so two-out-of-three applies. This is the clause of `marks-soundness.md` §11.2 (i), with nothing assumed.
- **A reading to state in the spec.** At a partial μ, "θ is cocartesian" must include its faces: u and u′ are cc cells when k ≥ 1. The finite form of Fib(S) says this, since its k-cells carry `cc`. The parenthesis in (DESC_{k+1}), "equivalently u, u′ are k-cells over S between the total-space maps", is right only at a full μ.

## 5. Scope

- *Models.* The proof is in C. (I3) rests on Loubaton's theorem, which is stated there. The answers that give (I1) and (I2) say only "the complete (∞,ω) model". All invertibility tests are read in E′. When E′ is coinductively complete, inductive and coinductive invertibility agree in it, so a result stated in either model gives the other by the next sentence. For the coinductively complete model D: tensors in D are the completions of those in C, and E′ is complete, so K-cells into E′ are the same in both. The base changes from colim_C to colim_D by `kernel-soundness.md` §22.2, as checked in `reviews/kernel-soundness-desc-gluing-2026-12-22.md` §1.
- *Tower evidence.* Lemma 1 reads `inv` as invertible. In D this always holds. In C it holds for the kernel without the tower sources (`kernel-soundness.md` §46.2).
- *Gluing.* Row 37 uses DESC in C for the displayed part, so it uses this theorem there.

## 6. What the check looked at hardest

All three points hold (`reviews/desc-cell-match-check-2026-12-22.md` §§1–2).
1. Lemma 2, step 1, at every p: P ⊗ K → Y₀ → A is constant in K, so the cell at (p, κ, i) with κ positive lies over an identity cell of A ⊗ I.
2. (I3): the path is in the space of all maps, which is what E_v needs.
3. (I1) in degree ≥ 2.
