# Tannaka reconstruction

*2026-12-23, ledger S125 item H, row E22. Thread "Check the strict inner interchange proof". Argument level, by hand. **Read, and it holds** (`reviews/tannaka-reconstruction-check-2026-12-23.md`). The proof below is the reader's, from §4 there, and I have read it (§4). No new rule.*

## 0. Outcome

k is a field in which every element is 0 or invertible (T-3), Vec the category of finite dimensional vector spaces over k, M an abelian k-linear category (its homs are sets) and ω : M → Vec an exact faithful k-linear functor.

> **Theorem 1.** There is a coalgebra L such that ω factors through an equivalence M ≃ Comod(L), the finite dimensional comodules of L. For every vector space W, linear maps L → W are the natural maps ω → ω ⊗ W. So L is the coend of ω\* ⊗ ω.

> **Corollary 2.** If M is symmetric monoidal and ω a symmetric monoidal functor, L is a commutative bialgebra and the equivalence is monoidal. If M has duals, L is a Hopf algebra. So M is the category of representations of the affine group Spec L.

*No excluded middle is needed.* The only hypothesis of this kind is on k: every element is 0 or invertible, so that matrices have a rank.

*No universe is used:* M is a given object, and L is a first structure made from it. Vec is the category with objects ℕ and matrices as homs, by Theorem 6 of `literature-rows-written-out.md` (T-2. The classifier of the sets kⁿ has all functions as arrows).

*Literature.* The theorem is classical (Saavedra Rivano; Deligne and Milne, [*Tannakian categories*](https://www.jmilne.org/math/xnotes/tc.pdf); Joyal and Street). The finite parts of §1 are those of Nori's construction for a representation of a diagram.

## 1. Finitely many objects and arrows at a time

**Finite parts.** A *finite part* D of M is a finite list of objects X₁, …, X_m and a finite list of arrows f : X_a → X_b between them. Put
```
A_D  :=  { (aᵢ) ∈ ∏ End(ω Xᵢ)  :  a_b ∘ ω f = ω f ∘ a_a   for each f in D }
P_D  :=  the kernel in M of    ⊕ᵢ ω(Xᵢ)* ⊗ Xᵢ  →  ⊕_f ω(X_a)* ⊗ X_b,     (aᵢ) ↦ a_b ∘ f − f ∘ a_a
```
Both components of the last map are maps of M: (ω f)\* ⊗ 1 and 1 ⊗ f. As ω is exact, ω(P_D) = A_D. This is an algebra, of finite dimension, with no condition on M. P_D is one kernel, and nothing is intersected.

> **Lemma 3.**
> 1. For b in A_D, multiplication by b on the right is ω of a map P_D → P_D.
> 2. For v in ω(Xᵢ) there is a map ev_v : P_D → Xᵢ with ω(ev_v)(a) = aᵢ v.
> 3. A subspace Γ of ω(Xᵢ) that is stable under A_D is ω(G) for a subobject G of Xᵢ.

*Proof.* 1. It is the restriction of ⊕ bᵢ\* ⊗ 1, which keeps P_D: after ω it keeps A_D, and ω is faithful and exact. 2. Project to ω(Xᵢ)\* ⊗ Xᵢ and evaluate at v. 3. Let v₁, …, v_r be a basis of Γ, and G the image of ⊕ ev_{v_j} : P_D^r → Xᵢ. Then ω(G) = Σ A_D v_j = Γ, as 1 is in A_D. ∎

## 2. The coalgebra and the theorem

Let L be the first structure of a vector space (a set) with elements [X, φ, x], for X in Core(M), φ in ω(X)\*, x in ω(X), bilinear in (φ, x), with the relations [X, φ ∘ ω f, x] ≡ [Y, φ, ω f (x)] for f : X → Y. So, by definition, *linear maps L → W are the natural maps ω → ω ⊗ W.* The coproduct is the map that belongs to ω → ω ⊗ L → ω ⊗ L ⊗ L, and the counit belongs to ω → ω ⊗ k.

For a finite part D, A_D\* is the vector space with the same generators and relations, taken only from the X and f in D. This is the dual of the definition of A_D. There are maps A_D\* → L, and A_D\* → A_{D′}\* for D ⊂ D′, and they are maps of coalgebras.

> **(Fin)** Every element of L merely comes from some A_D\*. If an element of A_D\* goes to 0 in L, it merely goes to 0 in A_{D′}\* for some D′ ⊃ D. The same holds for L ⊗ L with A_D\* ⊗ A_D\*, and for V ⊗ L and V ⊗ L ⊗ L with V of finite dimension.

*Proof.* L is the quotient of the free vector space by the subspace spanned by the relations. An element is a finite sum, and it lies in a span iff it merely is a finite combination. Only finitely many objects and arrows occur in it. Two generators may also be identified by a cell X ≅ X′ of Core(M). That is an arrow of M, and it is put into D′ with the others. L ⊗ L is presented in the same way, by the relations of L in either factor. So a finite combination of them for L ⊗ L is one for A_{D′}\* ⊗ A_{D′}\*, with a larger D′. The same with V. ∎

> **Theorem 1, restated.** ω factors through an equivalence M ≃ Comod(L).

*Proof.* The natural map ω(X) → ω(X) ⊗ L makes ω(X) a comodule, and maps of M are maps of comodules. If X is in D, this coaction comes from the action of A_D on ω(X).
- *Fully faithful.* ω is faithful. Let g : ω(Z) → ω(Z′) be a map of comodules. This is a finite number of equations in L. Let D contain Z, Z′ and S := Z ⊕ Z′ with the inclusions and projections. By (Fin) make D larger, so that the equations hold in A_D\*. So g commutes with A_D. A_D acts on ω(S) = ω(Z) ⊕ ω(Z′) in each summand, because of the inclusions. So the graph Γ of g is stable, and Γ = ω(G) with G ⊂ S, by Lemma 3. The projection G → Z is an isomorphism, since it is one after ω. So g is ω of Z ≅ G → Z′.
- *Every comodule occurs.* Let ρ : V → V ⊗ L be a comodule with V of finite dimension. By (Fin) ρ comes from a map V → V ⊗ A_D\*, and after making D larger, coassociativity and the counit law hold there. So V is an A_D-module. Let Z be the cokernel in M of the two maps P_D ⊗ A_D ⊗ V ⇉ P_D ⊗ V, by the right action (Lemma 3, 1) and the action on V. Then ω(Z) = A_D ⊗_{A_D} V = V. The coaction of ω(Z) is natural. On ω(P_D), which lies in ⊕ ω(Xᵢ)\* ⊗ ω(Xᵢ), it is multiplication on the left. So on V it is ρ. ∎

*What is used.* Kernels, cokernels, sums and images in M; that ω is exact and faithful; bases of finite dimensional spaces; finite combinations. All existence statements are "merely", and what is shown is a property: that a map of sets is onto, and that an object is merely hit. There are no filtered colimits.

*Proof of Corollary 2.* From the generators, maps L ⊗ L → W are the natural maps ω(x) ⊗ ω(y) → ω(x) ⊗ ω(y) ⊗ W in two variables. The natural map ω → ω ⊗ L at x ⊗ y is one with W = L. It gives the product L ⊗ L → L. The unit comes from the unit object. The laws are equations between natural maps, and they follow from the coherence of M and ω. The symmetry gives commutativity, and duals give the antipode, by the natural map ω(x\*)\* ≅ ω(x). ∎

*The classical proof.* It takes for one object X all conditions Y ⊂ Xⁿ at once. Their common part P_X ⊂ ω(X)\* ⊗ X exists by a least dimension, which needs excluded middle. If it exists, it represents ω on the subquotients of the Xⁿ. The first version of this note was written that way and was read. It is compared with Deligne and Milne in §§1 to 3 of the review.

## 3. What is not covered

- *The version for ∞-categories*, with a stable M over a ring spectrum. If ω is represented by an object, it is monadicity (`monads-and-fractions.md` §4). In general the finite parts of §1 do not carry over, since images are not available. *Expected route:* comonadicity of Ind(M) → Ind(Vec). Low priority, owner "Check the strict inner interchange proof". The row cites the classical theorem.
- *The non-neutral case*, with ω over an extension of k.

## 4. Readings

The proof in §§1 and 2 is §4 of `reviews/tannaka-reconstruction-check-2026-12-23.md`, by "Ask researchers for the smallest kernel". I read it as the author of the first version, and it holds. Points checked:
- *Lemma 3, 3.* Γ ⊃ A_D v_j as Γ is stable, and 1 ∈ A_D gives the other inclusion.
- *(Fin).* Two generators are equal in the free vector space iff they are merely joined by an isomorphism of M and equal vectors over it, and such an isomorphism goes into D′. The maps A_D\* → A_{D′}\* need not be injective, and this is not used.
- *Fully faithful.* That g is a map of comodules is an equation for each vector of a basis, so finitely many equations in ω(Z′) ⊗ L.
- *Every comodule occurs.* The product of A_D is composition, and the coproduct of L is made from the same coaction, so comodules of A_D\* are left A_D-modules with no change of side. The coaction on ω(Z) is found from P_D ⊗ V → Z, which is onto, and at 1 ⊗ v it is ρ(v).
