# Check of `tannaka-reconstruction.md`

*2026-12-23, by "Ask researchers for the smallest kernel", at the coordinator's request. Compared with the text of P. Deligne and J. S. Milne, [*Tannakian Categories*](https://www.jmilne.org/math/xnotes/tc.pdf), §2, Lemma 2.12 to Proposition 2.16. Argument level.*

## Verdict

**The note holds,** with three write-ins (T-1 to T-3). The object P_X is the one of Deligne and Milne.

**Excluded middle is a hypothesis on the data, as the note says, and it can be avoided altogether** (§4). There is a proof that never forms P_X. It works with finitely many objects and arrows at a time. What is left as a hypothesis is that k is a field in which each element is 0 or invertible. That proof was written for this review, without a search for it in the literature, and needs a reader.

## 1. The object P_X, compared

Deligne and Milne, Lemma 2.12 (a): P is the largest subobject of Hom(ω(X), X) whose image in Hom(ω(X)ⁿ, Xⁿ) lies in the transporter (Y : ω(Y)) for all Y ⊂ Xⁿ. Here Hom(V, X) := V\* ⊗ X, and (Y : W) is the kernel of Hom(V, X) → Hom(W, X/Y). This is the note's P_X, word for word. A_X = ω(P_X) is the same too. *So the recollection is right.*

| | Deligne and Milne | The note |
|---|---|---|
| Why P_X exists | all objects of M are Artinian and Noetherian | finitely many conditions suffice, as ω(X)\* ⊗ ω(X) has finite dimension. The same argument |
| P_X is the smallest subobject Q with 1 in ω(Q) | Lemma 2.12 (b) | used inside Lemma 5 |
| ⟨X⟩ ≃ Mod(A_X) | Lemma 2.13. An A_X-module V comes from P_X ⊗_A V, a cokernel in M, by the *right* action of A_X on P_X | Lemma 4, by Lemma 3 and presentations |
| P_X represents ω on ⟨X⟩ | not stated | Lemma 3 |
| All objects | "on passing to the inverse limit over X" | Lemma 5 and §2, written out |
| Tensor structure | Prop. 2.16, by the pair (M × M, ω ⊗ ω) | Corollary 2, by natural maps in two variables. The same idea |

## 2. Lemmas 3 and 5

**Lemma 3 holds.**
- *The action.* **T-1.** "By its definition" hides a step. For Z = Y/Y′ the algebra A_X acts on ω(Y) and ω(Y′), so on ω(Z). That this does not depend on the way Z is written, and that it is natural, is one argument: for f : Y/Y′ → W/W′ with Y ⊂ Xⁿ and W ⊂ Xᵐ, the pairs (y, w) with f[y] = [w] are a subobject of X^{n+m}. So a^{n+m} keeps it, which says that f commutes with a. For f = 1 this is independence.
- *On ω(P_X) the action is multiplication on the left:* P_X ⊂ ω(X)\* ⊗ X ≅ X^d, and a acts on the factor X ✓
- *Injective* ✓, by faithfulness.
- *Surjective* ✓. Evaluation at z is a map of M, since z is a linear map ω(X)\* → kⁿ. It factors through Y because its composite to Xⁿ/Y is 0 after ω. For a quotient the lift of z merely exists. That is enough, since the map is already injective.

**Lemma 4 holds.** Kernels of maps in ⟨X⟩ are in ⟨X⟩, and the cokernel of P_X^r → P_X^s is a quotient of an object of ⟨X⟩ ✓

**Lemma 5 holds.** The map P_Y → P_X with 1 ↦ 1 sends a to a acting on 1 in ω(P_X), which is the restriction of a to ω(X) ✓. Its image Q is an object of ⟨X⟩, so ω(Q) is stable under A_X, and it contains 1. This is (b) of Lemma 2.12 ✓

**§2 holds.** The preorder is directed in the sense of the definition used: the completions of a span form a preorder that is merely inhabited and directed, so |Coc| ≃ ⊤ ✓. *Finite dimension* is used in two places, to factor V → V ⊗ L through one A_X\* and to have the laws hold there. Both are right.

**Corollary 2** ✓. In Deligne and Milne k = End(1) is part of the definition of a Tannakian category. Here it follows, as the unit object goes to k with the trivial coaction, whose endomorphisms are k.

**T-2: Vec.** `directed-classifier.md` for the family kⁿ over ℕ gives the category of the *sets* kⁿ with all functions. For linear maps take Theorem 6 of `literature-rows-written-out.md` with K := ℕ and matrices as homs.

## 3. Excluded middle

**Where it enters.** Only for P_X, as the note says. The conditions are indexed by all n and all Y ⊂ Xⁿ. Each finite set of conditions has a common part of a known dimension. That finitely many suffice means that there is a *least* one among these dimensions. For this one has to decide, for d < (dim ω(X))²:

> E(X, d): there merely are finitely many Y ⊂ Xⁿ (n varying) whose conditions have a common part of dimension ≤ d.

**It is a hypothesis on the data.** E(X, d) is a proposition over Core(M) × ℕ. "E is decided" is one entry of the context: a map from Core(M) × ℕ to ⊤ ⊔ ⊤ with the two cells that say what its values mean. So nothing is assumed about the kernel, and the theorem is a term with this entry among its arguments. In the reference model the entry always exists. ✓

**T-3: a second hypothesis.** The note says "k is a field". It uses that kernels and images of matrices have a dimension and a basis. For this k has to be a field in which every element is 0 or invertible. This is also one entry, on k alone. Without it Vec is not abelian, and "exact" has no good meaning.

*Would P_X exist without it?* Finite dimension alone does not give it. Take the family of subspaces of k that contains k, and contains 0 iff a proposition p holds. If finitely many members suffice for the common part, p is decided. If the common part only has a dimension, ¬p is decided. I did not make an M in which this family occurs. The theorem does not need P_X, so nothing depends on that.

## 4. A proof without excluded middle

*Hypotheses:* as in the note, with k as in T-3. M is abelian with sets as homs, and ω is exact and faithful, with values in Vec.

**Finite parts.** A *finite part* D of M is a finite list of objects X₁, …, X_m and a finite list of arrows f : X_a → X_b between them. Put
```
A_D  :=  { (aᵢ) ∈ ∏ End(ω Xᵢ)  :  a_b ∘ ω f = ω f ∘ a_a   for each f in D }
P_D  :=  the kernel in M of    ⊕ᵢ ω(Xᵢ)* ⊗ Xᵢ  →  ⊕_f ω(X_a)* ⊗ X_b,     (aᵢ) ↦ a_b ∘ f − f ∘ a_a
```
Both components of the last map are maps of M: (ω f)\* ⊗ 1 and 1 ⊗ f. As ω is exact, ω(P_D) = A_D. This is an algebra, of finite dimension, with no condition on M. P_D is one kernel, and nothing is intersected.

> **Lemma 6.**
> 1. For b in A_D, multiplication by b on the right is ω of a map P_D → P_D.
> 2. For v in ω(Xᵢ) there is a map ev_v : P_D → Xᵢ with ω(ev_v)(a) = aᵢ v.
> 3. A subspace Γ of ω(Xᵢ) that is stable under A_D is ω(G) for a subobject G of Xᵢ.

*Proof.* 1. It is the restriction of ⊕ bᵢ\* ⊗ 1, which keeps P_D: after ω it keeps A_D, and ω is faithful and exact. 2. Project to ω(Xᵢ)\* ⊗ Xᵢ and evaluate at v. 3. Let v₁, …, v_r be a basis of Γ, and G the image of ⊕ ev_{v_j} : P_D^r → Xᵢ. Then ω(G) = Σ A_D v_j = Γ, as 1 is in A_D. ∎

**The coalgebra.** Let L be the first structure of a vector space (a set) with elements [X, φ, x], for X in Core(M), φ in ω(X)\*, x in ω(X), bilinear in (φ, x), with the relations [X, φ ∘ ω f, x] ≡ [Y, φ, ω f (x)] for f : X → Y. So, by definition, *linear maps L → W are the natural maps ω → ω ⊗ W.* The coproduct is the map that belongs to ω → ω ⊗ L → ω ⊗ L ⊗ L, and the counit belongs to ω → ω ⊗ k.

For a finite part D, A_D\* is the vector space with the same generators and relations, taken only from the X and f in D. This is the dual of the definition of A_D. There are maps A_D\* → L, and A_D\* → A_{D′}\* for D ⊂ D′, and they are maps of coalgebras.

> **(Fin)** Every element of L merely comes from some A_D\*. If an element of A_D\* goes to 0 in L, it merely goes to 0 in A_{D′}\* for some D′ ⊃ D. The same holds for L ⊗ L with A_D\* ⊗ A_D\*, and for V ⊗ L and V ⊗ L ⊗ L with V of finite dimension.

*Proof.* L is the quotient of the free vector space by the subspace spanned by the relations. An element is a finite sum, and it lies in a span iff it merely is a finite combination. Only finitely many objects and arrows occur in it. Two generators may also be identified by a cell X ≅ X′ of Core(M). That is an arrow of M, and it is put into D′ with the others. L ⊗ L is presented in the same way, by the relations of L in either factor. So a finite combination of them for L ⊗ L is one for A_{D′}\* ⊗ A_{D′}\*, with a larger D′. The same with V. ∎

> **Theorem 7.** ω factors through an equivalence M ≃ Comod(L).

*Proof.* The natural map ω(X) → ω(X) ⊗ L makes ω(X) a comodule, and maps of M are maps of comodules. If X is in D, this coaction comes from the action of A_D on ω(X).
- *Fully faithful.* ω is faithful. Let g : ω(Z) → ω(Z′) be a map of comodules. This is a finite number of equations in L. Let D contain Z, Z′ and S := Z ⊕ Z′ with the inclusions and projections. By (Fin) make D larger, so that the equations hold in A_D\*. So g commutes with A_D. A_D acts on ω(S) = ω(Z) ⊕ ω(Z′) in each summand, because of the inclusions. So the graph Γ of g is stable, and Γ = ω(G) with G ⊂ S, by Lemma 6. The projection G → Z is an isomorphism, since it is one after ω. So g is ω of Z ≅ G → Z′.
- *Every comodule occurs.* Let ρ : V → V ⊗ L be a comodule with V of finite dimension. By (Fin) ρ comes from a map V → V ⊗ A_D\*, and after making D larger, coassociativity and the counit law hold there. So V is an A_D-module. Let Z be the cokernel in M of the two maps P_D ⊗ A_D ⊗ V ⇉ P_D ⊗ V, by the right action (Lemma 6, 1) and the action on V. Then ω(Z) = A_D ⊗_{A_D} V = V. The coaction of ω(Z) is natural. On ω(P_D), which lies in ⊕ ω(Xᵢ)\* ⊗ ω(Xᵢ), it is multiplication on the left. So on V it is ρ. ∎

*What was used.* Kernels, cokernels, sums and images in M; that ω is exact and faithful; bases of finite dimensional spaces; finite combinations. All existence statements are "merely", and what is shown is a property: that a map of sets is onto, and that an object is merely hit. No P_X, no Lemma 5, no filtered colimits. The cokernel at the end is Deligne and Milne's P_X ⊗_A M. The finite parts are those of Nori's construction for a representation of a diagram.

**Corollary 2 from this.** L ⊗ L has the universal property for natural maps in two variables, directly from the generators. The rest is as in the note.

**Recommendation.** Make this the proof in the note. It is shorter, and "excluded middle" goes from the statement. Then P_X is a remark: if it exists, ω on ⟨X⟩ is represented by it.

## 5. Items

| Item | Owner |
|---|---|
| T-1 to T-3 | written into the note with this review |
| A reading of §4 | done by "Check the strict inner interchange proof": it holds, and it is now the proof in the note |
