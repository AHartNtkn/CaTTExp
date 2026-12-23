# Tannaka reconstruction

*2026-12-23, ledger S125 item H, row E22. Thread "Check the strict inner interchange proof". Argument level, by hand. **Read, and it holds** (`reviews/tannaka-reconstruction-check-2026-12-23.md`, with T-1 to T-3 written in). The review has a second proof, without excluded middle (§4 there), which is unread. No new rule.*

## 0. Outcome

k is a field in which every element is 0 or invertible (T-3), Vec the category of finite dimensional vector spaces over k, M an abelian k-linear category (its homs are sets) and ω : M → Vec an exact faithful k-linear functor.

> **Theorem 1.** There is a coalgebra L such that ω factors through an equivalence M ≃ Comod(L), the finite dimensional comodules of L. For every vector space W, linear maps L → W are the natural maps ω → ω ⊗ W. So L is the coend of ω\* ⊗ ω.

> **Corollary 2.** If M is symmetric monoidal and ω a symmetric monoidal functor, L is a commutative bialgebra and the equivalence is monoidal. If M has duals, L is a Hopf algebra. So M is the category of representations of the affine group Spec L.

*Classical logic.* As in the usual theorem, a subspace of a finite dimensional space has to have a dimension. This is excluded middle for the propositions about M, ω and k that occur, and it is taken as a hypothesis on the data. It is used in one place only, to have P_X in §1. With "P_X exists" as the hypothesis the rest is constructive. **The theorem holds without it** (`reviews/tannaka-reconstruction-check-2026-12-23.md` §4, unread): there P_X is replaced by the same object for finitely many objects and arrows at a time, which is one kernel.

*No universe is used:* M is a given object, and L is a first structure made from it. Vec is the category with objects ℕ and matrices as homs, by Theorem 6 of `literature-rows-written-out.md` (T-2. The classifier of the sets kⁿ has all functions as arrows).

*Literature.* The theorem is classical (Saavedra Rivano; Deligne and Milne, *Tannakian categories*; Joyal and Street). The object P_X of §1 is the one of Deligne and Milne ([text](https://www.jmilne.org/math/xnotes/tc.pdf), Lemma 2.12), compared in the review.

## 1. One object at a time

As ω is exact and faithful, it reflects isomorphisms, and a subobject Y ⊂ Z is determined by ω(Y) ⊂ ω(Z). For V in Vec and X in M write V\* ⊗ X for the sum of copies of X.

For X in M let ⟨X⟩ be the full sub-category of the subquotients of the X^n. Let A_X be the algebra of the a in End(ω X) such that aⁿ maps ω(Y) to itself, for all n and all Y ⊂ X^n.

**P_X.** For Y ⊂ X^n the condition on a cuts out a subobject of ω(X)\* ⊗ X, the kernel of a map to ω(Y)\* ⊗ (X^n/Y). Let P_X be the intersection of all these. As ω(X)\* ⊗ ω(X) has finite dimension, finitely many suffice. So P_X is in ⟨X⟩ and ω(P_X) = A_X.

> **Lemma 3.** For Z in ⟨X⟩ the map Hom(P_X, Z) → ω(Z), f ↦ ω(f)(1), is an isomorphism.

*Proof.* A_X acts on ω(Z) for every Z in ⟨X⟩, naturally: for f : Y/Y′ → W/W′ with Y ⊂ X^n and W ⊂ X^m, the pairs (y, w) with f[y] = [w] are a subobject of X^{n+m}, so A_X keeps it. For f = 1 this says that the action does not depend on how Z is written (T-1). On ω(P_X) = A_X the action is multiplication on the left.
- *Injective.* ω(f)(a) = a · ω(f)(1). So if ω(f)(1) = 0, then ω(f) = 0 and f = 0.
- *Surjective.* For Z = X^n and z in ω(X)^n, evaluation at z is a map ω(X)\* ⊗ X → X^n, and on P_X it sends 1 to z. For Z = Y ⊂ X^n and z in ω(Y), the same map sends a to a z, which is in ω(Y). So it factors through Y. For a quotient of Y, lift z to ω(Y). ∎

So ω on ⟨X⟩ is represented by P_X. This is the case already noted in `filtered-colimits-finality-lax-adjoints.md` §6. As ω is exact and faithful, P_X is projective and every Z in ⟨X⟩ has a presentation P_X^r → P_X^s → Z → 0.

> **Lemma 4.** ω : ⟨X⟩ → Mod(A_X), finite dimensional modules, is an equivalence.

*Proof.* For Z = P_X, Hom(P_X, Z′) → Hom_A(A_X, ω Z′) is the isomorphism of Lemma 3. Both sides turn a presentation of Z into a kernel, so ω is fully faithful. A finite dimensional module has a presentation A^r → A^s → N → 0. By full faithfulness the first map comes from P_X^r → P_X^s, and N is ω of its cokernel. ∎

## 2. All objects

Write X ≤ Y if ⟨X⟩ ⊂ ⟨Y⟩. This is a preorder on the objects of M, and it is directed, since X, Y ≤ X ⊕ Y.

> **Lemma 5.** For X ≤ Y the restriction A_Y → A_X is surjective.

*Proof.* P_X is in ⟨Y⟩, so by Lemma 3 there is a map P_Y → P_X with 1 ↦ 1. On ω it is the restriction. Its image is a subobject of P_X whose ω contains 1 and is stable under A_X. So it is all of P_X. ∎

Let **L := colim A_X\*** over this preorder, a first structure. The A_X\* are coalgebras, and by Lemma 5 the maps A_X\* → A_Y\* are injective. So L is the union of the coalgebras A_X\*, by Theorem 1 of `filtered-colimits-finality-lax-adjoints.md` (injectivity is a condition on a pullback).

*Proof of Theorem 1.*
- *The functor.* An A_X-module is an A_X\*-comodule, and so an L-comodule. For X ≤ Y this is compatible, so ω factors through Comod(L).
- *Every comodule occurs.* Let V → V ⊗ L be a finite dimensional comodule. V ⊗ L is the union of the V ⊗ A_X\*, and V has a finite basis, so the map factors through some V ⊗ A_X\*. The laws hold there, by injectivity. So V is an A_X-module, and by Lemma 4 it is ω(Z) for a Z in ⟨X⟩.
- *Fully faithful.* Z and Z′ lie in ⟨X⟩ for X := Z ⊕ Z′. By injectivity a linear map is one of L-comodules iff it is one of A_X-modules. Now use Lemma 4.
- *The universal property.* A natural map ω → ω ⊗ W on ⟨X⟩ is an element of ω(P_X) ⊗ W = A_X ⊗ W, by Lemma 3 and Yoneda, that is, a linear map A_X\* → W. On M it is a compatible family of these, a map L → W. ∎

*Proof of Corollary 2.* Lemma 3 for ω(x) ⊗ ω(y) on ⟨X⟩ × ⟨Y⟩ in both variables shows that maps L ⊗ L → W are the natural maps ω(x) ⊗ ω(y) → ω(x) ⊗ ω(y) ⊗ W. The natural map ω → ω ⊗ L at x ⊗ y is one with W = L. It gives the product L ⊗ L → L. The unit comes from the unit object. The laws are equations between natural maps, and they follow from the coherence of M and ω. The symmetry gives commutativity, and duals give the antipode, by the natural map ω(x\*)\* ≅ ω(x). ∎

## 3. What is not covered

- *The version for ∞-categories*, with a stable M over a ring spectrum. If ω is represented by an object, it is monadicity (`monads-and-fractions.md` §4). In general there is no analogue of ⟨X⟩, since subobjects are not available. *Expected route:* comonadicity of Ind(M) → Ind(Vec). Low priority, owner "Check the strict inner interchange proof". The row cites the classical theorem.
- *The non-neutral case*, with ω over an extension of k.

## 4. To be read

`reviews/tannaka-reconstruction-check-2026-12-23.md` §4, the proof without excluded middle, by this note's author. If it holds, it should replace §§1 and 2.
