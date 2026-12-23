# Opetopic structures are coherent algebras

*2026-12-23, ledger S125 item H, row H3. Thread "Ask researchers for the smallest kernel". Found while reviewing a draft question on this for external researchers. Argument level, by hand, **read** ([`reviews/opetopic-structures-are-algebras-reading-2026-12-23.md`](reviews/opetopic-structures-are-algebras-reading-2026-12-23.md)): it holds. The point it left open, an outermost M that is not complete, is closed by Lemma 3a (§2), **read** ([`reviews/lemma-3a-opetopic-reading-2026-12-23.md`](reviews/lemma-3a-opetopic-reading-2026-12-23.md)): it holds. It is about spaces, not yet about the kernel (§5).*

## 0. Outcome

The draft asked whether a fibrant opetopic structure over a polynomial monad M is the same as a homotopy-coherent M-algebra, and whether category-like opetopic structures are Segal spaces.

> **Theorem 1.** Let M be a polynomial monad in spaces, with finite sets of inputs. The space Fib(M) of fibrant opetopic structures over M is equivalent to the space Alg(M) of M-algebras. X₀ is the underlying family, and X₁ is the graph of the structure map.

> **Corollary 2.** Category-like opetopic structures over Id are equivalent to Segal spaces, with the same objects and the same spaces of arrows. No further condition is missing.

The proof uses the theory of analytic monads of Gepner, Haugseng and Kock, an induction on the truncation of X₀, and Postnikov towers. I found no statement of the theorem in the literature, after four searches on 2026-12-23. *So the question is not sent.* What is left is to do the argument in the kernel.

## 1. The definitions

M has colours I (a space), a space Op(i) of operations for each i, and a finite set Ar(f) of inputs with colours c(f, p). These are the *analytic monads* of Gepner, Haugseng and Kock ([arXiv:1712.06469](https://arxiv.org/abs/1712.06469)). For a family X over I the monad M/X has the colours (i, y, f, x), with y in X(i) and x in ∏_p X(c(f, p)). Its operations are the trees of operations of M with edges decorated in X, over their composite.

Fib(M) is the last solution of
```
Fib(M)  ≃  Σ (X₀ : family over I)  Σ (Y : Fib(M/X₀))   Contr(Y₀),
Contr(Y₀)  :=   Σ_{y : X₀(i)} Y₀(i, y, f, x)  is contractible for all i, f, x.
```
These are the fibrant opetopic types of Allioux, Finster and Sozeau ([arXiv:2105.00024](https://arxiv.org/abs/2105.00024), Definition 2). A category-like structure over Id is X₀ with a point of Fib(Id/X₀).

## 2. Algebras satisfy the same equation

> **Lemma 3.** Alg(M) ≃ Σ X₀ Σ (Y : Alg(M/X₀)) Contr(Y₀).

*Proof.* Let M_X be the monad M pulled back to the colours X₀: its operations are the (y, f, x).
1. *Algebras of M/X₀ are the analytic monads on X₀ over M_X.* A family over the colours of M/X₀ is an analytic endofunctor on X₀ with a cartesian map to M_X. Analytic monads on X₀ are monadic over analytic endofunctors on X₀ (Corollary 5.1.5 there), and the free monad is given by trees (Theorem 5.2.4). For a monad T and a T-algebra A, algebras over A are the algebras of T on the slice over A. For A = M_X that is the monad of trees over their composite, which is M/X₀.
2. *Contr picks out the M-algebras.* This is Lemma 3a, with h : X₀ → I. ∎

> **Lemma 3a.** Let M be an analytic monad on spaces over I, and h : X → I a map of spaces. M-algebra structures on X are the same as analytic monads N on X with a cartesian map of monads N → M_X that satisfies Contr. To an algebra A on X belongs the monad M/A whose algebras are the M-algebras over A.

*Proof.* Write S/X for the spaces over X, h_! : S/X → S/I for composition with h, and h\* for pullback. So M_X = h\* M h_!. A map N → h\* M h_! of monads is the same as a functor H : Alg(M) → Alg(N) over h\*, since h\* M h_! is the monad of the right adjoint h\* U_M (Lurie, *Higher Algebra* §4.7.3). By Theorem A.5.3 of Gepner, Haugseng and Kock (Haugseng's Corollary 5.7), monads with lax morphisms, here (h\*, N h\* → h\* M), the mate of that map, are the same as their monadic right adjoints with commuting squares, as an (∞,2)-category.
- *What Contr says.* The map N → M_X has a mate φ : h_! N → M h_!. It is cartesian, so it is an equivalence if it is one at the last object X → X of S/X. There it goes from the operations of N to the pairs (f, x) of an operation of M with its inputs lifted to X. So φ is an equivalence iff each (f, x) has exactly one lift. That is Contr.
- *Contr in terms of H.* H preserves limits and filtered colimits between presentable categories, so it has a left adjoint G. On free algebras G is free on h_!. So the comparison h_! U_N → U_M G is φ on free algebras. Both sides preserve sifted colimits, since N and M do, and every algebra is a sifted colimit of free ones. So φ is an equivalence iff G : Alg(N) → Alg(M) lies over h_!, in the sense that this comparison is an equivalence.
- *From N to an algebra.* Let φ be an equivalence. Alg(N) has a last object 1, on X → X. So A := G(1) is an M-algebra on h_!(X) = X. G factors through a functor Alg(N) → Alg(M)/A over (S/I)/X = S/X. Both sides are monadic over S/X (for the second see below), with the same free algebras, by φ. So the functor is an equivalence.
- *From an algebra to N.* Let A be an M-algebra on X. The forgetful functor Alg(M)/A → (S/I)/X = S/X has a left adjoint: it sends B → X to the free algebra on h_! B with its map to A. It is conservative and makes the same split colimits as U_M, so it is monadic. Its monad sends B to M(h_! B) → M(X) → X. This is M/A, with the pairs (f, x) as operations, whose output is the composite of x along f in A. So it is analytic, with a cartesian map to M_X. Its mate φ is the identity. G is the functor Alg(M)/A → Alg(M) that forgets the map to A, with the right adjoint H = (–) × A.
- *The two are inverse.* From A one gets back G(1) = A, the last object of Alg(M)/A. From N one gets Alg(M)/A ≃ Alg(N) over S/X, with G, and so with its right adjoint H. By Theorem A.5.3 that is N with its map to M_X. Maps A → B of algebras give functors Alg(M)/A → Alg(M)/B, so the correspondence is one of categories. ∎

*M need not be complete here, and no straightening for ∞-operads is used.* For complete M the lemma agrees with Pratali's theorem that left fibrations over an ∞-operad are its algebras in spaces ([arXiv:2501.05263](https://arxiv.org/abs/2501.05263), Theorem 5.1), which an earlier version cited. *A remark that no step uses, and that is not proved here:* algebras do not change under the completion M → M̂, so by the lemma the left fibrations over M are those over M̂, by pullback along the map.

By Lemma 3, and since Fib is the last solution, there is a map Alg(M) → Fib(M), natural in the equation.

## 3. Truncated families

Let Alg_k and Fib_k be the parts where X₀ is a family of k-truncated spaces.

> **Proposition 4.** Alg_k(M) → Fib_k(M) is an equivalence, for every k ≥ −2 and every M.

*Proof.* Induction on k, for all M at once.
- *k = −2.* X₀ is contractible. There is one M-algebra on it. In a fibrant structure Σ_y X₁(i, y, f, x) is contractible with y in a contractible space. So X₁ is a contractible family, and so on for all Xₙ. Fib₋₂(M) is contractible, since at each step the choice is.
- *k → k + 1.* Let X₀ be (k+1)-truncated, with Contr(Y₀). Then Y₀(i, y, f, x) is the space of paths in X₀(i) from the chosen composite to y. So Y₀ is k-truncated. By the induction hypothesis for M/X₀, algebras Y with Contr(Y₀) are the same as fibrant structures Y with Contr(Y₀). Take Σ over X₀, and use Lemma 3. ∎

## 4. All families

> **Lemma 5 (truncation).** Let X be a fibrant structure over M, and t₀ : X₀ → Z₀ the k-truncation in each fibre. There is exactly one fibrant structure Z over M on Z₀, with a map t : X → Z that extends t₀.

*Proof.* The following is carried along, for n = 0, 1, …: Zₙ is a family over the colours of Nₙ, where N₀ = M and Nₙ₊₁ = Nₙ/Zₙ, and Mₙ₊₁ = Mₙ/Xₙ, such that
- (a) Mₙ → Nₙ is (k−n+1)-connected on colours and on operations;
- (b) tₙ : Xₙ → Zₙ is, over each colour of Mₙ, the (k−n)-truncation.

For n = 0 the map M → N₀ is the identity. For the step, Contr says that Xₙ₊₁ is the graph of a function μ from the space Dₙ(X) of operations of Mₙ with inputs decorated in Xₙ. Dₙ(X) → Dₙ(Z) is (k−n)-connected, by (a) and (b), and since there are finitely many inputs. The values of Zₙ are (k−n)-truncated. So tₙ ∘ μ extends in exactly one way to a function μ′ on Dₙ(Z), and Zₙ₊₁ has to be its graph. The map Xₙ₊₁ → Zₙ₊₁ is that of paths μ(f, x) = y to paths in the truncation, which is the (k−n−1)-truncation. That is (b). The colours of Mₙ₊₁ are Dₙ(X) with a y in Xₙ, so the map to those of Nₙ₊₁ is (k−n)-connected. Its operations are finite trees of operations of Mₙ, with decorations in Xₙ. The trees without decorations are finite pullbacks of operations over colours. By (a) both are (k−n+1)-connected over those of Nₙ. The limit of a finite tree-shaped diagram loses one degree in total, not one for each vertex: its fibres map to the product of the fibres, with fibres that are products of path spaces. The decorations are finite products over these, by (b) (k−n)-connected. So (a) holds for n + 1. For n ≥ k + 2 the fibres of Zₙ are contractible, and there is nothing to choose. ∎

*Here "m-connected" means that the fibres have a contractible m-truncation. Maps of this kind are orthogonal to families of m-truncated spaces.*

> **Lemma 6.** Fib(M) ≃ lim_k Fib_k(M), along the truncations of Lemma 5. The same holds for Alg(M).

*Proof.* From a compatible system Zᵏ make X₀ := lim_k Z₀ᵏ and Xₙ := lim_k Zₙᵏ, taken over the images of each colour. Decorations are finite products, and Σ over a limit of a limit is the limit of the Σ. So Contr holds for X, as a limit of contractible spaces is contractible. In spaces a Postnikov tower has its limit as total space, and the k-truncation of the limit is the k-th stage. So X₀ → Z₀ᵏ is the k-truncation, and by Lemma 5 the two constructions are inverse to each other. For algebras: M preserves k-connected maps, as Σ and finite products do. So M(X) → M(τ_k X) is k-connected, and τ_k ∘ μ, with its coherences, extends in exactly one way to an algebra structure on τ_k X. The forgetful functor from algebras creates limits. The comparison Alg(M) → Fib(M) is a functor, not only a map of spaces, because the slicing of step 1 and the correspondence of Lemma 3a are functors. So it sends A → τ_k A to a map of structures, and by the uniqueness in Lemma 5 it commutes with the truncations. ∎

*Theorem 1* follows from Proposition 4 and Lemma 6. *Corollary 2:* by the theorem for Id/X₀, category-like structures are pairs of X₀ and an (Id/X₀)-algebra. By step 1 of Lemma 3 these are the monads on X₀ with one input for each operation. The theorem of Gepner, Haugseng and Kock (5.3.4) is an equivalence of ∞-categories, so it restricts to slices. Monads with one input for each operation are those with a cartesian map to Id, and the map is unique. N(Id) is a point on linear trees and empty elsewhere, so AnMnd_{/Id} ≃ P_Seg(Ω)_{/N(Id)} ≃ P_Seg(Δ). These are the Segal spaces with objects X₀. ∎

## 5. For the kernel

- *Truncated families.* Proposition 4 gives a construction. A fibrant structure X with X₀ k-truncated comes with the sequence of monads Mₙ. For n = k + 2 the family Xₙ is contractible, so it is an Mₙ-algebra. Lemma 3 then goes down from n to n − 1, until n = 0. This is a recursion over ℕ, with k a variable. It chooses no simplices one dimension at a time, which was the difficulty in the draft. No universe is needed, as the monads Mₙ are part of the given data.
- *Done since for truncated families:* [`opetopic-types-in-the-kernel.md`](opetopic-types-in-the-kernel.md), read, with Lemma 3 for the operads of the kernel in [`free-operads-and-slices.md`](free-operads-and-slices.md), unread.
- *What it needs:* Lemma 3 in the kernel, for a form of "polynomial monad" that the kernel has. For Corollary 2 the monads are Id and its slices.
- *Without truncation* Lemma 6 needs that a space is the limit of its Postnikov tower. The kernel does not have this ([`whitehead-and-cells.md`](whitehead-and-cells.md)). So there it is a hypothesis on X₀. Whether the theorem holds without it is open. An idea: a fibrant structure on X₀ is a map to the operad of endomorphisms of X₀ from an operad P(M) that is glued from cells and does not depend on X₀. Then P(M) → M can be tested in spaces, where it is an equivalence by the theorem.

## 6. Read

Read on 2026-12-23 ([`reviews/opetopic-structures-are-algebras-reading-2026-12-23.md`](reviews/opetopic-structures-are-algebras-reading-2026-12-23.md)). Lemma 5 and Lemma 6 hold, with the repairs above. Lemma 3 step 2 was read with Pratali's theorem in place of Lemma 3a, which covers complete M. Lemma 3a was read later the same day ([`reviews/lemma-3a-opetopic-reading-2026-12-23.md`](reviews/lemma-3a-opetopic-reading-2026-12-23.md)), and it holds.
