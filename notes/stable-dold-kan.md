# The stable Dold–Kan correspondence

*2026-12-23, ledger S125, row A24. "List wanted results from the literature". By hand, argument level, **read, holds** (`reviews/stable-dold-kan-check-2026-12-23.md`, which asks for two additions, N-1 and E-1). The 1-categorical form is in the table of `wanted-results-literature-compared.md`. The source of the statement is J. Lurie, Higher Algebra, Theorem 1.2.4.1. Steps 1 and 3 below replace his use of cubes by finality and by a splitting over images.*

## 0. Outcome

> **Theorem.** Let C be a stable (∞,1)-category. Then Fun(Δᵒᵖ, C) ≃ Fun(ℕ, C), for ℕ with its order. The equivalence sends X to n ↦ colim of X over Δ_{≤n}ᵒᵖ.

No new rule. The proof is an induction on n inside the kernel, so it covers all n at once. Write A_n := Δ_{≤n}ᵒᵖ, |Y|_n for the colimit of Y : A_n → C, and j : A_{n−1} → A_n for the inclusion, n ≥ 1.

## 1. A cube that computes the colimit

Let P_n be the poset of non-empty subsets S of [n], and P_nᵒᵖ → A_n the map that forgets the inclusion in [n].

> **Lemma 1.** P_nᵒᵖ → A_n is final: |Y|_n is the colimit of Y(S) over P_nᵒᵖ.

*Proof.* By Theorem 7 of `literature-rows-written-out.md`, the slices have to be contractible after inverting arrows. The slice at [m] is, up to direction, the poset K(n, m) of pairs of a non-empty S ⊂ [n] and a monotone map S → [m]. *Claim:* |K(n, m)| ≃ ⊤ for 0 ≤ m ≤ n, by induction on n. For n = 0 it is one point. For the step consider whether S contains n. Those that do not form K(n−1, m). Those that do, with n ↦ k, form a cone with apex ({n}, n ↦ k), and it is glued on along K(n−1, k), as the rest of S has values ≤ k. For k = m the cone is on all of K(n−1, m), so together they are contractible. For k < m we have k ≤ n − 1, so K(n−1, k) is contractible by induction, and gluing a cone on it changes nothing. ∎

## 2. Objects at one level

> **Lemma 2.** The functors Y on A_n that are 0 on A_{n−1} are the objects of C, by Y ↦ Y([n]).

*Proof.* The inverse sends V to the cofibre of j_! j* H → H, for H := the copower of A_n([n], –) by V. This is 0 on A_{n−1}. At [n] the first term is the copower by the colimit of A_{n−1}-factorisations of maps [n] → [n]. A map that is not the identity factors through a smaller ordinal, and the category of its factorisations contracts naturally to the one through its image: replace a by the image of [n] in a, and then map this onto the image of the whole. The identity has no such factorisation. So the first term is the sum over all maps but the identity, and the cofibre is V. That this is inverse to evaluation is the Yoneda lemma. ∎

> **Lemma 3.** If Y is 0 on A_{n−1}, then |Y|_n ≃ Σⁿ Y([n]).

*Proof.* By Lemma 1 it is the colimit over P_nᵒᵖ of a functor that is V at the first object [n] and 0 elsewhere. So it is the cofibre of V ⊗ |∂| → V ⊗ ⊤, with ∂ the poset of the proper non-empty subsets of [n]. That is Σⁿ V, by induction on n: ∂ for n is the suspension of ∂ for n − 1. ∎

## 3. The coskeleton has no colimit

> **Lemma 4.** |j_* X|_n ≃ 0 for every X : A_{n−1} → C, n ≥ 1.

*Proof.*
1. *Reduction.* Both j_* and | – |_n are exact, since j_* is made of finite limits and | – |_n is a finite colimit. X is a finite limit of functors that are right Kan extended from one object: the filtration by levels has by Lemma 2 pieces at one level k, and such a piece is, dually to the proof of Lemma 2, a fibre of functors extended from levels ≤ k. So let X be the right Kan extension of V at [k], k ≤ n − 1. Then j_* X is Z([m]) := V to the power Δ([k], [m]).
2. *Splitting.* Restrict Z to P_nᵒᵖ. A monotone map [k] → S has an image T ⊂ S. The restriction from S to S′ ⊂ S keeps the factors with T ⊂ S′ and drops the others. So Z is the finite sum, over the monotone maps [k] → [n], of functors G_T with G_T(S) := V if T ⊂ S and 0 if not.
3. *Each part vanishes.* T has at most k + 1 ≤ n elements, so there is i in [n] outside T. Let P_i ⊂ P_n be the subsets that contain i. The map r(S) := S ∪ {i} is right adjoint to P_iᵒᵖ → P_nᵒᵖ, so it is final. As i is not in T, G_T(S ∪ {i}) ≃ G_T(S) naturally. So the colimit of G_T over P_nᵒᵖ is its colimit over P_iᵒᵖ. There {i} is the last object, so the colimit is G_T({i}). That is 0, since T is not empty and i is not in T. ∎

*Example, n = 1.* X is one object V, and j_* X is V × V at [1] with both projections. The colimit is the cofibre of the difference of the projections on V × V / V ≃ V, which is invertible.

> **Corollary 5.** Let φ : j_! X → j_* X be the canonical map. Its cofibre is 0 on A_{n−1}, with value Q(X) ≃ Σ^{1−n} |X|_{n−1} at [n], naturally in X.

*Proof.* φ is invertible on A_{n−1}, as j is fully faithful. Apply | – |_n: |j_! X|_n ≃ |X|_{n−1}, |j_* X|_n ≃ 0, and the cofibre gives Σⁿ Q(X) by Lemma 3. So Σⁿ Q(X) ≃ Σ |X|_{n−1}. ∎

## 4. The induction

> **Proposition 6.** Fun(A_n, C) is the category of triples of X : A_{n−1} → C, an object N of C and an arrow N → Q(X).

*Proof.* For Y on A_n with X := j* Y, the cofibre of j_! X → Y is 0 on A_{n−1}, so by Lemma 2 it is an object N. So Y is the fibre of an arrow from N to Σ j_! X, and every such arrow gives a Y. Maps from N, seen as a functor, to j_* X or a shift of it are 0. So arrows N → Σ j_! X are arrows from N to the cofibre of φ, that is N → Q(X). The same with arrows and cells in place of objects gives the equivalence of categories. ∎

*Proof of the Theorem.* Let [n] also stand for the ordered set 0 < … < n. *Claim:* Y ↦ (|Y|_0 → … → |Y|_n) is an equivalence Fun(A_n, C) ≃ Fun([n], C), compatible with restriction in n. For n = 0 both sides are C. For the step, a functor on [n] is a functor D on [n−1] with an arrow D(n−1) → D(n). In a stable category that is the same as an arrow Σ^{n−1} N → D(n−1), its fibre, for some N. By the claim at n − 1 it is X : A_{n−1} → C with an arrow Σ^{n−1} N → |X|_{n−1}, or N → Σ^{1−n} |X|_{n−1} ≃ Q(X). By Proposition 6 this is a functor Y on A_n. In it, | – |_n of j_! X → Y → N is |X|_{n−1} → |Y|_n → Σⁿ N, so D(n) ≃ |Y|_n, with the given arrow.

The claims for all n together are a map of families over ℕ, invertible on each fibre. Δᵒᵖ is the sequential colimit of the A_n, and ℕ that of the [n]. So functors on them are the limits of the two sequences, and these agree. ∎

*Read off:* N is the n-th normalised chain object of X, and the arrows Σ^{n−1} N_n → |X|_{n−1} are the attaching maps of the skeletal filtration.

## 5. What is used

| Step | From |
|---|---|
| Lemma 1 | finality for (∞,1)-categories (`literature-rows-written-out.md` §5), gluing of categories of simplices, recursion on ℕ |
| Lemmas 2, 4 | Kan extensions by their formula, finite sets and their sums |
| Proposition 6 | exactness in a stable category, full faithfulness of j_! and j_* |
| Theorem | families over ℕ, sequential colimits (`recursive-families-and-sequential-colimits.md`) |

*For the reader:* step 1 of Lemma 4 (the finite filtration of X), and that all functors in Proposition 6 are natural enough for an equivalence of categories, and not only of objects.
