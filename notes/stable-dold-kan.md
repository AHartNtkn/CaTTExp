# The stable Dold–Kan correspondence

*2026-12-23, ledger S125, row A24. "List wanted results from the literature". By hand, argument level, **read, holds** (`reviews/stable-dold-kan-check-2026-12-23.md`), with N-1, E-1 and its wording written in. The 1-categorical form is in the table of `wanted-results-literature-compared.md`. The source of the statement is J. Lurie, Higher Algebra, Theorem 1.2.4.1. Lemma 4 below replaces his use of cubes by a splitting over images.*

## 0. Outcome

> **Theorem.** Let C be a stable (∞,1)-category. Then Fun(Δᵒᵖ, C) ≃ Fun(ℕ, C), for ℕ with its order. The equivalence sends X to n ↦ colim of X over Δ_{≤n}ᵒᵖ.

No new rule. The proof is an induction on n inside the kernel, so it covers all n at once. Write A_n := Δ_{≤n}ᵒᵖ, |Y|_n for the colimit of Y : A_n → C, and j : A_{n−1} → A_n for the inclusion, n ≥ 1.

**Existence (E-1).** A_n is not a finite category, since it has idempotents. The colimits and Kan extensions used exist for these reasons:
- | – |_n is a colimit over a finite poset, by Lemma 1;
- the slices for j_! and j_* at [n] reduce, by factoring through images, to the finite posets of proper quotients and of proper subsets of [n];
- a category with a zero object and pushouts has colimits over every finite poset, with its size a variable. Take off a last object x. The colimit is the pushout of D(x) and the colimit of the rest, along the colimit over the objects below x. This is a recursion on ℕ. Limits are dual.

## 1. A cube that computes the colimit

Let P_n be the poset of non-empty subsets S of [n], and P_nᵒᵖ → A_n the map that forgets the inclusion in [n].

> **Lemma 1.** P_nᵒᵖ → A_n is final: |Y|_n is the colimit of Y(S) over P_nᵒᵖ.

*Proof.* By Theorem 7 of `literature-rows-written-out.md`, the slices have to be contractible after inverting arrows. The slice at [m] is, up to direction, the poset K(n, m) of pairs of a non-empty S ⊂ [n] and a monotone map S → [m]. *Claim:* |K(n, m)| ≃ ⊤ for 0 ≤ m ≤ n, by induction on n. For n = 0 it is one point. For the step consider whether S contains n. Those that do not form K(n−1, m). Let D_k be the set of the S with n ↦ k, together with their restrictions to S ∖ {n}. All these parts are closed downwards, so K(n, m) is glued from them. D_k contracts to ({n}, n ↦ k), by S ⊂ S ∪ {n} ⊃ {n}, and it meets K(n−1, m) in K(n−1, k), as the rest of S has values ≤ k. So gluing D_k is gluing a cone on K(n−1, k). For k = m the cone is on all of K(n−1, m), so together they are contractible. For k < m we have k ≤ n − 1, so K(n−1, k) is contractible by induction, and gluing a cone on it changes nothing. ∎

## 2. Objects at one level

> **Lemma 2.** The functors Y on A_n that are 0 on A_{n−1} are the objects of C, by Y ↦ Y([n]).

*Proof.* The inverse sends V to the cofibre of j_! j* H → H, for H := the copower of A_n([n], –) by V. This is 0 on A_{n−1}. At [n] the first term is the copower by the colimit of A_{n−1}-factorisations of maps [n] → [n]. A map that is not the identity factors through a smaller ordinal, and the category of its factorisations contracts naturally to the one through its image: replace a by the image of [n] in a, and then map this onto the image of the whole. The identity has no such factorisation. So the first term is the sum over all maps but the identity, and the cofibre is V. That this is inverse to evaluation is the Yoneda lemma. ∎

> **Lemma 3.** If Y is 0 on A_{n−1}, then |Y|_n ≃ Σⁿ Y([n]).

*Proof.* By Lemma 1 it is the colimit over P_nᵒᵖ of a functor that is V at the first object [n] and 0 elsewhere. So it is the cofibre of V ⊗ |∂| → V ⊗ ⊤, with ∂ the poset of the proper non-empty subsets of [n]. That is Σⁿ V, by induction on n: ∂ for n is the suspension of ∂ for n − 1. ∎

## 3. The coskeleton has no colimit

> **Lemma 4.** |j_* X|_n ≃ 0 for every X : A_{n−1} → C, n ≥ 1.

*Proof.*
1. *Reduction.* Both j_* and | – |_n are exact, since j_* is made of finite limits and | – |_n is a finite colimit. Let R_k X be the right Kan extension of the restriction of X to A_k. In X = R_{n−1} X → … → R_0 X → 0 the fibre of R_k X → R_{k−1} X is extended from a functor on A_k that is 0 on A_{k−1}. By the dual of Lemma 2 that one is the fibre of ϱ → j_* j* ϱ, for ϱ the right Kan extension of one object at [k], and the second term is extended from A_{k−1}. So by induction on k, for all X at once, everything is reached from right Kan extensions of single objects by finitely many fibre sequences, and the claim passes along these. So let X be the right Kan extension of V at [k], k ≤ n − 1. Then j_* X is Z([m]) := V to the power Δ([k], [m]).
2. *Splitting.* Restrict Z to P_nᵒᵖ. A monotone map [k] → S has an image T ⊂ S. The restriction from S to S′ ⊂ S keeps the factors with T ⊂ S′ and drops the others. So Z is the finite sum, over the monotone maps [k] → [n], of functors G_T with G_T(S) := V if T ⊂ S and 0 if not.
3. *Each part vanishes.* T has at most k + 1 ≤ n elements, so there is i in [n] outside T. Let P_i ⊂ P_n be the subsets that contain i. The map r(S) := S ∪ {i} is right adjoint to P_iᵒᵖ → P_nᵒᵖ, so it is final. As i is not in T, G_T(S ∪ {i}) ≃ G_T(S) naturally. So the colimit of G_T over P_nᵒᵖ is its colimit over P_iᵒᵖ. There {i} is the last object, so the colimit is G_T({i}). That is 0, since T is not empty and i is not in T. ∎

*Example, n = 1.* X is one object V, and j_* X is V × V at [1] with both projections. The colimit is the cofibre of the difference of the projections on V × V / V ≃ V, which is invertible.

> **Corollary 5.** Let φ : j_! X → j_* X be the canonical map. Its cofibre is 0 on A_{n−1}, with value Q(X) ≃ Σ^{1−n} |X|_{n−1} at [n], naturally in X.

*Proof.* φ is invertible on A_{n−1}, as j is fully faithful. Apply | – |_n: |j_! X|_n ≃ |X|_{n−1}, |j_* X|_n ≃ 0, and the cofibre gives Σⁿ Q(X) by Lemma 3. So Σⁿ Q(X) ≃ Σ |X|_{n−1}. ∎

## 4. The induction

> **Proposition 6.** Fun(A_n, C) is the category of triples of X : A_{n−1} → C, an object N of C and an arrow N → Q(X).

*Proof (N-1).* Write Q̃(X) for the cofibre of φ : j_! X → j_* X, a functor that is 0 on A_{n−1} with value Q(X) at [n]. For Y on A_n with X := j* Y, φ is the composite j_! X → Y → j_* X. Taking cofibres under j_! X gives a functor Y ↦ (X, N → Q̃(X)), with N the cofibre of j_! X → Y, which is 0 on A_{n−1}, so an object by Lemma 2. In the other direction send (X, N → Q̃(X)) to the pullback N ×_{Q̃(X)} j_* X.
- *From Y and back:* Y → N and j_* X → Q̃(X) have the same fibre j_! X. So the square of Y is a pullback.
- *From (X, N) and back:* on A_{n−1} the objects N and Q̃(X) are 0, so the pullback restricts to X. The cofibre of j_! X → N ×_{Q̃(X)} j_* X is N.

Both are made of functors and natural maps, so this is an equivalence of categories. ∎

*Proof of the Theorem.* Let [n] also stand for the ordered set 0 < … < n. *Claim:* Y ↦ (|Y|_0 → … → |Y|_n) is an equivalence Fun(A_n, C) ≃ Fun([n], C), compatible with restriction in n. For n = 0 both sides are C. For the step, a functor on [n] is a functor D on [n−1] with an arrow D(n−1) → D(n). In a stable category that is the same as an arrow Σ^{n−1} N → D(n−1), its fibre, for some N. By the claim at n − 1 it is X : A_{n−1} → C with an arrow Σ^{n−1} N → |X|_{n−1}, or N → Σ^{1−n} |X|_{n−1} ≃ Q(X). By Proposition 6 this is a functor Y on A_n. In it, | – |_n of j_! X → Y → N is |X|_{n−1} → |Y|_n → Σⁿ N, so D(n) ≃ |Y|_n, with the given arrow.

n ↦ |Y|_n is a functor on ℕ: let I → ℕ be the family of the A_n, and take the colimit along its fibres of Y restricted along I → Δᵒᵖ. The claims for all n together are a map of families over ℕ, invertible on each fibre. Δᵒᵖ is the sequential colimit of the A_n, and ℕ that of the [n]. So functors on them are the limits of the two sequences, and these agree. ∎

*Read off:* N is the n-th normalised chain object of X, and the arrows Σ^{n−1} N_n → |X|_{n−1} are the attaching maps of the skeletal filtration.

## 5. What is used

| Step | From |
|---|---|
| Lemma 1 | finality for (∞,1)-categories (`literature-rows-written-out.md` §5), gluing of categories of simplices, recursion on ℕ |
| Lemmas 2, 4 | Kan extensions by their formula, finite sets and their sums |
| Proposition 6 | exactness in a stable category, full faithfulness of j_! and j_* |
| Theorem | families over ℕ, sequential colimits (`recursive-families-and-sequential-colimits.md`) |
