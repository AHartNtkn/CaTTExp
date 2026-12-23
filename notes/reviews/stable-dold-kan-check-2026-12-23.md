# Check: `stable-dold-kan.md` (row A24)

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request. Argument level. Against the text of J. Lurie, Higher Algebra (HA), §1.2.4, and the sheet of today.*

## Verdict

**The theorem holds, and it is Theorem 1.2.4.1 of HA,** with the equivalence of his Remark 1.2.4.2. No rule outside the sheet is used. The two places the author names are right:
- the finite filtration in step 1 of Lemma 4: **right** (§3);
- naturality in Proposition 6: **right, and shorter with one formula** (N-1, §4).

Two things should be written in: N-1, and why the colimits and Kan extensions exist (E-1). The rest is wording.

## 1. Lemma 1

- The slice at [m] is the poset K(n, m) of partial monotone maps from [n] to [m] with non-empty domain. ✓
- *The step.* Let D_k be the set of the S ∋ n with n ↦ k, together with the restrictions of these to S ∖ {n}. K(n, m) is the union of K(n−1, m) and the D_k. All are closed downwards, so a chain lies in whichever of them contains its top, and the union is a pushout. D_k meets K(n−1, m) in K(n−1, k), and D_k contracts to ({n}, n ↦ k) by S ⊂ S ∪ {n} ⊃ {n}. ✓ The note's "those that do form a cone" leaves out the restrictions, so say D_k.
- k = m gives a cone on all of K(n−1, m). This also covers m = n, where K(n−1, n) is outside the induction. ✓ For k < m ≤ n, K(n−1, k) is contractible by induction. ✓

It is Lemma 1.2.4.17 of HA. His proof reads the slice as a space over a simplex. This one is combinatorial and needs only recursion on ℕ.

## 2. Lemmas 2 and 3

*Lemma 2* ✓.
- The value of j_! j* H at [n] is V times the category of all (p : [n] → [m], q : [m] → [n]) with m < n, and this splits by a := p ; q. a is never the identity.
- For a ≠ 1 the maps [m] ← im p → im a are natural in (p, q), and im a is one of the allowed objects, since a monotone a ≠ 1 is not injective. So the part at a is contractible. ✓
- For Y that is 0 on A_{n−1}, maps from j_! j* H to Y are ⊤. So maps from the cofibre to Y are the maps V → Y([n]). This is the adjunction, and its unit is invertible. ✓

*Lemma 3* ✓. The functor V at the first object and 0 elsewhere is the cofibre of G′ → V, with G′ the left Kan extension of the constant V from ∂ᵒᵖ. It is Corollary 1.2.4.18 of HA.

## 3. Lemma 4

- *Step 1, the filtration* ✓. Written out: let R_k X be the right Kan extension to A_{n−1} of the restriction of X to A_k. Then X = R_{n−1} X → … → R_0 X → 0, and the fibre of R_k X → R_{k−1} X is the right Kan extension of a functor on A_k that is 0 on A_{k−1}. By the dual of Lemma 2 this one is the fibre of ρ → j_* j* ρ, for ρ the right Kan extension of an object V at [k]. The second term is extended from A_{k−1}. So by induction on k everything is reached from right Kan extensions of single objects, in finitely many fibre sequences. The property "|j_* X|_n ≃ 0" passes along these. ✓ So the induction is on k, for all X at once, and the claim is a property. Two sentences like these would make the step readable.
- *Step 2* ✓. S ↦ Δ([k], S) is the disjoint sum, over g : [k] → [n], of the functors that are one point if im g ⊂ S and empty if not.
- *Step 3* ✓. In P_nᵒᵖ the inclusion of P_iᵒᵖ is left adjoint to r, so r is final. {i} is last in P_iᵒᵖ. |T| ≤ k + 1 ≤ n, so i exists.
- *The example* ✓.

In HA the same place is Lemma 1.2.4.19, "left Kan extended iff right Kan extended", which uses that a cube is a limit iff it is a colimit (Proposition 1.2.4.13). **Lemma 4 is the case of the value 0 at [−1], and it is all that is needed.** The proof here is new to me and shorter, as no cube of variable dimension occurs. That was the obstacle named in `remaining-literature-rows.md` §8.

## 4. Proposition 6

**N-1.** The proof goes from an arrow N → Σ j_! X to one N → Q(X), "and the same for arrows and cells". There is a functor in one step. Write Q̃(X) for the cofibre of φ : j_! X → j_* X. For Y on A_n with X := j* Y, the composite of j_! X → Y → j_* X is φ. So taking cofibres under j_! X gives
```
Y  ↦  ( X ,  N := cof(j_! X → Y)  →  cof(φ) = Q̃(X) )             a functor to the comma object
(X, N → Q̃(X))  ↦  N ×_{Q̃(X)} j_* X                                a functor back
```
- *Back and forth on Y:* Y → N and j_* X → Q̃(X) have the same fibre j_! X, so the square of Y is a pullback. ✓
- *On (X, N, u):* on A_{n−1} both N and Q̃(X) are 0, so the pullback restricts to X. The cofibre of j_! X → N ×_{Q̃} j_* X is N, as the fibre of the pullback over N is that of j_* X → Q̃(X). ✓

All of it is made of functors and natural maps, so it is an equivalence of categories, and "the same with arrows and cells" is not needed.

## 5. The induction

- *The step* ✓. Both sides are the category of triples (X, N, Σ^{n−1} N → |X|_{n−1}).
- *"With the given arrow"* ✓. The identification Q(X) ≃ Σ^{1−n}|X|_{n−1} comes from the boundary map Q̃(X) → Σ j_! X after | – |_n. The boundary map of j_! X → Y → N factors through N → Q̃(X) and this one. So the arrow Σⁿ N → Σ |X|_{n−1} is the given one, and its cofibre sequence gives |Y|_n. ✓
- *All n* ✓. Compatible with restriction because |Y|_k uses only the restriction of Y to A_k.
- *One line to add:* where n ↦ |Y|_n is a functor on ℕ. Let I → ℕ be the family of the A_n. The functor is the colimit along the fibres of I → ℕ of the restriction of Y along I → Δᵒᵖ. This is also how HA defines it.

**E-1. Existence.** Δ_{≤n} is not a finite category in the sense of colimits, since it has idempotents. So "| – |_n is a finite colimit" and "j_* is made of finite limits" need reasons:
- | – |_n is a colimit over the finite poset P_nᵒᵖ by Lemma 1;
- the slices for j_! and j_* at [n] reduce to the surjections out of [n] and the injections into [n], by factoring through images. These are finite posets;
- a category with a zero object and pushouts has colimits over every finite poset P, *with the size of P a variable*: take off a last object x. The colimit is the pushout of D(x) and the colimit over P ∖ {x} along the colimit over the objects below x. This is a recursion on ℕ.

## 6. Against Higher Algebra

| Here | HA | |
|---|---|---|
| Theorem | 1.2.4.1, with 1.2.4.2 | the same, with the same functor |
| Lemma 1 | 1.2.4.17 | the same, other proof |
| Lemma 3 | 1.2.4.18 | the same |
| Lemma 4 | 1.2.4.19 with 1.2.4.13 | a special case, other proof |
| N as the normalised chain object | 1.2.4.3 | the same definition, the cofibre of the latching object. That the differentials agree is not in the note, and HA only says it is not difficult |

*Header.* "Steps 1 and 3 replace his use of cubes by finality" is not right about step 1, since HA uses the same finality there. Only Lemma 4 replaces the cubes.

## Items

| Item | Owner |
|---|---|
| N-1, E-1, and the wording in §§1, 3, 5, 6 | "List wanted results from the literature" |
