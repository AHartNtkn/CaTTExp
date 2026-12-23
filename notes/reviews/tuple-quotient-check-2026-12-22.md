# Check of the tuple quotient for the (k − 1)-core reduction

*2026-12-22, ledger S64(c⁗)(ix). By "Check the strict inner interchange proof". Subject: `rel-reduction-check-2026-12-22.md` §3 (PR 2143). The reduction it completes is mine, but this construction is not. By hand, argument level, with a count (`tools/researcher-checks/tuple-quotient-check-2026-12-22/check.py`).*

## Verdict

**The construction is right, and it closes the gap in step 3 of the reduction.** Three points need to be written differently or added (§2). The localisation does add loops at each fixed length, but the shift kills all of them, by an argument that does not depend on the example (§3).

So, at sketch level, **closure of the k-test at k follows from the (k − 1)-core with its lifting rule (ABS(k − 1)), for every k ≥ 2.** What is left for the k-cores is the comparisons for the candidate term.

The gap found in PR 2143 §2 is real: my reduction asserted the fibration structure for all stages, and only each numeral stage has it.

Notation as there: Λ over A, G := L_A(K° → A), M := core_m(Λ_a), s : M → G_a the section.

## 1. The steps

| Step | Verdict |
|---|---|
| 1. Cyl | Right. An arrow from x over 0 to the end 1 is an arrow g x → λ of Λ, so over a constant λ it is unique. There are no arrows from 1 to 0 |
| 2. Č | Right. N, S and the bound are conditions on points, so FULL gives them, with all cells between such points |
| 3. Č is a fibration over A | Right, §2(b) |
| 4. One localisation | Right. The arrows of W have constant λ, so they are vertical. Transport along A acts on each entry and on λ, and keeps S |
| 5. One coequaliser | Right. T is preserving, and commutes with W. (LOC-fib) at a finite graph of preserving maps gives a fibration computed on totals |
| Č_a → Λ_a factors through M | Right, §2(c) |
| T ⟸ e ⟹ c | Right. e exists because λ lies in M, so s(λ) is defined and natural in the tuple. Place N is free because i < N on S. Both arrows leave a nonempty tuple, so both are in W |
| The colimit is M | Right. c is ℕ × M → L_a after the projection L_a → ℕ × M, which exists since W has constant λ. The two sequences interleave, with offset 1 |

## 2. Three points to write out

**(a) Cyl by descent.** Define Cyl as the cocartesian fibration over ⟦D¹⟧ that DESC₀ glues from G, Λ and the transition g. Its restrictions to 0 and 1 are then G and Λ by the rule itself, and no disjointness of the ends is needed. (DESC-univ) identifies its total with the pushout of the review's step 1, which is the form that shows it is in Fib(A).

**(b) The tower for the cotensor by ℕ.** This needs no induction on the dimension of the clause. ℕ\(–) preserves limits, commutes with the marked cotensor [⟦D¹⟧, –]^♮, and takes homs to homs. So it takes the clause of Cyl in each dimension to the same clause for ℕ\Cyl over ℕ\A, and base change along the constant map A → ℕ\A finishes. The pullbacks are of preserving maps.

**(c) W and the chosen entry.**
- *W as a term.* "Each coordinate is an identity or a cylinder arrow" should be a limit, not a choice. Take a tuple σ with an arrow S → S′ of [ℕ, ⟦D¹⟧] that forgets entries and leaves a nonempty set. Its arrow in Č is the cocartesian lift over ⟦D¹⟧ in each coordinate. Such a lift is an identity where S does not change.
- *The chosen entry.* The proof that a cell of Č_a goes into M picks an entry that is present at the end of the cell. It is the least element of a nonempty finite subset of ℕ, by ℕ-recursion. The entry is then present at the start too, and the cell has a coordinate in G_a over the same cell of Λ_a. For a cell with a groupoid parameter U the choice is a map U → ℕ. This is enough, since the test for M is on such cells. Then ABS(m) at W := Č_a gives the map Č_a → M.

## 3. The tests

**All pieces a point.** A = B = C = ⊤. Then G = K° = M, and G → Λ is monic. The part of L of length N ≥ 1 is M times the classifying space of the nonempty subsets of N, which is a simplex. So every length gives M, with no loops, and K = M. The word quotient had 362 independent loops here, for words of size ≤ 7.

**Several points with one image.** This is where loops can occur: M = ⊤ and G_a = q points.
- The part of length N is the N-fold join of q points. The script finds its reduced homology over F₂ in degree N − 1 only, of rank (q − 1)^N, for q ≤ 3 and N ≤ 4. At q = 2, N = 2 it is a circle.
- So one localisation at a fixed length **does add loops**, as in the failed attempt.
- The shift is zero on reduced homology in every case computed. The span T ⟸ e ⟹ c proves more: the shift is null as a map, in every dimension and for every G_a.

*Why this one succeeds.* For words, a loop came from two ways of merging, and nothing filled it. Here a new entry s(λ) can be added next to any tuple, and it cones off everything of length N at length N + 1. That needs the section s, which exists because G is built on the whole core K°, and not on one point.

**The walking triangle.** A is the walking 2-cell α : f ⇒ g : s → t, and Λ is the fibration with fibre x over s and a → b over t, with α carried to u : a → b.
- *m = 2.* The fibres are 1-categories, so M is the whole fibre. G has fibre {x} over s. Over t it is two copies of a → b: the fibre itself, and x with f → g, which goes to a → b. Arrows of Č_t over u stay in one copy. So Č_t is the interval times the tuples of two points (checked for N ≤ 3), and K_t is the interval. K = Λ, with α acting by u, **and u is not inverted**.
- *m = 1.* Here M would be the core {a, b}, and α would have to act inside it. It does not. The construction does not apply, because G_t → Λ_t sends f → g to u and does not pass H₁. That is the hypothesis on h_A failing, as it should.
- So the construction does not force a distinguished edge onto an undistinguished one. The localisation inverts only arrows with constant λ, so it cannot invert u.

## 4. Open items

1. The write-up of closure for every k, with §2 here, the step 4 fix for k = 2, and PR 2143 §3: "Get the groupoid core by comprehension".
2. The comparisons for the k-core term, the only remaining gap for the k-cores: same owner, and the request `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`.
