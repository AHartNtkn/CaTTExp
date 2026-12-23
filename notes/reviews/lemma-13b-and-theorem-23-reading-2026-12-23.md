# Reading of Lemma 13b and of the repair of Theorem 23

*2026-12-23. "List wanted results from the literature". By hand, argument level. Both were written by the reader of `sketched-rows-written-out.md` (`sketched-rows-check-2-2026-12-23.md`, S-1 and S-4), and are read here by the author of that note.*

## Lemma 13b: attaching k-cells adds no lower cells

**Holds, with one step added.**
- *The argument from the factorisation.* H × D_k → Q lifts to I with the given boundary, so there is s : Q → I under P and over Q. A cell c with boundary from P goes to s(c), which has the same boundary since s is P → I on P. It comes from a cell of P, whose image in Q is c. ✓
- *k = 0 and k = 1.* For k = 0 nothing is claimed about cells, and the identity of Q has unique fillers. For k = 1 the full image is fully faithful in Q, and its objects are merely those of P. ✓
- *k ≥ 2, the property of P → I.* A cell of dimension i ≥ 1 with boundary in P is a cell of dimension i − 1 in a hom of I, with boundary in Hom_P. An object of I is merely one of P (Theorem C). "Comes from" is meant merely, as Theorem 13a needs it. ✓
- *k ≥ 2, unique fillers of I → Q.* **A step was missing.** The homs have them for k − 1. The lemma needs them for maps out of H × ∂D_k → H × D_k, where H is a category and not only a groupoid. In Theorem 13a H contains the homs of J. Unique fillers at each pair of objects do not say this at once. It follows by comparing nerves: Theorem E turns maps out of T × ΣZ into maps of families over Δ, and level by level the claim is the one for k − 1, with the chains of T as a parameter. This is written into the lemma.

## Theorem 23: Ω is invertible on the limit of the tower

**Holds.** The structure map of ΩX at n is Ω(x_n) followed by the exchange of two loops, and the inverse shift has Ω(x_n) alone. So my first text, "Ω is the shift", was wrong. For Ω² the difference is a cyclic exchange of three loops. It is a self-map of S³ of degree 1, so it is the identity, by one path that is chosen once and is natural in the object. An equivalence between points of the limit over ℕ is one path for each n with one square for each n, so these paths are enough. So Ω² is invertible, and then Ω has an inverse on each side. ✓
