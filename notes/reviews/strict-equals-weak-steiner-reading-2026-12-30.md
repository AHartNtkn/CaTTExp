# Second reading of strict-equals-weak-steiner.md

*2026-12-30, thread "Verify repaired coherence soundness proof". I did not write the note. Read at the merge of PR 4647. I read the two papers in their latest arXiv versions, and opened the source of every outside result the note uses. Nothing here rests on arXiv:2612.47110.*

## Verdict

**The note holds.** Theorem A, Proposition 4, Theorem 6, Corollary 7 and Theorem 8 are correct. I found no gap that changes a result. Six places left out a step or a citation (§3), and I wrote the missing sentences into the note.

**Both counterexamples are right**, and more of Campion's Lemma 4.13 is false than the note said (§1).

**Our soundness claims are covered.** Every place in our notes that rested on the two papers is covered by the note, for the shapes it uses (§5).

## 1. The two false lemmas

| | Campion, 2311.00200 | Chanavat, 2603.22242 |
|---|---|---|
| Version read | v1 (November 2023), the only one | v2 (April 2026), the latest |
| Correction | none on the arXiv page | none on the arXiv page |
| False | Lemma 4.13, parts (1), (2) and (3), and the image described in Lemma 4.14 | Lemma 2.49(1) |
| Printed proofs that use it | 4.15 to 4.18, Theorem 4.21 (his Theorem A), 5.7, 5.11, 5.12 (Theorems B and C) | 2.50, 2.51, 2.52, 3.13, 3.15, 3.17 and what follows |
| Is a main theorem refuted? | No | No |

**Campion.** The note's example, the suspended triangle with k = 1, satisfies the hypotheses and refutes (3). It refutes (2) as well. Suspended once more, it refutes (1) at i = 3, k = 1, and Lemma 4.14 at k = 1, l = 2. Part (4) is true if "its atoms" means the maximal ones, but then it does not give (3), which is where the printed proof goes wrong.

- *Proposition 4.15 and Lemmas 4.16 and 4.17 are true* for finite loop-free Steiner complexes, by Proposition 4 and Theorem 6 of the note.
- *For torsion-free complexes that are not loop-free Steiner complexes, his Theorems A, B and C have no complete proof that I know of.* We use none of those.
- *Not affected:* his Proposition 5.2, the case of Θ. Its proof uses suspensions and wedges, and nothing of his §4.

**Chanavat.** The lemma is false in the note's example, U = D² ∗₀ D², which satisfies his hypothesis (frame dimension 0, k = 1). Part (2) of the lemma is true. Proposition 3.28 is false too, as the note says: the coequalizer of two equal maps pt → pt is a point in presheaves of sets, and a circle in (∞,ω)-categories. His Theorem 3.29 uses it. We do not need that theorem, by Corollary 7.

## 2. What I attacked

**Theorem A.**
- *Ordered Segalification.* It is a published result (§4), with the same order.
- *Step 1.* In degree m the n-cell has m + 2 cells of dimension n−1: two are the ends, and m are new. The new basis is unital, since ∂e⁻ = ∂e⁺ gives x_{e,i} the lower rows of ⟨e⟩. It is loop-free, since a loop of <ⱼ with j ≤ n−2 would map to one in Λ.
- *From necklaces to layerings.* The index category contains necklaces with degenerate edges, and one has to see that they can be dropped. They can (§3, item 2). After that a map of necklaces is unique if it exists, and it is v ⊆ v′ with C′ ⊆ C, as the note says. Emptiness of the value depends on C only, and is monotone in the right direction.
- *Lemma 2.* The cover satisfies the hypothesis of Lurie's theorem: for y in Y the index poset has the greatest element C(y).
- *Multiplicities.* Degrees in ℕ^E could repeat an element. Steiner's Theorem 6.2 excludes it once u⁺ = u⁻ + ∂d.

**Proposition 4.** The step most likely to fail is "p ≺ q lies on a cycle, so the maximal elements have a loop of <ₖ". It is right: a step ~ stays within one set ⟨a⟩ₖ₊₁⁺, and a step ≺ between two sets gives a <ₖ a′.

**Theorem 6.** This is where both papers slipped, so I tested it directly. `tools/steiner_least_lifts.py` lists all decompositions of each cell as subcategories. It then tests, for every l ≥ k−1 and r ≤ l, that every lifting problem has a least solution. On 18 complexes, with 675 cells and 3205 lifting problems, there is no failure. Sd(x) has Euler characteristic 1 for each cell x that is not an atom. The script is independent of the author's, except that it reuses its complexes and its composition of cells.

**Corollary 7.** Presheaves on 𝒮 that are local for attachments restrict to Segal presheaves, because the square of D^m → Dⁿ along D^m → θ is a pasting of attachments. The atom of τ_d ⊗ w goes to the atom of e ⊗ w by Steiner's formula for the rows of a tensor. Boundaries ∂Dᵈ and ∅ are in 𝒮.

**Theorem 8.** The square of presheaves is a homotopy pushout:
- Precomposing keeps non-active cells non-active, so ∂θ is a presheaf. An active u keeps active cells active, and carries non-active ones to non-active ones, because two different maximal globes of θ share no element of top dimension in U.
- So in each shape the colimit splits into the part over ∂θ and the part of active cells. The fibre of the second over w is {u : w′ ≤ u}, because u is a monomorphism.
- Each ∂θ → θ is a flagged equivalence, by Theorem A for the proper subcomplexes and for θ. The globe, where this would fail, does not occur, since u is not the big cell.

I also checked that maxflow_r(U) has an edge for r = frdim U, which Chanavat states without proof: an element of dimension r in two maximal ones is an output of one and an input of the other.

## 3. What was missing in the text, now written in

1. **Two models.** Theorem A is proved for n-fold Segal spaces, and Corollary 7 and Theorem 8 use it for Segal presheaves on Θ. This needs the comparison before completion. It is Haugseng, 1604.08480, Corollary 4.2. New input (I4).
2. **Necklaces without degenerate edges** (I2). Collapsing the edges of degree 0 is a left adjoint to the inclusion.
3. **Proposition 4(2), "the two parts share no element of dimension ≥ k".** Asserted without an argument. An element in both would occur twice in a composite, against Steiner.
4. **Proposition 4(2), "closed under predecessors".** One line from Lemma 1.
5. **Theorem 6, "these layers do not decrease with i".** The reason given was too short for the one point on which Lemma 2.49(1) fails. If the layers of u and the pieces of u′ agreed only as partitions, and not in order, the lift would not be least. They agree in order, because the pieces r₁, …, r_m are composable along l inside the theta u′.
6. **Theorem 8, submolecules inherit the hypothesis.** Chanavat's Definition 2.15 prints frdim U where Hadzihasanovic's 8.1.1 has frdim V. With the latter it is his Lemma 8.1.2.

Corollary 7 now also says why the tensor is unique, which some of our notes use.

## 4. The sources

| Used | Source | Says it? |
|---|---|---|
| νΛ is freely generated by its atoms; chains of cells have no repetitions | Steiner, math/0403237, Theorems 6.1 and 6.2(iii) | Yes, for loop-free unital bases |
| ν is fully faithful; rows of an atom of a tensor; tensors of strongly loop-free bases are strongly loop-free and unital | Theorem 5.11 and Example 3.10 there | Yes |
| (I1) ordered Segalification | Barkan–Steinebrunner, 2301.08650, Lemma 2.15 and Proposition 2.16 | Yes, for reduced n-fold simplicial spaces. Their Warning 2.17 says that the order matters |
| (I1) completeness | argued in the note | Right. In lower directions the condition involves only cells of B |
| (I2) necklaces | Theorem A there | Yes |
| (I3) covers | Lurie, *Higher Algebra*, Theorem A.3.1 | Yes |
| Localizing a monoidal structure | *Higher Algebra*, Proposition 2.2.1.9 | Yes |
| (I4) two models | Haugseng, 1604.08480, Corollary 4.2 | Yes |
| Contractibility from the two projections | Campion, Lemmas 3.2, 3.3, 3.7, 3.8, Corollary 3.4 and Remark 4.20 | Yes. They do not use his §4. In Lemma 3.2 the downsets must be proper as well as nonempty (`relative-coherence.md` §7.14) |

## 5. Where our notes used the two papers

| Claim | Rested on | Covered by |
|---|---|---|
| The coherence rule is sound in (∞,ω)-categories: (D), (E) of `pseudo-vs-gray.md` Theorem 2; `lax-sc-completeness.md`; `spec-status.md` | both, and Campion 2311.00205, Corollary 3.5 | Theorem A, Corollary 7 |
| Over one globular pasting diagram, strict = weak; `object-marks.md` §8.1 | Campion, Theorem B | Theorem A. Also Campion's 5.2, which was never affected |
| Gray products of shapes are strict: F3 of `marks-soundness.md`, `kernel-soundness.md`, `shape-form-metatheory.md`, `semantics-gaps.md` (S4), `models-comparison-extensions.md` (G), `syn-pair-algebraic-gluing.md` | 2311.00205, Corollary 3.5 | Corollary 7 for flagged categories. For complete ones and for Cat_n also `gray-tensor-and-localisations.md` §4, which is not yet read (S191) |
| Relative coherence without search, `relative-coherence.md` §7.15 | Campion 4.15, 4.17; Chanavat 2.49(1), 2.50 | Proposition 4, Theorem 6 |
| Relative coherence on loop-free Steiner contexts; `limits-free-soundness.md`; `ordinary-math.md` | Campion, Theorems B and C | Theorem A |
| Relative coherence on frame-acyclic molecules; positive 2-polygraphs, regular 3-polygraphs, semisimplicial sets, in `limits-free-soundness.md`, `limits-metatheory.md`, `models-comparison-extensions.md`, `design-decisions.md`, `spec-status.md` | Chanavat 3.17, 3.35, 3.38, 3.39 | Theorem 8 |
| `unified-engine.md`, tensor comparison | neither: replaced on 2026-12-22 by an argument that does not use them | not needed |

The Rocq development and the checker cite neither paper. The spec names Campion once, for the construction of relative coherence (`spec/05-derived-constructions.md`), which Theorem 6 covers. The strict models and everything checked by machine do not depend on them.

The notes in the table that still cited the papers alone now point to the proofs. Files in `conjectures/answered/` and `archive/` are kept as they were written.

## 6. Open items

- **None for the note.**
- `gray-tensor-and-localisations.md` has not been read by a second thread. It is the step from flagged to complete categories. Ledger S191.
