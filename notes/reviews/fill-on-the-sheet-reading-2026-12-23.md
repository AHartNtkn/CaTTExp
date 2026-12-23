# Reading of (fill) on the sheet: kernel summary §§8 and 11, chapter 6 §6.8

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request (ledger S137). It checks three things against the reading of (lifting) (`lifting-form-of-detection-reading-2026-12-23.md`) and the repairs in §6 of `whitehead-by-coinduction-reading-2026-12-23.md`:*
- *that the sheet states the rule that was proved equivalent;*
- *that cube detection is derived before anything uses it;*
- *that a reader who knows only CaTT can follow the text.*

## Verdict

**The sheet states the rule that was proved, and (cubes) is derived before every use. With two corrections to the wording, a CaTT reader can follow it.**
- H-3 is the important one: the sentence in words that states assumption 10 drops a condition, and it should be fixed.
- H-2 is a small gap in the repair of G-1.
- The others each need one sentence.

## 1. The rule is the one proved

(lifting) was: Cover(gap_j(C_k f)) for all k and j, with C_k f = Core[Q_k, f]. The sheet has one map, gap(Cube(f)) : Cube(X) × ℕ → Lifts(Cube(f)), and the premise is the inverse of the projection of its image.
- Cube(X) = Core([Q, X]), and [Q, X] is the object of pairs (k, a map Q_k → X), by the first slice Q ↓ W.
- The fibre of Lifts(g) over j consists of a point y of H, a sphere l : S_j → G, and h : l ; g ≡ const y. That is G^{S_j} ×_{H^{S_j}} H.
- gap(x, j) = (g x, const x, refl), which is gap_j.
- Lifts(Cube f) is over k as well. h, composed with Cube(Y) → ℕ, puts every sphere of lifts over the k of y, so the fibre over (k, j) is the one in (lifting). ✓
- Im is the relative (−1)-image as a first structure: a point entry and one cell pr₁ ≡ pr₂ over H. Its projection is invertible iff the map is a cover. ✓

**H-1.** The identification Cube(X) ≃ Σ_k C_k(X) needs one sentence. It holds because the core of an object over the groupoid ℕ is the sum of the cores of the fibres, since every arrow of [Q, X] lies over an identification in ℕ and can be contracted. With that sentence the two statements are the same.

## 2. The repairs G-1 to G-3

- **G-2** and **G-3** are made as asked. ✓
- **G-1** uses the first structure of §3 of the companion, with the constructor d only: one map p over ℕ with p₀ ≃ g and p_{m+1} ≃ D(p_m). The construction is legal; its unfolding is proved there.
- **H-2.** The repair then claims gap_n(p_m) ≃ p_{m+n} "by induction on n". The induction convention of the companion (§3, last paragraph) gives a section of the *locus of a property*. An equivalence between two given maps is a property only once a comparison map between them is given, and none is given over ℕ × ℕ. There are two ways to close this:
  - (a) Prove the property that Proposition 2 actually uses: for all m, Cover(gap_n(p_m)) iff Cover(p_{m+n}). Both sides are loci over ℕ × ℕ, and "iff" between properties is a property. The step is Lemma 1 at p_m, with p_{m+1} ≃ D(p_m).
  - (b) Build the comparison over ℕ × ℕ from the initiality of p first, and then induct on its invertibility.

  (a) is shorter and is enough for both directions of Proposition 2.

## 3. Cube detection comes first

- In chapter 6 §6.8, (cubes) is derived right after (fill), from "gap(g) is invertible if g is" and the projection of the image of an equivalence. That is before (E′), whose proof is the first use, and before (gen), (full), (FULL-uni) and (INV-pt), which use (E′).
- In the summary, §8 lists "(cubes) (§11)" first among the derived rules, and the entry in §11 cites the read reviews.
- What rests on what (§11, item 4): the type of (fill) needs only that ℕ is a groupoid, from (effective) at ≡. So nothing before §8 depends on it. ✓
- **H-6 (ledger, fixed here).** Row S131 still said "assumption 10 is (cubes)". It now says that (cubes) is derived from (fill), with a pointer to S137.

## 4. For a reader who knows only CaTT

Chapter 6 builds the rule up step by step (Q, [Q, X], Cube, S, Lifts, gap, Im), and it explains "merely". A CaTT reader can follow it. Four places need a sentence each:
- **H-3 (needed).** Both texts say that at j = 1, "any two lifts are merely joined by a cell of type ≡". The rule says more than that: the joining cell lies over the given cell between their images in Y. Without "over the given one" the condition loses surjectivity on π₁, and it would no longer imply Whitehead's theorem. The plain statement of the assumption should not be weaker than the rule. Suggested text: "any two lifts, with a cell of type ≡ between their images, are merely joined by a cell over it". This applies to summary §8, and to chapter 6 §6.8 under *What it says*, where the same holds for the higher steps.
- **H-4.** The summary counts spheres by j (S₀ = ∅), and chapter 6 counts them by dimension (−1, 0, 1, …). Say once that S_j is the sphere of dimension j − 1.
- **H-5.** The summary's formulas use "over suc", "c over 1", "↓" and "pr" without a gloss. A note under the block would help: "pr : S ↓ W → W is the projection; 'over suc' means the entry raises the index by one".
- **H-7.** The summary says that (cubes) and Whitehead's theorem are independent ("neither gives the other"). The *Independence* paragraph gives the model where (cubes) holds and Whitehead fails (parametrised spectra), and the model where (cubes) fails (marked cells). It does not say that Whitehead *holds* in the second model, which is what "Whitehead does not give (cubes)" needs. Cite it, or say why groupoids there are spaces.

## 5. Open items

| Item | Owner |
|---|---|
| H-1 to H-5 and H-7, in the sheet's text | **done** the same day, "Check the strict inner interchange proof" |
| The rows for (fill) in the notes on soundness, coverage, the algorithm and decidability, with E-1 | "Prove the whole kernel sound" (unchanged) |
| (fill) in Rocq in place of (cubes) | "Move the formalization to Rocq" (unchanged) |

## 6. Re-check of the corrections (PR 4018)

All six points are closed in the text now on main.
- **H-2.** G-1 now proves the property "for all m, gap_n(p_m) is a cover iff p_{m+n} is", by induction on n. That property is all that Proposition 2 uses. ✓
- **H-3.** Both texts now say "joined by a cell over c". Chapter 6 adds the example ⊤ → S¹, which passes the weaker test and fails the right one. That example is correct. ✓
- **H-1, H-4 and H-5.** The sum over k, "S_j is the sphere of dimension j − 1", and the gloss of the notation are in chapter 6 and in the summary. ✓
- **H-7.** The Independence paragraph now says that Whitehead's theorem holds in the marked-cells model. The summary cites `whitehead-and-cells.md` §§1 to 3. ✓
