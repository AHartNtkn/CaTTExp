# Reading of A.3 (same fibrations over J and W) and B.1 (density from slices)

*2026-12-22, ledger S64(c⁗)(ix). By "Check kernel derivations and research answers". Subject: `density-partial-results-check-2026-12-22.md` A.3 and B.1 (PR 2187). By hand, argument level. Notation as there: v : J → W is monic, every globe lifts, and v is fully faithful with parameters and detects equivalences of fibrations (r6's known result).*

## Verdict

| Claim | Answer |
|---|---|
| A.3, the two errors in the old proof of (c) | **Both right.** I recomputed the D² example. |
| A.3, the repair: Fib(W) ≃ Fib(J) for W of finite dimension | **Right in outline.** Three points must be written out (Q1–Q3). Q1 changes the construction as stated: the families to invert must be indexed over J. |
| B.1, density for W follows from density for the slices W / y | **Right**, with one step to add (Q4) |

r6 can list (c) for finite-dimensional W as a sketch once Q1 is applied. B.1 is a correct reduction. It does not by itself make density easier: W / y has the same dimension as W.

## 1. The two errors

- *Detection is not extension.* This is right. Conservativity over J says nothing about maps out of J.
- *The D² example.* B has objects 0 and 1, arrows f, g : 0 → 1, and α : f ⇒ g, with E = B.
  - The fibre of the free fibration over 1 has the objects (0, f), (0, g) and (1, 1).
  - Hom((0, f), (1, 1)) has the objects (f, 1) and (g, α), and a 2-cell between them coming from α.
  - Inverting the cocartesian arrows c_f = (f, 1) and c_g = (g, 1) leaves the endomorphism m = (g, α) ∘ c_f⁻¹ of the one remaining object, with a non-invertible 2-cell between 1 and m.
  - The fibre of E over 1 is a point. So the localisation at arrows alone is wrong, as the note says.

## 2. The repair

**What is right.**
- Pushouts of cocartesian fibrations along preserving maps are computed on totals, and they commute with base change. So collapsing a transport-closed family of vertical n-cells is a fibrewise operation. Collapsing along Dⁿ → Dⁿ⁻¹ inverts the cells, since the walking invertible n-cell is contractible.
- *Presentation over J.* p : L(E) → E, s : E → L(E), p s = 1, and the lax unit η : 1 ⇒ s p. After inverting the components of η, the cells of every dimension, η becomes invertible, so R(E) ≃ E.
- *Restriction.* L_W(E)|_J = L_J(E), because v is fully faithful with parameters: arrows v(p e) → v j are arrows p e → j. Pushouts commute with restriction, by DESC-univ.
- *Full faithfulness of restriction.* The argument by detection is right, given Q3.

**Q1. The families over W must be indexed over J. This changes the construction as stated.**
- The note says "R(E) is L(E) with the universal cells inverted", and it forms R_W from E → J → W in the same way. But η is defined only over J, because there is no E-fibre at a point of W outside J. So "the universal cells of L_W(E)" has no definition of its own.
- *The fix.*
  - Let Z_n → J be the object of n-dimensional components of η, formed in R^{n−1}_J(E). For n = 1 these are the arrows (e, f) → (f_! e, 1).
  - Because R^{n−1}_J = R^{n−1}_W|_J, this gives a family Z_n × Dⁿ → R^{n−1}_W(E) over J → W. Extend it by item 8 to L_W(Z_n) × Dⁿ, and collapse.
  - Restricted to J this is L_J(Z_n), by full faithfulness again. So R_W|_J = R_J holds at every level only if R_J is defined with the same families L_J(Z_n). Define R_J that way.

**Q2. Termination and the descent of η.** These need to be said.
- *Why finitely many levels suffice.* The η-components that are not invertible come from non-invertible cells of the base inside the squares. At a vertical cell with an identity square, the naturality cell of η is the cell of transport, which is invertible. If the cells of W, and so of J, are invertible above level d, then the components of η above level d + 1 are pastings of invertible cells. Then R is a finite term. The note says only "the localisations are done one level at a time".
- *η descends to R(E) as a lax transformation.* η is a map L(E) ⊗ I → L(E), and – ⊗ I preserves pushouts. The cell sent to each collapsed family ⊗ I is the next level's component of η, which is inverted at the next stage. This is why all levels up to d + 1 must be inverted, not just the arrows.

**Q3. The map L_W(F|_J) → F inverts the families.** They go to the η-data of the fibration F over W, which is invertible because F is a cocartesian fibration. With this, R_W(F|_J) → F exists, it is an equivalence over J by the presentation, and so it is one by detection.

With Q1–Q3, **(c) holds for W of finite dimension, at sketch level.**

## 3. B.1

**What is right.**
- J ↓ W = J ×_W [I, W] → W, by the target, is the free cocartesian fibration on v, and W ↓ W is the one on 1_W. The map between them is preserving, and its fibre at a groupoid point y is J / y → W / y. So Lemma D⁺ gives J ↓ W ≃ W ↓ W when those fibres are equivalences.
- (j, f : v j → w) ↦ (w, j) is a preserving map J ↓ W → W × J. Its cocartesian arrows only move w. Transported to W ↓ W, it corresponds to a map s : W → J.
- *Density for the slices suffices.* J / y → W / y is the pullback of v along W / y → W. So it is monic and every globe lifts: a globe of W / y is a globe of W with cells to y, and its lift comes by pullback. So density for objects of the form W / y gives the hypothesis. The dual reduction to x ↓ W ↓ y uses (Det°) on top.

**Q4. That s is a section must be shown.**
- The image of (w, 1_w) is some (s w, f_w : v s w → w), with (v s w, f_w) ≃ (w, 1_w) in W / w. So f_w is invertible at each groupoid point.
- f is the arrow component of the composite W → W ↓ W ≃ J ↓ W → [I, W], so it is a cell v s ⇒ 1_W.
- It is invertible at points, hence invertible by (INV-pt). So v s ≃ 1, and v, being monic, is an equivalence.
- The note says only "which is a section of v". The step is easy, but it uses (INV-pt) and should be written.

**What B.1 gives.** It reduces density to objects with a lax terminal point 1_y, which lifts to J. The dimension does not drop, so this is a reformulation rather than progress, as the note's B.2 and B.3 also find. It is still a useful normal form for the researcher prompt, since it is the most general statement in fewer cases.

## 4. Items and owners

- Q1–Q3 go into A.3; Q4 goes into B.1. Owner: "Verify coherence for homwise Steiner diagrams", the author.
- Density itself: as in the note's C.2.
