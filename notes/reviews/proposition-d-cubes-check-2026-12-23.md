# Review: the new proof of Proposition D (`groupoid-on-the-right.md` §9)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. I read §9 on its own first, and compared it with the other reading only afterwards (§4). Argument level.*

## 0. Verdict

**The strategy is right, and it does not use the relative lemma** (G_rel(1) of `proposition-d-by-induction.md`, a relative Corollary B) anywhere, either stated or hidden. Every relative statement in the proof is over ℕ, over the locus L ⊆ ℕ, or over a groupoid V over ℕ. Over a groupoid base every cell of the base is invertible, so the relative datum is the absolute one (§2). Cubes are what make the step go from i to i + 1 on the same object: C/Q_{i+1} = (C/Q_i)/I, because Q_{i+1} ≃ I ⊗ Q_i.

But two things do not hold as written.

| | Where | What | Repair |
|---|---|---|---|
| **E-1** | steps 2 and 3 | The proof needs **families over ℕ whose fibres are the right cotensors** C/Q_i and C/D_i, with all their cells. Their W-points are maps from the fibrewise Gray tensor W ⊗_ℕ Q. The sheet gives no such object. The lax pullback Q ↓ W = Q ×_ℕ W is a product, not a tensor, and the sentence on tensor sources allows (K⃗, Y, K⃗′) with K fixed, not K varying over ℕ. Step 4 is not affected: (cells) is tested at groupoid parameters, where D ×_ℕ V ≃ V ⊗_ℕ D by Theorem C′. But step 2 applies Lemma D1 to U_L as a whole, and that needs its non-invertible cells | construct the family, or add a source (§1). This is a genuine gap: without U the locus L of step 2 has nothing to range over |
| D-a | Lemma D1, last sentence | "For k-cells use this at [D^{k−1}, T]" puts the inputs in the wrong order. [D^{k−1}, T/I] has W-points (W, D^{k−1}, I ▸ T), and its arrows have the new input on the left of D^{k−1}. A k-cell, though, is D^{k−1} ⊗ I with its ends collapsed, so the new direction is on the right | use the left cotensor. D^{k−1}\(T/I) ≅ (D^{k−1}\T)/I, since both have the W-points (D^{k−1}, W, I ▸ T). A k-cell of T/I is then an arrow of the limit (D^{k−1}\T)/I with collapsed ends, and the [φ, m] argument applies there. The components are invertible: the lower cells are identities after the collapse, and (top, 0), (top, 1), (top, i) have nothing to their right. Or argue through the iterated homs of T/I, which are commas of the homs of T. Either way the lemma holds |

*Updated after the comparison (§5): E-1 is closed by the other reading's W-2, a last structure from the present rules, and the proposed source is withdrawn.* So Proposition D holds at argument level, with the write-ins. Everything else checks, step by step (§2).

## 1. E-1 in detail

**What is needed.**
- Step 2 needs an object U → ℕ whose fibre at i is C/Q_i, so that its W-points over w : W → ℕ are maps out of W ⊗_ℕ Q.
- It then needs the locus L ⊆ ℕ of the datum, which is a sub-object of ℕ defined from U.
- Finally it needs U_L/I, which is the family of the C/Q_{i+1}.

Step 3 needs the same for D, and C/D → C/Q has to be monic as a map over ℕ.

**Why the sheet does not give it.**
- *[D, X] of §8* is ∀(q : W → ℕ, e : D ↓ W → X), with D ↓ W = D ×_ℕ W. That is the cotensor on the other side, and in product form. Its W-points are not the maps W ⊗_ℕ D → X unless W is a groupoid. That is enough for Cell(X) = Core([D, X]), and so for step 4, but not for step 2.
- *Tensor sources (§6)* read a map out of K⃗ ⊗ Y ⊗ K⃗′, with the K fixed objects over Γ, as an entry from a list. Q is not fixed in that sense, because it varies with the point of ℕ under Y.

**Repairs.**
1. *A fibrewise tensor source, over a groupoid.* For a groupoid P, an entry w : Y → P and a fixed K → P, allow the source Y ⊗_P K := (Y ⊗ K) ×_{P×P} P, and the same on the other side. Then U := ∀(W; w : W → ℕ; e : (W ⊗_ℕ Q ▸ C)).
   - *Why it is sound:* over a groupoid, Y ↦ Y ⊗_P K preserves the colimits of Y over P, because it is fibrewise Y_p ⊗ K_p and colimits over a groupoid are fibrewise. So the reason the sheet gives for last entries applies unchanged.
   - *Should it exist (standard 14)?* It is the tensor-source sentence over a groupoid base instead of over ⊤. So it is a case of the extension X.N combined with tensor sources, not a new kind of entry.
   - The author should check whether the extension X.N with a suitable N already gives it. I did not find a way: the lax pullback is a product.
2. *Avoid U.* Prove the step i → i + 1 for maps rather than for a family. That has to quantify over parameters at one internal i, and that is where D-1 of the first proof failed. So I do not recommend it.

## 2. The steps that hold

- **The reductions.** X\C has the datum (cells in the last slot), so X = ⊤. Lower cells curry, so j = k. Then "C/Y has the datum for every Y" is the claim. ✓
- **Lemma D1** holds, with D-a. The three components are cells of T with nothing to their right, so the datum applies. T/I is a limit, by (arrow) at j = 0: T/I = ∀(W; p, q : W → T, r : p → q). An arrow into a limit with invertible components and filler is invertible, by (unit→). ✓
- **Lemma D2.**
  - The universal k-cell of M is |c| in N.
  - c lifts, because M → N is monic.
  - C_kM → C_kN is monic, because cotensors preserve monos. So |c| ≡ u in M. ✓
- **Step 1.**
  - Q is a first structure over ℕ: Q₀ = ⊤, and the step (X, I ▸ X) lies over suc.
  - I ⊗ – is a left adjoint (to I\–), so I ⊗ Q is the initial algebra of the same recursion, starting at I.
  - So both i ↦ I ⊗ Q_i and i ↦ Q_{i+1} satisfy F(0) = I and F(i+1) = F(i) ⊗ I, the second by associativity of ⊗. So they agree. ✓
- **Step 2, given U.**
  - L is a locus, because the datum is a property, and L ⊆ ℕ is a set.
  - *No relative lemma:* every cell of L of dimension ≥ 1 is invertible. So the datum of U_L as an absolute object is the datum of its fibres, since the cells of U_L lie in the fibres. Lemma D1 is applied to the absolute object U_L.
  - (U_L)/I lies over L/I ≃ L (step 3, first bullet). Its fibre at i is (C/Q_i)/I, because the cotensor preserves the pullback.
  - By step 1, (C/Q_i)/I = C/Q_{i+1}, with W-points (W, I, Q_i ▸ C).
  - The fibres have the datum, by Lemma D2 at the fibre inclusions. That gives L → L over suc, and then a section of L → ℕ. ✓
- **Step 3, given the families.**
  - G → [D_i, G] is invertible for a groupoid G, by induction on i, since [I, G] ≃ G.
  - D_i → ⊤ is epi, because the ≡-cells between constant maps form maps into the groupoid x ≡ y.
  - The closure properties hold:
    - ⊔ gives products of monos;
    - pushouts give pullbacks of monos;
    - – ⊗ I works because C/(A ⊗ I) = (C/I)/A;
    - composition is clear.
  - D_{i+1} is the pushout of D_i ⊗ I along D_i ⊔ D_i → ⊤ ⊔ ⊤ (proof notes of the free arrow, §4). "For all i at once" is the locus argument of step 2 again. ✓
- **Step 4.**
  - (cells) on the sheet tests Cell(f) = Core([D, f]). So the parameters are maps D ×_ℕ V → –, for a groupoid V over ℕ.
  - By Theorem C′ (no (C1′) for disks) and Theorem C, D ×_ℕ V ≃ V ⊗_ℕ D, and V moves to the left of ⟦Dᵏ⟧ and of E.
  - The resulting k-cells of C/D_i, with the parameter V on the left, are invertible, by the datum of the family C/D from step 3. That datum again needs E-1.
  - Maps out of E are the k-cells with an invertible top cell, by the first property of E with a side input (structures in multimaps). ✓

## 3. Other points

- "By (tensor)" in Lemma D1: (tensor) is now derived (sheet §11), so this is a name only.
- No rule that has left the sheet is used.

## 4. Comparison with the other reading

When I finished, the other reading (by "Review the conservativity reduction proof") was not yet in the repository; `reviews/groupoid-on-the-right-check-2026-12-23.md` is the earlier review of §§1–8. I will compare when it is merged, first on E-1.

## 5. After the comparison: E-1 is closed by W-2, and the proposed source is withdrawn

*Added the same day, after the other reading (`reviews/proposition-d-by-cubes-check-2026-12-23.md`, PR 3698).* That reading saw the same problem (its W-2) and gives a last structure from the present rules. I checked it clause by clause against the table of places (sheet §6).

**The cotensor by the diagonal.**
```
C′  :=  ∀( W;  w : W → ℕ × ℕ;  e : (ℕ ↓ W ▸ C) )        ℕ ↓ W along n := Δ : ℕ → ℕ × ℕ and the entry w
```
- *Entry w:* it starts from W, and the target is fixed. ✓
- *Entry e:* it starts from the extension W.N = ℕ ↓ W, which since PR 3679 is allowed along any map n. Its target C is fixed. ✓
- ℕ × ℕ is a groupoid, so ℕ ↓ W = W ×_{ℕ²} ℕ, the part of W over the diagonal.
- So a map Z → C′ over w : Z → ℕ² is a map Z ×_{ℕ²} ℕ → C, and the fibre at (i, j) is C^{Id(i, j)}.

**The family.**
```
U  :=  ∀( W;  q : W → ℕ;  e : (W, Q ▸ C′);  c : e ; π ≡ (q ⊗ p_Q) )
```
- *Entry q:* it starts from W, and ℕ is fixed. ✓
- *Entry e:* the sources are (W, Q), with W the carrier and Q fixed, an object over Γ. The target C′ is fixed. ✓
- *Entry c:* it is a cell of type ≡. It counts by the type of its ends, (W, Q ▸ ℕ × ℕ), which is a last entry. Its terms may use q, because "the terms u and v are any terms". ✓
- ℕ ⊗ ℕ ≃ ℕ × ℕ, since ℕ is a groupoid (Theorem C′).

**What it classifies.**
- A W-point is q together with a map W ⊗ Q → C′ over (q, p_Q). By the property of C′, that is a map (W ⊗ Q) ×_{ℕ²} ℕ → C, which is a map out of W ⊗_ℕ Q.
- For W over a point i, this is W ⊗ Q_i. Equality on ℕ is decidable, so Q ×_ℕ {i} is a summand of Q, and W ⊗ – preserves coproducts.
- So the fibre of U at i is C/Q_i, with all its cells. The same construction with D in place of Q gives the family of the C/D_i in step 3. ✓

**Verdict.** E-1 is closed by W-2, from the present rules. **The source Y ⊗_P K proposed in §1 is withdrawn:** it is not needed, and by standard 14 it should not be added. The two readings now agree. Proposition D holds at argument level, once the write-ins are made: W-1 to W-4 of the other reading, with W-2 written as above, and D-a of §0 here.
