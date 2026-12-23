# A groupoid on the left commutes with everything

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. It answers point A-1 of `reviews/colimits-fibre-by-fibre-check-2026-12-23.md`, which Proposition A of `lost-results-still-wanted.md` needs for k ≥ 1. This is the mirror of Theorem C of `groupoid-on-the-right.md`. Argument level. **Checked, and it holds** (`reviews/groupoid-on-the-left-check-2026-12-23.md`; points L1–L3 are applied below). The statement is already on the sheet as the lemma (source) in the list of gaps, with the same proof in chapter 8 (L2). The conventions are those of that note: maps W → [I, C] are maps W ⊗ I → C, and maps W → I\C are maps I ⊗ W → C. A groupoid is defined by the datum that C → [I, C] is an equivalence, a statement about the last slot.*

## 0. Outcome

> **Theorem C′.** Let K be a groupoid. Then every t : (K, W ▸ Z), that is t : K ⊗ W → Z, has invertible mixed cells. With (C1′), K ⊗ W → K × W is an equivalence. In particular K ⊗ ⟦Dʲ⟧ ≃ K × ⟦Dʲ⟧, which needs no (C1′): it is P(A, ⟦Dʲ⟧) ≃ A × ⟦Dʲ⟧ of `one-comparison-principle.md` §3, step 1 of Theorem 2 (L3).

**The proof is shorter than the one on the right.** It uses the groupoid datum directly, together with conj and (C1′). It needs no Theorem A, no (COLL′), no (coll), no descent, and no (gen) or (img). With the groupoid on the left, the K-arrow enters through [I, K] ⊗ I → K, which is the slot the datum speaks about. On the right, the K-arrow has to enter through I ⊗ (I\K), and that is why the right-hand proof needs Theorem A (Lemma A1).

## 1. Proof

1. *The universal mixed cell.* A mixed cell of t pairs an arrow of K with an arrow of W. Present it through the two evaluations whose I's sit next to each other:
   - ev_K : ([I, K], I ▸ K), that is [I, K] ⊗ I → K, the arrow of K in the last slot;
   - ev′_W : (I, I\W ▸ W), that is I ⊗ (I\W) → W, the arrow of W in the first slot.

   Then t ∘ (ev_K ⊗ ev′_W) : [I, K] ⊗ I ⊗ I ⊗ (I\W) → Z, and its restriction to the middle I ⊗ I is the square □_t = sq(t; ev_K, ev′_W). This is the mirror of `groupoid-on-the-right.md` §5, Theorem C, where ev_W sat on the left and ev_K on the right.
2. *The datum.* K is a groupoid, so the constant map K → [I, K] is an equivalence. Transposed, ev_K is joined by a cell of type ≡ to [I, K] ⊗ I → [I, K] → K, the projection followed by the source.
3. *Degenerate square.* Replacing ev_K along that cell joins □_t to a square that is degenerate in its first direction, and such a square is invertible. By conj (induction on the cell of type ≡, one instance of the coherence rule), □_t is invertible.
4. *(C1′).* mix(K|W) is Inv of the one square □_t, at the parameter [I, K] ⊗ (I\W), not a product (L1). K × W is K ⊗ W with its mixed cells inverted. They are already invertible, so K ⊗ W → K × W is an equivalence. ∎

## 2. Checks

- *Not circular.* Steps 1–3 use only the datum of K, so no statement about I\K is involved. (C1′) and conj are kernel rules. Nothing about fibrations is used.
- *Duality.* The total dual D of `kernel-soundness.md` S.3 keeps the order of ⊗ and sends the datum to itself with the ends of I exchanged. So the D-image of this proof is the same theorem. The op and co duals reverse ⊗ and exchange the two theorems. They break only at descent, and the right-hand proof uses descent while this one does not, so neither proof is the formal mirror of the other. This one is a direct proof.
- *Where the groupoid is used:* only in step 2. For K = I the theorem fails: I ⊗ I has a non-invertible square.

## 3. Uses

- **Proposition A of `lost-results-still-wanted.md`, step 3, for k ≥ 1:** S ⊗ ⟦Dʲ⟧ ≃ S × ⟦Dʲ⟧ for a groupoid S on the left (point A-1 of the check). Closed by Theorem C′.
- With Theorem C, a groupoid on either side of ⊗ makes ⊗ into ×. So `gen-from-cells.md` §2 can list K ⊗ X and X ⊗ K for every groupoid K and X ∈ 𝒞.
