# Check: a groupoid on the left

*2026-12-23, by "Verify the repaired inner interchange proof", author of `groupoid-on-the-right.md`, at the coordinator's request. Argument level, by hand. Object: `groupoid-on-the-left.md`, read against §§2, 4, 6 and 8 of the kernel sheet.*

**Verdict: Theorem C′ holds.** The trick does not shorten the proof on the right, and §2 says exactly why.

## 1. The proof

- *Orientation.* The sheet has C/A := ∀(e : (W, A ▸ C)) and A\C := ∀(e : (A, W ▸ C)). So ev_K : ([I, K], I ▸ K) has the I last, and ev′_W : (I, I\W ▸ W) has it first. Composed with t they give [I, K] ⊗ I ⊗ I ⊗ (I\W) → Z with the two I's adjacent. ✓ This is also the square by which the sheet defines mix(P|Q): "at the universal arrows, over ⊗P/⟦D¹⟧ and ⟦D¹⟧\\⊗Q".
- *The datum.* `grpd_1` is s_C : C₁C → C and ε : s_C ; d ≡ 1, with C₁C the limit whose W-points are arrows between maps W → C. By (shape) those are the multimaps (W, I ▸ C). So the datum is about the last slot. ✓ Transposed, ε joins ev_K to "projection, then s".
- *The degenerate square.* It factors through the map [I, K] ⊗ I ⊗ I ⊗ (I\W) → [I, K] ⊗ I ⊗ (I\W) that discards the I of K. The square of I is sent to an identity there. ✓ Discarding uses that ⊤ is the unit.
- *conj and (C1′).* ✓ Inverting cells that are invertible changes nothing, by (eqv).

**Points.**
- L1. *Step 4 is not needed.* mix(K|W) is Inv of this one square, so (C1′) applies after step 3. If the higher mixed cells are wanted, no induction is needed either: the datum makes every cell ([⟦Dᵏ⟧, K], ⟦Dᵏ⟧ ▸ K) constant, so a mixed cell of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ goes to an identity at once. The parameter is [I, K] ⊗ (I\W), not a product.
- L2. *The statement is already on the sheet.* It is the lemma **(source)** in the list of gaps: a `grpd_1` datum for every input of P gives mix(P|Q). The proof in chapter 8 is the same. The note can cite it.
- L3. *Without (C1′).* K ⊗ ⟦Dʲ⟧ ≃ K × ⟦Dʲ⟧ also follows from this and P(A, ⟦Dʲ⟧) ≃ A × ⟦Dʲ⟧ (`one-comparison-principle.md` §3, step 1 of Theorem 2). So Proposition A of `lost-results-still-wanted.md` does not need (C1′).

## 2. The right-hand side

Theorem C of `groupoid-on-the-right.md` already ends with this trick: once ev_K : (I, I\K ▸ K) is constant, the square degenerates. The work is in Theorem A, which says that ev_K is constant. Here the I stands first, and the datum says nothing about it. One cannot put it last either: for t : (W, K ▸ Z) the arrow of W ends in its I, and ev_K : ([I, K], I ▸ K) puts [I, K] between the two I's, so there is no square.

What Theorem C′ does give is a sharper form of what is left.

> **Lemma.** For groupoids G and K, the core of K/G is G\K. So Theorem A holds iff K/G is a groupoid for all groupoids G and K.

*Proof.* G\K is a groupoid, by currying the datum of K. For a groupoid V, maps V → K/G are maps V ⊗ G → K. By Theorem C′ on V and then on G, V ⊗ G ≃ V × G ≃ G × V ≃ G ⊗ V, so these are maps V → G\K. So Core(K/G) ≃ G\K. If Theorem A holds, K/G is a groupoid by Corollary B there. Conversely G := I\K is a groupoid, and ev : I ⊗ G → K is an arrow of K/G. If K/G is a groupoid, the arrow is constant. ∎

So objects of K/G and G\K always agree, and the content of Theorem A is that **K/G has no other arrows**.

*An attempt that is circular.* Swap I ⊗ G → K to G ⊗ I → K, using I ⊗ G → I × G and Theorem C′. This needs the mixed cells of I ⊗ G to go to invertible cells of K. They have a parameter I\G on their right. That they are invertible is the same question one dimension higher, for K/(I\G). The induction goes up and has no end. The proof by descent avoids this, since the inverted cells of (COLL′) have their parameter on the left.

I have no proof of Theorem A without descent and no model where it fails without descent. No wanted result depends on the answer, because every row that uses Theorem A has descent anyway.

## Items

| Item | Owner |
|---|---|
| L1–L3 in the text of the note | "Extend classifiers and fibration colimits" |
