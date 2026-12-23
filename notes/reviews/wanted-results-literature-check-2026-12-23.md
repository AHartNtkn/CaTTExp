# Check: `wanted-results-literature-compared.md` §§2–3 (PR 3649, S125) and Proposition D of `groupoid-on-the-right.md` §9 (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. The sample of §4 rows was not done in this pass.*

## Verdict

- **Proposition D: the idea is right, but the proof has a gap (D-1)** in passing from each fixed i to the family over ℕ that (cells) needs.
- **The first use in §2.2 does not need Proposition D (D-2).** Lax and pseudo transformations agree into an (∞,1)-category by the datum, (tensor) and (C1′). So only the second use, that C/A is an n-category, rests on D.
- **§3.1 and §3.3 hold as sketches**, with the points the author lists and one more for §3.1 (S-1).
- **§3.2 needs one repair** (S-2). The full image needs a monic map, and K → Act need not be monic.
- **"No row needs a removed rule"** holds once D-1 is repaired. Without that repair, the second use of §2.2 rests on an unread and incomplete derivation.

## Proposition D

*Claim.* If C has `grpd_k`, then the top cell of t : (X, ⟦Dʲ⟧, Y ▸ C), j ≥ k, is invertible in its gap.

- **The reduction to X = ⊤** is right. Cells of X\C in the last slot are cells (X ⊗ W, Dʲ ▸ C), and currying preserves Inv.
- **The reduction to E\C → ⟦Dʲ⟧\C** is right. Its W-points are (E, W ▸ C) → (Dʲ, W ▸ C), so it is an equivalence iff the top cell is invertible for every Y = W.
- **Steps 2 and 3, for a fixed external i,** are right. By (tensor) a map ⟦Dʲ⟧ ⊗ ⟦Dⁱ⟧ → C is a plain cell of C for each pair (a, b) of cells. The pairs (top, b) have dimension ≥ k, so they are invertible by the datum at Y = ⊤. An arrow into the finite limit C/⟦Dⁱ⟧ whose components are invertible is invertible, by induction on its entries.
- **Step 1, Theorem C, in both orders.** Theorem C is stated as (W, K ▸ Z) with the groupoid on the right. Step 1 also commutes V past ⟦Dʲ⟧ with V on the left, so it uses the mirror form K ⊗ W ≃ K × W. Cite it, or derive it by the same proof.

**D-1, the gap.** (cells) needs Inv(Cell(m)) as **one** map over the internal ℕ. Step 1 says that "the locus of the i where it holds contains 0 and is closed under successors", but steps 2 and 3 are an argument for each external i. Step 3 inducts on the entries of the finite limit C/⟦Dⁱ⟧, and that limit is not finite for an internal i. A successor step is not given, and it is not routine. ⟦D^{i+1}⟧ = Σ⟦Dⁱ⟧, so C/⟦D^{i+1}⟧ is built from the homs of C, not from C/⟦Dⁱ⟧. The locus is for one fixed C, so it cannot use a hypothesis about another object.

*A route that may repair it (not checked).* Avoid the family over i by an external induction on k. Use Lemma G of `k-core-by-classifier.md` (read): C has `grpd_k` iff R(C) has `grpd_{k−1}`.
- At k = 1 the statement is Corollary B.
- An arrow between core points of C/Y is (I, Y ▸ C) = (Y ▸ I\C) over its ends. So R(C/Y) is a fibre of (I\C)/Y over the core points.
- This reduces "C/Y has `grpd_k`" to the same statement at k − 1, for the left-residual analogue of R(C). That analogue has `grpd_{k−1}` by the mirror of Lemma G.

This needs the mirror of Lemma G, and the relative form over the core points. Owner: the author of `groupoid-on-the-right.md`.

**D-2, the first use of §2.2 needs only the datum.** The square of a multimap (A, W ▸ C) at arrows a, w is its restriction to (I, I ▸ C). By (tensor) that is a plain 2-cell of C, the image of the top cell of I ⊗ I. For families it is (V, I ⊗ I ▸ C), with V on the left. So it is invertible by the datum at k = 2 in the last slot, and Proposition D is not needed. With (C1′) at n = 2, maps A ⊗ W → C are then maps A × W → C. **So "lax = pseudo into an (∞,1)-category" holds now.** Only "C/A is an n-category" rests on Proposition D. §2.2 should say this.

*Correction (later the same day).* The conclusion of D-2 holds, but the argument above was too quick. To plug a generic arrow of W into (A, W ▸ C), one has to put either W/⟦D¹⟧ between the two disks, which is not a shape, or ⟦D¹⟧\W to the right of them, and then the datum does not apply without Proposition D. The proof that works probes A only, with a groupoid V of parameters: Theorem 11 of `literature-rows-written-out.md` §6, read and agreed in `proposition-d-by-induction.md` §3.

## §3 sketches

**§3.1, the walking ω-equivalence.** The form is right. Each family of entries is one entry whose source is the fixed object Σ_{w ∈ W} D_{|w|+1} over ℕ, and every target is X, so it is first. The conditions of type ≡ on whole spheres are cell entries between multimaps out of ∂D_{n+1}. The author lists three points left to check, and I agree with them, especially the order: d_{wl} should compare d_w ; g_{wl} with 1, and d_{wr} should compare g_{wr} ; d_w with 1. The sketch writes "d_w composed with g" for both. **S-1 (one more point).** The three maps of families (swap, composite, degeneracy) are defined "by recursion on ℕ, carried up by suspension". That needs Σ as a map of families over suc, acting on the objects of maps between fibres. It comes from D's own structure (s, t and c), but it should be written once, since every later line uses it.

**§3.2, a category from hom-sets.** Steps 1, 2 and 4 are right. Step 4 is the Yoneda argument for sets, and the homs of Act are sets because the H(k″, k′) are. **S-2.** Step 3 takes the full image of K → Act. (img) has the premise that g₀ : K → Core(Act) is monic, and here it need not be: if H has an invertible element between k and k′, then H_k ≃ H_{k′}. "Hits every object merely" is what (img) gives only under that premise. *Repair:* first replace K by its image in Core(Act), the (−1)-truncation of K → Core(Act) as a map of groupoids (`trunc` relative, sheet §9). That image is monic, and the rest goes through. Its objects are the completion, as the note says.

**§3.3, lax functors into 2-categories.** It holds.
- The carrier X with `grpd_3` in a first signature is allowed.
- u has source A₀, which is fixed. m is a cell entry u ∘ src → u ∘ tgt between multimaps (A₁ ▸ X). c is a 2-cell between parallel 1-cells over A₂. The laws are cells of type ≡ over A₃ and A₁, which is right because 3-cells of X are invertible.
- The sources are groupoids, so the entries respect the invertible cells of A without further data.
- The two checks are right: monads at A = ⊤, and enriched categories at the indiscrete A on S (Bénabou).

## "No row needs a removed rule" (§2.7, §2.2)

The rules removed or refused are: the graded target clause of `mix`, use_k at a gap that is not the last, `linv_p`, V_d(F), (CONN), (G-abs), the tests at a generic point, the last source X ⊔ Y, `grpd_k` on an operation, (DESC_{k+1}) at a directed cell, and a coinductive target in a first entry.
- Only use_k at an inner gap is asked for, by §2.2's second use, and that rests on Proposition D (D-1).
- The coinductive first entry of §2.1 is avoided by §3.1.
- B30 (§2.3) asks for a wider clause, not a removed one.

So the claim holds once D-1 is repaired.

## Items

| Item | Owner |
|---|---|
| D-1 (the family over ℕ in Proposition D), and the mirror of Theorem C | the author of `groupoid-on-the-right.md` |
| D-2 (§2.2: the first use needs only the datum), S-1, S-2 | the author of `wanted-results-literature-compared.md` |
| The sample of ten "derivable" rows of §4 | not done in this pass |
