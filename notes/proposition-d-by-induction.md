# Proposition D by induction on k: how far it goes

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request, after D-1 of `reviews/wanted-results-literature-check-2026-12-23.md`. Argument level. **Superseded** by the proof by cubes in `groupoid-on-the-right.md` §9, read in `reviews/proposition-d-by-cubes-check-2026-12-23.md`. The relative route below is dropped, and its outbox prompt is withdrawn unsent. §1, the reformulation as the datum on the left, still stands. The statement is Proposition D of `groupoid-on-the-right.md` §9: if C has `grpd_k`, then the top cell of t : (X, ⟦Dʲ⟧, Y ▸ C), j ≥ k, is invertible in its gap. Lemmas F and G are those of `k-core-by-classifier.md` §1, as corrected (P-1 of `reviews/k-core-by-classifier-second-reading-2026-12-23.md`). Throughout, [K, Z] := Z/K, with W-points (W, K ▸ Z), and K\Z has W-points (K, W ▸ Z).*

*Added later the same day:* `groupoid-on-the-right.md` §9 has a new proof of Proposition D, by induction on cubes instead of k (unread). It does not need the missing lemma of §3.

## 0. Result

- **The statement is true in C**, so there is no counterexample (§4).
- **It reduces, with no family over ℕ, to one statement G(k): σ′ : ⟦Dᵐ⟧\C → ⟦Dᵏ⟧\C is invertible, for m = k − 1** (§1). This is the datum read with the disk on the *left*.
- **G(k) reduces in turn to a relative form of itself at k − 1** (§2). The induction closes once the relative statement has a base case at k = 1 (§3). That base case is a relative form of Corollary B, which I have not proved.
- **So the repair is not complete.** What is missing is one lemma, stated in §3. Everything else is written out here, and (cells) is used only inside Lemma F, as one map over ℕ.

## 1. Everything follows from G(k)

> **G(k).** Let C have `grpd_k`, k ≥ 1, and m := k − 1. Then σ′ : ⟦Dᵐ⟧\C → ⟦Dᵏ⟧\C, restriction along the collapse ⟦Dᵏ⟧ → ⟦Dᵐ⟧, is invertible. (For m = 0, ⟦D⁰⟧\C = C.)

The W-points of σ′ are (⟦Dᵐ⟧, W ▸ C) → (⟦Dᵏ⟧, W ▸ C). So G(k) says that a k-cell with an input W to its right is degenerate, at a generic W. That is Proposition D at X = ⊤ and j = k, and every j ≥ k follows by currying the lower cells. Conversely:

**Proposition D from G(k).**
- *Y.* ⟦Dʲ⟧\(C/Y) ≅ (⟦Dʲ⟧\C)/Y, since both have the W-points (⟦Dʲ⟧, W, Y ▸ C). Under this identification σ′ for C/Y is σ′_C / Y, and (–)/Y preserves equivalences. So C/Y satisfies G(k).
- *X.* X\– commutes with both residuals in the same way.
- *Every gap.* The top cell of t : (X, ⟦Dʲ⟧, Y ▸ C) is a top cell of (⟦Dʲ⟧, Y ▸ X\C), and X\C has `grpd_k`, by the remark at the start of §9 of the note.

So **C/Y has `grpd_k` iff the datum holds on the left**, and G(k) is the whole content of Proposition D. No family over i appears.

## 2. G(k) from a relative statement at k − 1

Apply Lemma F to σ′ : Z := ⟦Dᵐ⟧\C → Z′ := ⟦Dᵏ⟧\C.

**Cores.** A V-point of ⟦Dʲ⟧\C, for a groupoid V, is a map ⟦Dʲ⟧ ⊗ V → C. By Theorem C′ of `groupoid-on-the-left.md` (groupoid on the left, no (C1′)) together with Theorem C, ⟦Dʲ⟧ ⊗ V ≃ ⟦Dʲ⟧ × V ≃ V ⊗ ⟦Dʲ⟧. So C(σ′) is C(σ), with σ : [Dᵐ, C] → [Dᵏ, C] the datum's own map, which is invertible. ✓

**Arrows.** [I, ⟦Dʲ⟧\C] ≅ ⟦Dʲ⟧\(C/I), since both have the W-points (⟦Dʲ⟧, W, I ▸ C). Let q : C/I → C × C be the ends. Then
```
R(⟦Dʲ⟧\C)  =  C(⟦Dʲ⟧\C)²  ×_{(⟦Dʲ⟧\C)²}  ⟦Dʲ⟧\(C/I),       where (⟦Dʲ⟧\C)² = ⟦Dʲ⟧\(C²)
```
So R(σ′) is invertible iff **σ′ is invertible relative to q**, over the core points:
```
(R)     ⟦Dᵐ⟧\(C/I)  →  ⟦Dᵏ⟧\(C/I) ×_{⟦Dᵏ⟧\(C²)} ⟦Dᵐ⟧\(C²)       is invertible
```
The base points are j-cells of C, which are not core points of C. So (R) does not reduce to R(C) and Lemma G. **This is why the statement has to become relative.**

**q has the relative `grpd_m` datum.** A cell of C/I of level ≥ m whose image under q is an identity is invertible, at level m in the vertical sense (sheet §6, *Abbreviations*). By the decomposition in the proof of Lemma G (P-3: [I, C] → C × C is a two-sided fibration), such a cell is a cell in a fibre Hom_C(x, y), and its top is a plain (m+1)-cell of C, the image of the top cell of ⟦Dᵐ⟧ ⊗ I. That cell is invertible by the datum of C. A cell of a fibre that is invertible in the fibre is invertible. ✓

So G(k) follows from:

> **G_rel(m).** Let q : H → B have the relative `grpd_m` datum, m ≥ 1. Then for every k′ ≥ m + 1, σ′_q : ⟦D^{k′−1}⟧\H → ⟦D^{k′}⟧\H ×_{⟦D^{k′}⟧\B} ⟦D^{k′−1}⟧\B is invertible.

That is, G(k) at k′ = k follows from G_rel(k − 1) applied to q.

**The relative step: G_rel(m) from G_rel(m − 1), for m ≥ 2.** The same argument works over B. It uses Lemma F relative to B. Its proof is Lemma F's in the slice over B: Cell and (cells) are applied to the map over ⟦D^{k′}⟧\B, and that map is invertible iff it is so after pullback. The steps are:
- the cores, by Theorem C′ as above;
- the arrows, by [I, ⟦Dʲ⟧\H] = ⟦Dʲ⟧\(H/I) and the map H/I → (H × H) ×_{B×B} B/I;
- this map has the relative `grpd_{m−1}` datum, by the two-sided fibration decomposition in the slice, which holds because B/I → B × B is one too.

So **G_rel(m − 1) ⟹ G_rel(m)** for m ≥ 2, and the absolute G(k) is G_rel(k − 1) at q : C/I → C². Each step uses Lemma F once, so the family over ℕ is inside (cells), as one map, as the coordinator asked.

## 3. k = 2 is done; what is missing for k ≥ 3

**k = 2 holds by `literature-rows-written-out.md` §6.** I read Theorem 11 and Corollary 12 there, and agree.
- *Theorem 11* (A\ᵐC ≃ A\C for C with `grpd_2`) is right. The cores agree by Theorem C. For arrows, the generic arrow of A is (A/⟦D¹⟧, ⟦D¹⟧ ▸ A), whose parameter is on the left. So the mixed cells against ⟦D¹⟧ are top cells of (V, A/⟦D¹⟧, ⟦D¹⟧ ⊗ ⟦D¹⟧ ▸ C), in the last slot, and they are invertible by the datum. (prod) at n = 2 then applies with V as a parameter. Fully faithful on groupoid homs, together with the cores, gives the equivalence (Corollary 2 of `wanted-rows-derivations.md` §2). Step 1, that A\ᵐC has the datum, rests on the row "functors into an n-category form an n-category", which is cited and not re-read here.
- *Corollary 12* is right. Theorem 11, used at (⟦Dʲ⟧, Y) and at (Y, ⟦Dʲ⟧), naturally in the first factor, moves the disk to the last slot, where the datum applies. The same at the disk with its top cell inverted gives the extension.
- The note's remark on my D-2 is right: plugging a generic arrow of W puts a parameter between the disks or to their right. My review is corrected.

So **G(2) holds, and only k ≥ 3 is open.** In the terms of §2, G(k) for k ≥ 3 needs G_rel(k − 1) for k − 1 ≥ 2. So the base case can be moved from m = 1 to m = 2:

> **G_rel(2) (relative Corollary 12).** If q : H → B has the relative `grpd_2` datum, then k′-cells with an input to their right that lie over degenerate cells are degenerate, for k′ ≥ 3.

Its natural proof is Theorem 11 over B: (A, W ▸ H) over (A, W ▸ B) agrees with A × W → H over A × W → B. That needs (prod) at n = 2 in the slice over B, and relative versions of Theorem C and of Corollary 2. All of these are statements about maps over B, so this route looks shorter than a relative Corollary B. I have not written it.

### 3.2 The attempt at relative Theorem 11, and where it stalls

Let q : H → B have the relative `grpd_2` datum. The claim is that A\ᵐH → A\H ×_{A\B} A\ᵐB is invertible.
- *Cores.* For a groupoid V, A ⊗ V ≃ A × V (Theorem C) in H and in B, so the cores agree. No relative form is needed. ✓
- *V-families of arrows.* The mixed cells of A against I are top cells of (V, A/I, I ⊗ I ▸ H), in the last slot. Their images in B are invertible, since the map into B factors through A × I. By the relative datum, which holds "as soon as the image is invertible", they are invertible. Then (prod) at n = 2 applies to maps into H as it stands. ✓ No relative (prod) is needed.
- *The last step does not carry over.* The absolute proof concluded from V-families because the homs of C are groupoids. Relatively, the homs of H are not groupoids, only their fibres over B, so V-families do not suffice. Lemma F needs R(A\H) as an object, at a generic W: multimaps (A, W, I ▸ H) with core ends. The mixed cells of A against I then have W between them. A ⊗ W ⊗ I is not a shape, and the datum does not apply to a cell with an input to its right. **This is the same obstacle as Proposition D itself**, one level down.

So the relative forms of Theorem C and (prod) are not the problem. They are not even needed. The missing piece is a relative Corollary 2 ("an equivalence on homs is fully faithful"), in a form that tests homs only on groupoid families when the *fibres* of the homs over B are groupoids. That would need the homs of H → B to be fibred in groupoids over the homs of B, which is the relative datum one level down. I have not found how to use it without again putting a generic W between the disks.

An outbox prompt for the general statement was drafted and then withdrawn when the proof by cubes appeared.

### 3.1 The earlier base case

> **G_rel(1) (relative Corollary B).** Let q : H → B have the relative `grpd_1` datum: an arrow of H whose image is an identity, or invertible, is invertible. Then for every k′ ≥ 2, a k′-cell (⟦D^{k′}⟧, W ▸ H) whose image in B is degenerate is degenerate. In particular, for an arrow with W to its right, at k′ = 1 at the level of arrows: ⟦D⁰⟧\H → ⟦D¹⟧\H ×_{⟦D¹⟧\B} B is invertible.

At B = ⊤ this is Corollary B of `groupoid-on-the-right.md`: C/A is a groupoid when C is. Its proof there goes through Theorem A, (COLL′), (coll) and descent for maps into a groupoid. I have not found a relative form of that argument. The step "U ⊔_H U → U is an equivalence for maps into a groupoid" would need "into a family with groupoid fibres over B", and descent there is along the base, not the fibres.

The relative step of §2 cannot replace the base case, since at m = 1 it would need G_rel(0), and "relative `grpd_0`" has no content: every point would be invertible.

**What would close it.**
- (a) A relative Theorem A, for maps into H over B, with q relatively `grpd_1`.
- (b) Or an absolute Corollary B applied fibrewise. This needs H → B to be a fibration of some variance, so that the fibres are groupoids and (–)/W acts fibrewise. q : C/I → C² is a two-sided fibration (P-3), so at the first step one could split it into a cocartesian and a cartesian half and use (a) only for fibrations. Whether the induction keeps "two-sided fibration" at each step is what has to be checked.

I tried (b) on q : C/I → C². The fibres are the Hom_C(x, y), which are groupoids when k = 2. Then ⟦D¹⟧\(C/I) over ⟦D¹⟧\(C²) is a family of *lax* transformations between fibres, transported along arrows of the base. Corollary B for each fibre does not give the statement for the total object without the transport, so (b) needs the fibration property used explicitly. I stopped there.

## 4. No counterexample

In C, C/Y is the object of functors Y → C with lax transformations, modifications and so on. If C is an (∞, n)-category, its cells above dimension n are cells of C (the components) and lax squares of C (the mixed cells), all of dimension > n. They are invertible, and a cell of a lax functor object with invertible components and invertible mixed cells is invertible (Gray tensor of Steiner shapes, Campion). So C/Y is an (∞, n)-category, and Proposition D is sound. The question is only whether the kernel derives it. By standard 1 this is a reason to go on trying, not to drop it.

## 5. Uses, and owners

- Only the second use in `wanted-results-literature-compared.md` §2.2 ("C/A is an n-category") rests on Proposition D. The first use needs only the datum (D-2 of the review).
- The missing lemma G_rel(1) is the next step. It is well posed. If the next in-house attempt does not close it, it is a candidate for the outbox (standard 12), with the general statement: *the relative `grpd_k` datum is preserved by K\– for every K*.
