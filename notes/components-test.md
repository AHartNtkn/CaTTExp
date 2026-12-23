# Invertible components: a cell over any parameter is `inv` when its components are, for bounded targets

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", ledger S90(o) and (S1). [argued, unread]. It answers the item stated in `object-marks-as-data.md` §2.4′, third pass. Consequence, if a reader confirms it: the mix target clause `tgt` is derived at every (p, q), so no primitive about object data is left.*

> **Checked 2026-12-23 (`reviews/components-test-check-2026-12-23.md`).** Theorem C is correct, and so is the corollary for an absolute target. The mirror form C° does not follow "by the dual", since no duality of the kernel reverses ⊗. §2 of the check proves it another way, for B = ⊤. §4 below misses one use: (EQ-pt) uses the mark of the connections (I, I ▸ I), so `tgt` at (1, 1) has to stay primitive there, or (GLB) has to keep its globes on the right.

## 0. Result

> **Theorem C (components).** Let N ≥ r ≥ 1 be numerals. Let π : Z → B be such that every cell (P′, ⟦Dʲ⟧, Y′ ▸ Z) with j ≥ N, for all P′ and Y′, is `inv` as soon as its image in B is. Let c : (P, ⟦Dʳ⟧, Y ▸ Z) be a cell whose image in B is `inv`. Suppose that for each s with r + s < N, the component of c at a generic s-globe of P is `inv`, as a cell (⟦Dʳ⁺ˢ⟧, Y ▸ Z). Then c is `inv`.

- The *component* at an s-globe w : ⟦Dˢ⟧ → P is the top cell of c(w, –), which has the shape Dˢ ⊗ Dʳ. The faces of w need not be `inv`.
- P and Y are arbitrary objects. No pseudo premise is needed, and no parameter of generic dimension occurs.
- The absolute case is B = ⊤. The hypothesis on Z then follows from a `grpd_N` datum, by the corollary (OBJ-gap) of `reviews/globe-test-gt-check-2026-12-22.md` §2. In general it follows from a relative `grpd_N` datum, by GT′ and rel(p; e).

**Why the earlier attempts stopped.** They took generic globes 𝔻_n as parameters and looked for an induction on n, where the level of the slot becomes generic. Here the parameter P is an arbitrary object, and the induction is on N − r, which is a numeral. The step raises the level of the slot by one, and at level N the target decides.

## 1. Proof

Curry Y into the target, so that c is a cell of 𝒦(P, Z/Y) at the last gap. Induct on the numeral N − r, for all P and c at once.

*r = N.* This is the hypothesis on Z.

*r < N.* Write [⟦Dʳ⟧, –] for the lax cotensor, and σ* for the degenerate cells.
1. **The locus.** Let ĉ : P → [⟦Dʳ⟧, Z/Y] be the transpose of c, and let v : J := P ×_{[⟦Dʳ⟧, Z/Y]} [⟦Dʳ⁻¹⟧, Z/Y] → P. As in the derivation of (INV-pt) (spec §3.3), h : V → P lifts to J exactly when c(h, –) is `inv`, and v is monic.
2. **v is fully faithful.** Let Q := (J × J) ×_{P × P} [⟦D¹⟧, P], with its generic arrow a : (Q, ⟦D¹⟧ ▸ P). We need c(a, –) to be `inv`. By (LIFT-inv) it is enough to have two things.
   - *The two ends.* c(a₀, –) and c(a₁, –) are `inv`, because the ends lie in J.
   - *The interchanger* c′ : (Q, ⟦Dʳ⁺¹⟧, Y ▸ Z), the top cell of ⟦D¹⟧ ⊗ ⟦Dʳ⟧. Its image in B is `inv`, because it is an interchanger with an `inv` cell. Its component at a generic s-globe of Q is the component of c at the top cell of a map ⟦Dˢ⟧ ⊗ ⟦D¹⟧ → P. That top cell is an (s + 1)-globe of P, so the component is an instance of the hypothesis for c at s + 1 (§2). The condition r + 1 + s < N is the same on both sides. **So c′ is `inv` by the induction hypothesis, for the parameter Q and level r + 1.**

   So a lifts to J. This gives a section of [⟦D¹⟧, J] → Q. That map is monic, so it is `inv`.
3. **Points lift.** This is the hypothesis at s = 0.
4. By (EQ-pt), v is `inv`. So 1_P lifts to J, and c is `inv`. ∎

The derivation of (INV-pt) is the case in which c is ps: there the interchanger in step 2 is `inv` by (PS-fac). Theorem C replaces ps by the components of higher level.

> **Mirror form (C°).** The same for a parameter on the right of the slot: c : (⟦Dʳ⟧, Y ▸ Z) is `inv` if its image in B is, and if its components at generic s-globes of Y are `inv` for r + s < N.

*Proof.* The dual that reverses the order of ⊗. The locus is taken in the other lax cotensor ⟦Dʳ⟧\Z, and the arrows of Y are maps ⟦D¹⟧ ⊗ V → Y, so that ⟦D¹⟧ stands next to the slot. ∎

## 2. The component of an interchanger

Let w : ⟦Dˢ⟧ ⊗ ⟦D¹⟧ → P be an s-globe of [⟦D¹⟧, P]. The component of c′ at it is the image of the generator e_s ⊗ e₁ ⊗ e_r of Dˢ ⊗ D¹ ⊗ Dʳ.
- Let g : Dˢ⁺¹ → Dˢ ⊗ D¹ be the atom of the top generator e_s ⊗ e₁. It is a term in the pasting shape. Then w g is an (s + 1)-globe of P.
- The component of c at w g is the image of the top cell of Dˢ⁺¹ ⊗ Dʳ under g ⊗ 1. Atoms of tensors are tensors of atoms, so in strict cells this is the atom of e_s ⊗ e₁ ⊗ e_r, whose only top generator is that one, once.
- The generator and this atom are parallel up to the choice of the pastings of their faces, and they have the same strict image. So they are joined by coherences, as in (S2) of the globe-test check, and one is `inv` exactly when the other is, by (S-conj).

## 3. The mix target clause

> **Corollary (tgt).** Let p, q ≥ 1 be numerals. Let A be `linv_p`, W be `linv_q`, and let π : Z → B carry a relative `grpd_{p+q}` datum. Let t : (A, W ▸ Z) with π t mix(A | W). Then t has mix(A | W).

*Proof.* By Lemma M of `object-mark-certificates.md` §5, it is enough that □_t : (A/⟦D¹⟧, ⟦D²⟧, ⟦D¹⟧\W ▸ Z) is `inv`, and □_{π t} is `inv`. Use Theorem C with N := p + q, r := 2, P := A/⟦D¹⟧, Y := ⟦D¹⟧\W. An s-globe of A/⟦D¹⟧ has as its top cell an (s + 1)-cell x of A, by §2. The component of □_t at it is the mixed cell of t at x and the generic 1-cell of W, with Y as parameter.
- **s + 1 < p.** Then x is `inv`, by A's datum at a point. The component is `inv` by (INV-fac).
- **s + 1 ≥ p, and 2 + s < N.** The component is a cell d : (⟦D²⁺ˢ⟧, Y ▸ Z). Use C° for it. Its component at an l-globe of Y, with 2 + s + l < N, is the mixed cell of t at x and an (l + 1)-cell y of W. Here l + 1 < N − (s + 1) ≤ q, so y is `inv` by W's datum, and the component is `inv` by (INV-fac). So d is `inv`. ∎

- *Infinite grades.* `linv_∞` says that every cell is `inv`. That is a `grpd_1` datum, and the source clause, which is already derived, applies.
- *Blocks.* For longer blocks use the pair row, with p and q the minima, as in the clause.
- *A hom-wise test for mix,* the step at which §2.4′ stopped, is not needed.

## 4. What it uses

- (EQ-pt), (LIFT-inv), (S-conj), (INV-fac), lax cotensors and finite limits, Lemma M;
- the use rule for `grpd_N` at every gap: (OBJ-gap), or GT′ in the relative form.

**Circularity.** `tgt` at (p, q) ≠ (1, 1) must not occur in any of these. I searched the notes that prove them.
- GT′ uses (×-out) and the *source* clause, which is derived. It does not name the target clause.
- `k-core-theorem.md` and `grpd-k-cotensor.md` use the target clause at p = q = 1 only, where it is derived from (MIX-intro).
- `collage-rule.md` uses the target clause once more, in its derivation for Core(Y) (step 4 of the second reading's repair). I did not trace the grades there. A reader should.
- The graded (×-out) and L-× of spec §9.6 use `tgt` at general (p, q), so they come after this note.

## 5. (S1)

(S1) asks the same for globes 𝔻_n of generic dimension n, with a target that satisfies nothing above some level.
- *At closed n* it follows for any Z by the same induction with N := r + n + 1. The interchangers at s-globes of 𝔻_n with s > n are taken at degenerate cells of 𝔻_n, so they are `inv`. The hypothesis at level N is used only for such cells. This needs a formulation of Theorem C in which the hypothesis at level N is on c and not on Z. I have not written that out.
- *At generic n* it stays open. There the number of steps is generic, and the parameters Q change at each step.

The relative (GLB) form that needed it is not a rule any more, and `tgt` no longer needs it. So (S1) has no consumer that I know of.

## 6. What a reader should check

1. Step 2: that the interchanger's components at globes of Q are components of c, with the right bound on s (§2).
2. That the use rule at level N is available for arbitrary P and Y on both sides, over B.
3. The mirror form: that (EQ-pt) and (LIFT-inv) are available in it.
4. Circularity (§4), in the proofs and not only in the tables.

| Item | Owner |
|---|---|
| A reading of this note | the coordinator to assign |
| After it: remove `tgt` from the spec and the Rocq evidence forms | "Derive groupoid marks from the core" |
