# Check of Lemma P (`syn-pair-algebraic-gluing.md` §§9–9.5, PRs 2696, 2710)

*2026-12-23, by "Prove the whole kernel sound", independently of the second reader. Argument level. Read against spec §8.0 item 3 ((CEN), (iii), (iv)), §8 (lhom), `reviews/conservativity-reduction-check-2026-12-22.md` §6 and `relative-coherence.md`.*

## Verdict

**Lemma P holds at argument level, with one gap (G1) and three repairs (F1–F3).** No circularity was found. G1 is the slot action on a composite in a *middle* slot, with inputs both to its left and to its right. As written, step 3 case 3 handles only the slots to the right. Relative coherence is needed only in its unary form, which is the form already proved (§4).

## 1. Step 3 case 3: a composite in a non-spine slot

- **The right-hand slots are right.** Currying the slots > i gives a map ⟦θ_i⟧ → Z/⟦θ_{>i}⟧. Spec §8 (lhom) and §8.0 (iii) make the right residual by a probe the lax cotensor of chapter 6, by κ_n's inverse, which is derived from (CEN) without the shape-pair row. The orientation agrees: e^r : (C/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ C) has the probe in the later slot, so the Gray factor of slot i comes first, as in Steiner(θ⃗) with leaf first. Composition of lax transformations by lim's β gives the Steiner formula for (u ⊗ 1)(x ⊗ y).
- **F1 (state it).** For |R| ≥ 2 the residual is iterated, Z/⟦θ_n⟧/…/⟦θ_{i+1}⟧. The step needs this to be the lax cotensor by θ_{i+1} ⊗ … ⊗ θ_n, which is (lhom) at a shape diagram together with Gray associativity. That is §8.0 (iv) at general pasting shapes (Prop. P's reduction in `chapter8-brep.md`), and the note should cite it.
- **G1 (gap).** If slot i also has inputs to its *left*, then after currying the right-hand slots, slot i is the last slot of (⟦θ_{<i}⟧, ⟦θ_i⟧ ▸ Z/⟦θ_{>i}⟧). The cells in the left slots are generic cells of positive dimension. The composite c in slot i is now a composite of *input* cells in the last slot, meeting positive-dimensional cells in earlier slots. Its normal form is the Gray formula for x ⊗ (c₁ ∘ c₂) with dim x > 0. Case 4 does not cover this, because its heads (§§2.3–2.4) are about cells *between multimaps*, not input cells. Two repairs are possible:
  - (i) curry the left-hand slots instead, through the left residual. That needs the left residual by a probe to be the other lax cotensor, but spec §8.0 (iii) states κ_n for the right residual only;
  - (ii) reduce to case 3 with the roles exchanged, by Step 2. A multimap (⟦θ_{<i}⟧, ⟦θ_i⟧ ▸ W) is a θ_{<i}-family of maps out of ⟦θ_i⟧, and the composite then sits in the right-hand factor of x ⊗ c. This again needs the right-residual reading at the earlier slots.

  I expect (ii) to work, by currying one slot at a time from the right, so that every step is a right residual. But it has to be written, and the induction on the number of slots must be stated.

## 2. (NF-coherent): comparisons chosen relative to the arguments' comparisons

- **The construction exists.** For each former F, the comparison of F(a⃗) is F's action on the `inv` cylinders that compare the aᵢ with their normal forms. Its sides are cmp(s) and cmp(t) **by typing**: the comparison of a cell term e : s ⇒ t is a term of the square type with those sides. The boundaries therefore match exactly, without any further choice. This is the right form of "chosen relative to the arguments", and it replaces "the comparison of a composite is the composite of the comparisons", which holds only up to comp cells.
- The actions come from (CYL-ind) at the square motives, from the naturality heads of (SLOT-coh) in α (§2.4 instances), and from BREP's coherent action on cylinders (`r222-full-kernel.md` §3.6, conclusion). All are syntactic derivations. The S102 row's dependence on clause 1 concerns the *semantics* in Gl, not the existence of these terms, so it is not a circle.
- **F2 (caveat).** Motives that contain p or cut have types carrying the gap mark `mix` on the moved entries. The present side condition of (CYL-ind) refuses gap marks in the motive. Either
  - adopt the label result of `kernel-soundness.md` §55.3 (PR 2649), which removes the condition and is not yet in the spec; or
  - at such motives use (S-conj) for gap marks at fixed inputs together with Lemma M.

  The note should say which.

## 3. Step 1: naturality along rec maps

**F3.** The cited ν (`reviews/conservativity-reduction-check-2026-12-22.md` §6, R3; the note gives the date as 2026-12-23) is for components t : S(X) → S′(X) between lim-diagrams. A term over P_θ⃗ of type (⟦θ⃗′⟧ ▸ X) is such a component only after the multimap type is read as the residual X/⟦θ⃗′⟧, which is a lax cotensor and hence a lim by (lhom). f is read the same way. The note should say this, and should say that X occurs only covariantly, which is why naturality along the non-invertible rec_f exists.

## 4. Does relative coherence cover several inputs?

**Yes, in the form the proof needs.** After Steps 1–2, every goal is about closed cells of one object, Z = ⟦θ₁⟧ ⊗ … ⊗ ⟦θ_n⟧. The several inputs are absorbed by the pair row and the residuals before RC is used. So (NF-coh) needs only RC over the strong Steiner context Steiner(θ⃗), a single globular-type context. That is the proved, unary form (`relative-coherence.md`, row "RC(n) for every n in every finite strong-Steiner context", including Gray products of globes; r8 Response 18, r9 Response 15, §7.15). A planar RC is not needed.

The price is that the multi-input coherence moves into Step 2 and case 3: maps out of an n-fold tensor of probes, and the iterated binary p. Both reduce, by INIT's uniqueness at the single probe ⟦θ₁ ⊗ … ⊗ θ_n⟧, to "two maps out of a probe with the same generic data are joined". So the associativity of iterated p costs nothing. G1 is the one place where it is not yet written out.

## 5. Against Proposition U (`free-case-undirected.md`)

The two results overlap only trivially. Proposition U is about the slot theory's terms over contexts of nodes, with no directed cells. Lemma P is about maps between tensors of *shapes*, whose cells are directed. They meet only when every θ is a point, and there both give a discrete space with one component. So Proposition U is not a test of Lemma P. Together they show this: if Lemma P holds, the free case of clause 1 is covered on the directed side at probes and on the undirected side at contexts of nodes. The directed half of `free-case-undirected.md` (completeness for Gray cells) is then what Lemma P's normal forms give at probes.

## 6. Addendum after the second reading (`reviews/syn-pair-lemma-p-second-reading-2026-12-23.md`, PR 2734)

**Circularity: I agree with the second reading, and I withdraw "no circularity found".** Lemma P is stated for the site 𝒫 whose maps are *all* terms over P_θ⃗, and the nerve G X(θ⃗) uses all closed multimaps. At one shape on each side, Lemma P then says that the closed cells of ⟦θ⟧ are, up to `inv` cells, the strict cells of θ. That is C5⁺ at probes, and C5⁺ is proved through the gluing, which needs clause 1. The restriction to "cells built from generic cells by the listed formers" appears only in §9.3 item 3. It is not in the statement, not in the definition of 𝒫, and not in the nerve. Restricting 𝒫 does not help either:
- if 𝒫's maps are only the listed terms, the comparison cells of (NF-ex) (INIT's, lim's and the cut's β, and the cylinder actions) are not among them, so homotopy discreteness of the restricted 𝒫 is not shown;
- if one takes the full sub-∞-groupoid of E_D's mapping spaces on the listed terms, its higher spheres are arbitrary E_D cells, and carrying them to normal form needs normal forms for arbitrary terms, which is C5⁺ again.

So Lemma P, as stated, is the probe case of canonicity. It is not an input to the gluing independent of it.

**G1: the second reading's §2 closes it, with one remark.**
- After currying the right-hand slots, slot i is last. A k-cell c of ⟦θ_i⟧ is a k-cell between nullary multimaps ( ▸ ⟦θ_i⟧), so it is a cell of a node. ⟪L, c, []⟫ on a composite c is then the second listed instance of the directed form (`slot-coherence.md` §2.3), and that form applies.
- The cells of the left-hand slots are handled by precomposing with the generic η_x and evaluating. That is L's coherence over the chain ⊤ → ⟦Dᵐ⟧ → W, whose interchange across the chain gives the Gray cell. This is right.
- *Remark.* For |L| ≥ 2 there are several left-hand slots, and the chain needs one arrow. So first combine them into one probe ⟦D^{m₁} ⊗ … ⊗ D^{m_r}⟧ by the cut (a listed former), and evaluate at its generic cell g. Then the chain argument applies as written.
