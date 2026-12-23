# Check of `groupoid-on-the-right.md` (PR 2968)

*2026-12-23, thread "Get the groupoid core by comprehension", at the coordinator's request. Argument level. Read against `collage-rule.md` §§3–4 (K(Z), (COLL′), Proposition 1) and `pushout-homs-operation.md` §1 ((coll)).*

## Verdict: correct

Theorem A, Corollary B and Theorem C hold at argument level, from the inputs the note lists. The four points of §6:

| §6 point | Verdict |
|---|---|
| 1. (1): K(H) inverts only cells that are already there | **Holds, and for a reason that does not depend on the form of (COLL′).** Every family that K(Z) inverts, Q ⊗ D² → Q ⊗ D²_inv, has its parameter on the left and D² in the last slot. The same holds for λ : H ⊗ I → T. A last-slot groupoid C inverts all of these. C1 |
| 2. (2): (coll) with the collapsed V | **Holds.** In this pushout V's arrows α lie in A₁ = T₁ ≃ U, so [I, A₁] ≃ A₁ contracts α, and g becomes the identity family. That uses the last slot only. C2 |
| 3. Lemma 2, the two equations | **Hold. No stray loop, including at U = S¹.** C3 |
| 4. Lemma 1, step 1 | **Already derived:** `collage-rule.md` §4, Proposition 1, step 1. Maps A → X^◁ over I are maps A₁ → X, so A ↦ A₁ is a left adjoint. The end 0 is dual. C4 |

No use of Lemma A1, of the source clause on the right, of (G-abs), or of a point was found. Every groupoid hypothesis is used in the last slot.

## C1. Point 1

- (1) needs maps K(H) → C to be the triples (f, g, β).
- K(Z) is K⁰(Z) with two families inverted, by pushouts along Q ⊗ D² → Q ⊗ D²_inv (`collage-rule.md` §3). Q is on the left and D² is last.
- For C a groupoid in the last-slot sense, a map W ⊗ D² → C is constant. D² is D¹ ⊗ I with its ends collapsed. So W ⊗ D¹ ⊗ I → C is W ⊗ D¹ → [I, C] ≃ C, and the same step once more gives W ⊗ D¹ → C. So these maps factor through Q ⊗ D²_inv.
- The cocone λ : H ⊗ I → T is also last-slot. So cells H ⊗ I → C are cells f s ≡ g t.
- (1) therefore holds for **any** choice of the inverted families with the parameter on the left. If a new form of (COLL′) inverted a family I ⊗ Q, with the parameter on the right, the argument would need Lemma A1 and would be circular. Record this as the condition under which the note stays valid.

## C2. Point 2

In (coll) for T ⊔_U T over χ′, the data are as follows:
- A := the first copy;
- A₁ := T₁ ≃ U (Lemma 1);
- Y := the second copy;
- f := i₀ of the second copy.

V's middle factor is [I, A₁] ≃ A₁, the last-slot datum for U, so α contracts to refl. On that contraction, g : V ⊗ I → T is the identity family, and the pushout L is T itself. Restricting the target to the end 2 of the second copy gives H ×_U H. This is right as argued, given (coll).

## C3. Lemma 2, and the test at U = S¹

**The derivation.**
- σ ⊗ U is the identity on the first copy, and i₁ ∘ pr on the second copy, where σ is constant at 1. The middle U goes by i₁.
- So (σ ⊗ U)(h″ ∘_m h′) is h′ followed by the T₁-arrow i₁(p_{h″} ∘ m).
- σδ ≡ 1 is a unit coherence. Its components at the two ends of I are refl. So under s and t, the cell (σδ ⊗ U) h ≡ h has components refl.
- Hence e₁ : h′ ≡ h, with s(e₁) = refl and t(e₁) = p_{h″} ∘ m. Here "k · h′ ≡ h′" is the contraction of k : t h′ ≡ v with v a variable.
- χ ⊗ U is the mirror image, and gives e₂ with s(e₂) = m ∘ p_{h′} and t(e₂) = refl.
- The two equations follow.

**Why the equations, and nothing more, are what is needed.** Proposition 3 uses e only through s(e), in the naturality square of γ. Its conclusion is a cell of type ≡ between triples. Any witness serves for the data of (eqv). So only the 1-dimensional components s(e) and t(e) matter. A different filler of e changes only the witness of the cancellation, not whether the cancellation holds. A stray loop could enter only through s(e) or t(e), and the derivation fixes both, with the refl components of the unit coherences.

**U = S¹, explicitly.**
- H is the free path space of S¹, and (2) has the inverse h ↦ (h′ := h, m := refl, h″ := the trivial crossing at t h).
- Then e must have s(e) = p_h : u ≡ u″ and t(e) = refl. In the path space there is such a cell, with the canonical square.
- The value of the composite on h is γ(u″)⁻¹ ∘ g(p_h) ∘ γ(u), which is f(p_h) by naturality of γ along p_h. So it is exactly f ∘ pr.
- A stray loop would be a natural self-homotopy of s : H → S¹, whose class is in π₁(Map(S¹, S¹), 1) ≅ ℤ, here an extra winding of γ. It cannot appear, because s(e) is p_h on the nose. If Lemma 2 gave only h′ ≡ h″, then s(e) = p_h ∘ (winding n) would also be allowed, the composite would be f ∘ pr twisted by n, and step 3 would fail. That is the failure the note warns of, and the equations exclude it.

## C4. Point 4, and one sketch to record

- "Fibres over an end preserve pushouts" is `collage-rule.md` §4, Proposition 1, step 1, which is derived. Cite it there.
- Step 3 of Lemma 1 also uses that T₁ → T is monic, because the ends of I are monic. `collage-rule.md` §4.1 cites the meet argument of `truncation-of-initial-models.md` §5.2 for that, **as a sketch**. So Lemma 1 inherits that sketch. Name it in §6.

## Other steps

- *Proposition 3, steps 1–5.*
  - c⁻ needs no condition, by (1).
  - Step 3 is right, and it is the computation of C3.
  - Step 4 is symmetric: c⁻ has γ′ = γ⁻¹, and (c⁻)⁻ = c.
  - Step 5 uses (eqv) with s = s′ = c⁻, which the arity with two inverses allows, and then the contraction.
- *Theorem A.* [I, I\C] ≃ I\C uses only associativity of ⊗ and [I, C] ≃ C. Then Proposition 3 applies at U := I\C to the evaluation. Right.
- *Corollary B.*
  - j = 1 and C/A are right.
  - For j ≥ 2: D^j ⊗ W is (D^{j−1} ⊗ I ⊗ W) ⊔ (W ⊔ W), because – ⊗ W preserves the pushout. After j = 1, the data are (k, a, b, k ≡ a ∘ pr, k ≡ b ∘ pr). By induction pr^* is an equivalence, so the data are (a, b, a ≡ b), which contracts to one map W → C′. Right.
- *Theorem C.* Right at argument level, as far as the reading of sq and (C1′) in spec §8.1 goes. I did not re-check §8.1's definition of the square.
- *§7.* The comparison of (C1′) and (cen) is right. (C1′) gives (cen) by Theorem C. Nothing shown gives the converse.

## So

The clause for a groupoid on the right in spec §8.1 ("with Q in place of P") can be restored, with these citations:
- this note;
- (COLL′) and (coll) with their inputs, (gen), (Ends) and descent;
- (eqv);
- the sketch on the ends of I being monic.

| Open | Owner |
|---|---|
| C1: state that the families inverted by K(Z) have their parameter on the left, as a condition on any new form of (COLL′) | "Verify the repaired inner interchange proof" |
| C4: the ends of I are monic, now a sketch, written out | the owner of `truncation-of-initial-models.md` §5.2. Not mine: to be assigned by the coordinator |
