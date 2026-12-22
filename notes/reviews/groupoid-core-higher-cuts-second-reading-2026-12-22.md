# Second reading: the point step at cut one, and the higher cuts

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The objects are §2 (case 1) and §§4–6 of `groupoid-core-relative-mark-and-higher-cuts-check-2026-12-22.md` (PR 2087, below "the review"), and the repair of case 1 in `groupoid-core.md` §1.18 (PR 2090). By hand, argument level. DESC^∘ is taken as given, as asked. I worked out a proof of (b) and of the comparisons before I read the review's.*

## 1. Verdict

| Object | Verdict |
|---|---|
| The gap in case 1 | **Real.** The counterexample is right. |
| Repair by L₁(1_T) (PR 2090) | **Correct. Keep this one.** |
| Repair by Full and (INV-pt) (PR 2087 §2) | **Correct,** with one step to reword (§2). |
| Proposition 1, homs of T | **Correct.** |
| Proposition 2, base change at the poles | **Correct.** It needs no passing hypothesis and no cartesian descent. |
| Theorem A, globes | **Correct.** It needs no cartesian descent either. |
| Theorem B, (b) for every graded sequence, d ≥ 2 | **Correct, given DESC^∘.** |
| §6, the comparisons for T at every cut d ≥ 2 | **Correct, given DESC^∘, with two repairs of wording, R1 and R2 (§4).** |

So, at sketch level and given DESC^∘, **every p-low core has its lifting rule with the finite term T.** (a) for general sequences and the k-cores stay open.

## 2. Case 1

**Does the construction join every point of T to a stage point? Yes.**
- For z : U → T, t z factors through Core(Y), and grade 0 of A₀ gives x with t q x ≃ t z.
- h_{XT}⁻¹ lifts that crossing to e : q x ⇒ z.
- e is invertible by L₁(1_T).

The last line is what the outline left out. In the counterexample D¹ is not the coequaliser of the stage ⊤, and L₁(1_T) fails.

**The repair by L₁(1_T).** I checked its two inputs.
1. *q passes L₁.* Let c be an arrow of X over a groupoid. q c is an arrow of T, so t q c is invertible by L₁(t). So c and the degenerate arrow at its source have the same grade and the same image. The kernel-pair constructor identifies i c with i of the degenerate arrow. So q c is invertible.
2. *Closure of L₁ under pseudo colimits over T,* for 1_T with the legs q. The proof (`-r5-low-cuts` §4) has the only delicate point: a point of T need not lift to X. It handles this with a full sub-object of T, defined by a (−2)-test, which receives the legs. It is stated for an arbitrary base, so T may be the base.

Neither input uses h_{XT}, so there is no circle.

**The repair in the review.** Also correct. In step 3, transport of e along ι s z ≅ z is not needed. Compose e_{ι s z} with that path to get an invertible g : q x′ ⇒ z. Then e_z ; g⁻ is an arrow between stage points over an invertible crossing, so it is invertible by step 1, and so is e_z.

**Which to keep.** L₁(1_T).
- It is shorter, and it inverts *every* arrow of T over a groupoid, not only those with invertible image.
- `-absorption` already proves it, before (1).
- It uses neither A₀ nor h_{XT}, so it is available at every cut and for the sequences of homs in §6.2, which have no A₀.

The other repair is worth one sentence, as a second proof.

**What the earlier reviews accepted.**
- *PR 2063* did not use the wrong inference (its §§4 and 7).
- *My review of cut one* (PR 2061) did not discuss the step.
- *My review of the globe tests* (PR 2068, §6) used the right source, `-absorption` §1, but its item 1 was worded as if the lift (1) gave invertibility. Corrected there.

## 3. Homs, poles and globes (review §§4–5.2)

- **Proposition 1.** The offsets are right: both ends of φ have grade n + |x| + |y|. Shifting y sends D_n to D_{n+1}. The point that needed care is C → L(q) → C, uniformly in the parameter. The argument is right: D_n is a pullback of a free fibration, and preserving maps out of a free fibration are determined on identities.
- **Proposition 2.** The retraction uses ΣK → D¹ ∨ ΣK, which exists for every K, the empty one included. It is natural in u, and inserting an identity and then composing is the identity. (LOC-fib)'s base change is applied along E → T for an arbitrary E, as its clause allows.
- **Theorem A.** The two round trips of the interleaving are iterates of the shifts with matching grades. For the induction, Dᵏ⁺¹ is a retract of Dᵏ ⊗ D¹: the principal cell followed by the collapse e_i ⊗ e₁ ↦ e_{i+1}, e_i ⊗ e₀ ↦ 0 (i ≥ 1) is the identity. The case k is applied to the sequence [D¹, X], which is again graded, since N is a set.

So §6.1, the relative mark, needs no cartesian descent. That is worth stating, as it separates it from the rest of §6.

## 4. Spheres and the comparisons (review §§5.3–6)

**Theorem B.** Correct. The reduction to groupoid points is needed because D_n → X_s × X_t is covariant in one variable and contravariant in the other, so no single descent rule applies to it. The order in step 2 is right:
1. Compare over X_t, where both sides are cocartesian and the comparison is preserving.
2. Restrict to a groupoid point y.
3. The same total object is then a colimit of cartesian fibrations over X_s.

At points, relative cotensors are ordinary ones. For d ≥ 3 the shape ∂Dᵈ⁻¹ is connected, so the sequence of homs falls under the case d − 1.

**R1. The cover argument needs an unconditional test.** §6.1 says that an arrow α of T lifts to a stage after a cover, and that being `inv` is tested on such a cover "by FULL". FULL tests a property of points of [𝔻_n ⊗ D¹, T]. The claim is conditional: *if* α ▹ t is `inv`, then α is. The sub-object where α ▹ t is `inv` is not known to be covered by stages, because that is a base change.

*Repair:* put the hypothesis into the test. Let Inv(α) be the fibre over α of the mono that sends a map to its degenerate 1-cell. The test at α is: "the map Inv(α) → Inv(α ▹ t) is an equivalence". It is a (−2)-test, so FULL allows it. It holds at every stage point, by the kernel-pair constructor. So the full sub-object receives the coequaliser, and it is everything.

The same applies to "Every groupoid point of P lifts through Δ" in §6.2. T ×_Y T is not known to be covered by pairs of stage points; that is (C-ker) itself. Test instead over T × T: "the invertible arrows z → z′ of T map equivalently to those from t z to t z′". T × T is Q(X × X) in each variable. At stage points, bring the grades together. The map is monic, as the homs are monic, and the kernel-pair constructor makes it surjective.

**R2. Restrict to stage points first.** In §6.2, h is reduced to groupoid points of T. Its homs are known only between stage points. Pull back to X_s × X_t first: over the colimit T, a map of fibrations is an equivalence when its restriction to X is. Then use (Det) and (Det°) over X.

**The rest of §6.2 is correct.**
- *The hom sequences* satisfy the induction hypothesis. A d-boundary with stage poles is a (d − 1)-boundary in H_n. The condition of V on arrows holds as the stages pass L₁. The two poles of a new cell are strictly the shifted ones. For the kernel pair, one more shift corrects the ends.
- *(CF-1) and (CF-hom)* for Δ hold for arbitrary parameters. (CF-1) uses (INV-pt) to make k invertible as a cell between maps. (CF-hom) uses that h is monic over T × T, not only at points. So the points-only gluing lemma applies. No density of globes is used.

**§6.3 is correct.** The filler is whiskered by t of an arrow. This keeps the filler in V, by L₁(t). At points the claim is the case d − 1 for H_n → Hom_Y(a x, a y).

## 5. Tests on examples

The script is `tools/researcher-checks/higher-cuts-second-reading-2026-12-22/check.py`. It passes.

1. **Finite posets.** 266 posets with a monotone endomap, 126 of them with a non-injective map. T is computed by gluing, independently of the formulas. The hom formula holds in 11,673 cases, and in 6,358 of them the version without offsets would give an empty hom. The interleaving identities hold, and so does commutation with one fibre product of arrows. This tests grades and offsets only. It has no cells of dimension ≥ 2.
2. **d = 1 with independent grades.** It fails, as the request says. The common shift keeps r − s.
3. **Case 1.** In T = {0 < 1} there is exactly one arrow from q to each point, and none from 1 to 0.
4. **The decorated poset 0 < a₁ < b₁ < ⋯ < ∞, which refutes (a).** T gains the distinguished arrow 0 → ∞. I tested whether [D¹, T] gains distinguished arrows that Q([D¹, X]) lacks. All 15 new squares have the strings that the closure rule asks for, for r ≤ 6. The pattern does not depend on r. So Theorem A holds in this example, while (a) fails.
5. **The decorated interval, which refutes density** (by hand). Let I → I⁺ be the interval with its edge undistinguished and distinguished. It is monic, and every globe of I⁺ lifts, yet it is not an equivalence.
   - *It is no counterexample to the steps used here,* because it is not a cocartesian fibration. The family min : I⁺ × D¹ → I⁺ starts at the constant 0, which lies in I. It ends at the identity of I⁺, which does not.
   - This is the (CF-1) condition that §6.2 checks for Δ, with arbitrary parameters. A proof that checked only globes would have failed here.
   - Decorated structures of this kind also fail item 7, by the walking triangle. So neither example is a model of all the inputs.

## 6. What to change

- *Review, §§6.1–6.2:* R1 and R2. Noted at the top of that file.
- *`groupoid-core.md` §1.18:* the case 1 repair stands. The higher cuts can now be claimed at sketch level, given DESC^∘.
- *Request:* the cut-one outline should say "at U, every arrow of T is invertible, by L₁(1_T)" in place of "it is the arrow case of h_{XT}". (b) and the comparisons for T at d ≥ 2 can move to "Known", with item 8 extended to cartesian fibrations. The lead is then (a) for every graded sequence, and the k-cores.

## 7. Still open, with owners

- The final revision of the request, and a full write-up of §§4–6 with R1 and R2, including the coherence of the interleaving: "Get the groupoid core by comprehension" (S64).
- DESC^∘ as a rule, on which Theorem B and §§6.2–6.3 depend: "Extend classifiers and fibration colimits" (S64(b′)).
