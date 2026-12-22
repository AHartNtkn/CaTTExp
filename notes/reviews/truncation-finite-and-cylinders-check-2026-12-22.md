# Independent check of the researchers' two notes: "finite" and "cylinders"

2026-12-22, thread "Check kernel derivations and research answers". By hand, at sketch level, against the fourth revision of the request (items 1–8), the source-variable answer (checked, PR 2051), and spec §§3.3, 6.10.

Notes: `conjectures/answered/truncation-from-homs-at-points-finite-2026-12-22.md` and `…-cylinders.md` (09bb1160).

## Verdict

- **Finite note: correct.** The split-map rule (§1) is sound in 𝒞 and collapses nothing. The construction (§2) is right:
  - H → S is a mono;
  - the loop cancellation works;
  - (P) is used once, on one pushout;
  - the application (§3) gives an inverse of r with a finite derivation from that one rule.
- **It is not the rule I recommend for the kernel.** The current route is (G-abs) plus S64(b′)(ii), and it already has the project's form. The split-map rule asserts data with chosen comparisons and no universal property. It is also specific to split maps of cartesian fibrations. It is a valid fallback if S64(b′)(ii) fails, in which case it replaces the gluing.
- **Cylinders note: correct.**
  - Lemma 1 (monadicity) uses **no** cartesian descent, only absoluteness of split realisations.
  - Lemmas 2 and 3 are right.
  - The (Cyl) proposition over a suspension holds.
  - The smallest case of question 2 is settled positively from items 1–7: a 2-groupoidal Y with invertible ordinary arrows is a groupoid, so T is terminal.
  - §5 (monic cocartesian fibrations are detected on points) is right as a sketch.
- **What of (INV-pt) becomes derivable in our kernel: nothing, as a finite derivation.** All the proofs use presentability: the representing object D_Z, the transfinite localisation to a 3-groupoidal Z, and the classifier Ω. What the notes do establish is semantic: some instances of (INV-pt) already hold in every model of items 1–7 (§3 below).

## 1. Finite note

**§1, the rule, and its soundness.** In 𝒞, take B := D_X(X) with the total object X as target.
- w is precomposition with e, k classifies 1_X, θ comes from e² ≃ e, and D is the evaluation.
- Then D(k, 1) ≃ 1 and D(wk, 1) ≃ e.
- If a_h is invertible, then e_h ≃ 1 over the new base, so w_h ≃ 1 by the base-changed representing property.

All of the data exist in 𝒞, so no collapse is possible. The rule's clause should be stated for a generic base change h, as the note says. Its second use is at H → S, and H is built from the rule's own output.

**§2, the construction.**
- **(1)** H is the object of γ : k ≃ wk with w_*γ ≃ θ⁻¹. It is a finite pullback of path objects.
  - Without the equation, H is a loop space even for w = 1, as the note says. The equation is what makes the first observation true.
- **First observation.** w_l invertible gives w_* an equivalence on path objects, so H_l ≃ L.
- **Second observation, the loop cancellation.**
  - D(γ, –) gives an absolute path α : v ≃ ev in Map(X_L, X).
  - The loop (eα) ; (μv) at ev projects to qα, because qe ≃ q naturally and μ : e² ≃ e lies over S.
  - So α · loop⁻¹ has a nullhomotopic projection. By the fibre sequence Map_S(X_L, X) → Map(X_L, X) → Map(X_L, S) it is a vertical path, and it gives 1 ≃ e_l over L.
  - With a b ≃ 1, a_l is an equivalence.
- **H → S is a mono.** At l = H the diagonal is a section, so a_H is invertible. The clause then gives w_H invertible, and the first observation gives H ×_S H ≃ H. So the diagonal is an equivalence, which is monicity.
- **The rest.**
  - Points lift to H by the first observation.
  - H_K → K is a mono over K = Core(S) through which every point factors, so H_K ≃ K by the request's finite mono test, which uses (D2).
  - w_K is the base change of w_H, so it is invertible.
  - Cocartesian detection makes w invertible over S. So H has a section, and the second observation at 1_S gives b a ≃ 1.
- **(P) once.** (P) is applied to the cylinder leg S × I → (S × I) ⊔_{K×I} K, whose restriction to every groupoid factors through K. That gives the pushout ≃ S. This is one use.

**§3, the application.** a = r_y and b = d_y over S = C × Core(C). At points, the hypothesis on homs gives invertibility. The construction gives d_y r_y ≃ 1. Cocartesian detection over the target pole, whose restriction to Core(C) is r_y, then gives r an equivalence with inverse d.
- This skips Proposition Q, so neither mapping objects nor (G-abs) is needed on this route.
- **Comparison with the kernel's route.** Route A is (G-abs), already adopted, plus S64(b′)(ii). Route B is the split-map rule alone.
  - Route A's rules are a universal property and a duality. Both are general and in the project's form.
  - Route B's rule asserts B, w, k, D and three comparisons, with no uniqueness. That is the "chosen cells without laws" shape that the r7 reading and §6.8 warn about for conservativity.
  - **Recommendation:** keep route A, and record route B as the fallback if S64(b′)(ii) is not settled.

## 2. Cylinders note

**Lemma 1 (monadicity).**
- The forgetful functors are conservative, and they have left adjoints, the free fibrations of item 3 in both variances.
- *U-split realisations are created.* A split augmented diagram in B_S has an absolute colimit, so *every* functor of the underlying arrow P → S preserves it. That includes the pseudo arrow comparison, the relative homs at the generic pair, and whiskering.
  - The chosen lift sections form a map of the unaugmented diagrams. This is coherent by uniqueness of universal lifts, or by mates.
  - Their realisation is a section of the realised comparison.
  - The extra degeneracies need not preserve anything.
- **No cartesian descent is assumed**, and none is needed: absoluteness replaces it. This is the point the coordinator asked about, and it holds.
- Barr–Beck (HA 4.7.3.5) then applies in both variances.

**Lemma 2.**
- D_Z(E) exists by presentability, because pullback followed by the total space preserves colimits. That is infinitary.
- Its R-action is evaluation after transport. The string coherences are the images of E's L-algebra coherences, so by Lemma 1 the action makes D_Z(E) a cartesian fibration.
- This replaces the simplicial resolution of the source-variable answer. It is correct, and simpler.

**Lemma 3.** c_Z : V D_Z(E) → D_{[I,Z]}(E) is restriction along q_l, (2). The transport square commutes by naturality, so c_Z is an algebra map. This is correct.

**§3, the poles as tests, and (Cyl) over ΣY.**
- *Cocartesian case.* The poles detect equivalences of cocartesian-preserving maps, by the graph clause on Y ⊗ I (the lax colimit of 1_Y) and descent along the collapse of the ends.
- *Cartesian case.* It is reduced to the cocartesian case through D_Z: the representing objects exist because pullback along cartesian fibrations preserves colimits (the earlier answer's §3 and a retract). Then take sections and use Yoneda. Again this is not cartesian descent.
- *The proposition.* (2) is epic ⟺ (1) is monic for all Z ⟺ the diagonal of (1) is invertible. That diagonal is a cartesian-preserving map, so it is tested at the poles.
  - At a pole, (2) is (L′ × B) ⊗ I → (L′ ⊗ I) × B.
  - Precomposed with B ⊗ L′ ⊗ I → (B × L′) ⊗ I, it becomes the product localisation, which is epic by item 6.
  - If g ∘ f is epic, then g is epic.
- So (Cyl) holds for every pullback of every cocartesian fibration over a suspension. This is correct.

**§4, the smallest case.**
- *The two invariants:* vertical cells of dimension ≥ 2 collapse, and (Cyl) holds after base change. Both are local over colimits of bases, by item 3 and the D_Z detection, and both are stable under base change. They hold for E = s₀ ↓ ΣY by the poles.
- *The attachment step.*
  - q_{D^i} is epic, by (Cyl) iterated over cubes and the retract to globes.
  - τ q collapses by the first invariant.
  - Cancelling q gives τ ≃ τ C_{δσ_i}, so the family descends through the collapse.
- *The transfinite construction.* The construction in a presentable model gives a 3-groupoidal Z with E pulled back from Z. The note's remark about new parameters appearing during the localisation is correct, and it is handled by locality.
- *The conclusion.* Item 6 with (p, q) = (2, 1) inverts the mixed cell of a ⊗ 1_I. So the X ⊗ D² diagram collapses, and the transition a, the identity transition of E restricted along a, collapses too. Hence Y is a groupoid.
- **So T is terminal.** The suggested counterexample in dimensions 1 and 2 is gone, and with it the smallest case of the request's statement at the top.

**Corollary.** Under items 1–7, Core(W) = Sub(W; {1}, 2).
- That object is 2-groupoidal with invertible point arrows, so it is a groupoid, and every map from a groupoid factors through it.
- Item 8's Core clause therefore follows from items 1–7 in every model. The proof is infinitary.

**§5.**
- The classifier Ω of monic cocartesian fibrations exists by well-poweredness and density.
- It is 2-groupoidal, and J = Sub(Ω; {1}) is a groupoid by §4.
- The argument that h is true is right. It uses item 4 only at points and the groupoid mono test on the full sub-object.
- It gives (P) with target Ω, and detection of monic cocartesian fibrations on points over an arbitrary W.
- The note says why this does not extend to the locus of an arbitrary pseudo transformation, which has no transport. That is correct.

## 3. What this means for (INV-pt) in our kernel

**Semantically, in every model of items 1–7:**
- (a) (INV-pt) at k = 1 for targets Z that are 2-groupoidal with invertible point arrows. A map X ⊗ I → Z is then ps by item 6, and it is `inv` at points automatically. More generally, by the earlier bounded reduction, this holds for bounded Z all of whose point cells of positive dimension are invertible. This is §4 together with that reduction.
- (b) (P) with target Ω. That case is not expressible in the kernel, because Ω is a classifier.
- (c) In the kernel, Sub(W; {1}, 2) is `grpd_1` by one use of (INV-pt). By (a), that use is valid in every model of items 1–7, not only where (P) holds.

**As a finite kernel derivation: none of it.** Each proof uses D_Z (a representing object), a transfinite localisation, or Ω. The kernel has none of these.

**What is still missing:**
- (P) for general W and Z. That is follow-up question 2 in full, and (INV-pt)'s content beyond (a).
- Any finite derivation of the cases in (a).
- For the filler, cartesian gluing (S64(b′)(ii)) on route A, or the split-map rule on route B.

## Owner

"Verify coherence for homwise Steiner diagrams" owns the line:
- file the notes;
- update §8.4 with route B as the fallback;
- record the smallest case as settled, and the Core corollary;
- restate follow-up question 2 without the smallest case, if another round goes out.
