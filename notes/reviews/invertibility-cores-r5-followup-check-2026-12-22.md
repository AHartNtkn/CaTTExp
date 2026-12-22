# Check of the follow-up response to `invertibility-cores-definability-r5`

2026-12-22, thread "Check the DJ over L derivation", at the coordinator's request. This is independent of the owner, "Get the groupoid core by comprehension".
- Read: `conjectures/answered/invertibility-cores-definability-r5-{followup,squares,comma,boundary,internal,grid,telescope}-2026-12-22.md`. These are identical to commit 763f4c52's outbox files.
- Measured against: the prompt `-prompt-2026-12-22.md` (items 1–7).
- Builds on: the first-batch review `reviews/invertibility-cores-r5-response-2026-12-22.md` (PR 1866).
- Order of reading: the dependency order. Argument level.

## 0. Verdict

**The follow-up holds at argument level, and its own status line is accurate.**
- (E), (T), the tensor clause of (B), and (D) and (F) are all removed.
- The low-cut problem is reduced to the two displayed comparisons of finite terms, which remain open.
- No step assumes that N splits externally. The only place that uses such a splitting is internal §7, which is explicitly a sufficient check in a concrete interpretation.
- The boundary induction is not circular.

Two small steps need a line each (C-1, I-2). Four finite inputs go beyond items 1–7 as the prompt states them (§6). The kernel has three of them as rules. The fourth, the walking-square presentation, is the (D¹, D¹) case of the computad presentation of Gray tensors, which the kernel has only through (K2′).

## 1. Endpoint detection (`-squares`)

**(1), the hom of the lax arrow object: holds.**
- [I, Y](u, v) ≃ (Y(x, x′) × Y(y, y′)) ×_{C×C} [I, C], with C = Y(x, y′) and (f, g) ↦ (gu, vf).
- Testing by M:
  - all four vertices are fixed;
  - M ⊗ − preserves the walking-square pushout, since ⊗ is biclosed;
  - the remaining datum is a map M ⊗ D² → Y with fixed boundary vertices.
- Collapsing M ⊗ {pole} to the poles gives Σ(M ⊗ I). So the datum is a map M ⊗ I → C. That is the definition of Y(x, y′) as a fibre of [I, Y], so no extra input is needed.
- The dimension count is right: the top atom of D^{m+1} ⊗ I has 0-source x and 0-target y′, so it lives in C.

**§2, the lax detection lemma: holds.** I checked every step.
- **Base case n = 1.** The sides (f, g) are invertible, so b lands in A₁(Y) and (A2) applies.
- **Step n = m + 1.**
  - The side components are invertible by σ_{m+1} = Σσ_m, read fibrewise over the poles.
  - The [I, C] component has endpoints γu and vφ, which are invertible as whiskerings.
  - Its mixed (m+1)-cell is the mixed (m+2)-cell of b, read in C.
  - The induction hypothesis applies to C.
  - Invertibility in the pullback follows because restriction along σ_m is monic on mapping spaces, so the factorisations agree over C × C.
- **Parameters.** Uniformity in a parameter G is automatic by currying: Map(Dᵏ⁻¹, G\Y) = Map(G ⊗ Dᵏ⁻¹, Y). It needs neither item 6 nor that G be groupoidal.

**§3: holds.**
- Y^I → [I, Y] is monic, because ⊗ → × is a localisation.
- It reflects invertibility: every mixed cell of Dⁿ⁻¹ ⊗ I is the image of one in Dⁿ ⊗ I.
- So the two endpoint evaluations of Y^I jointly reflect invertibility in every degree. This is (E), with no hypothesis on the faces.
- Inputs: the walking-square presentation and the principal mixed atom D^{n+1} → Dⁿ ⊗ I (§6).

## 2. The comma replacement for (T) (`-comma`)

**§1, lowering the dimension: holds.**
- The m-cell over f goes into the hom of p ↓ W from (x, f) to (y, 1). Then ℓ sends it into P^I.
- Evaluating at the target gives a vertical (m+1)-cell, which b inverts.
- The prism cancellation is correct. The top mixed (m+2)-cell joins:
  - (final component) ∘ (input cell), modulo the lower mixed cells; and
  - (output cell) ∘ λ_f(x).
- The lower mixed cells are inverted by product localisation. Whiskering by an equivalence reflects invertibility.
- **C-1 (a line is missing).** The final component is the lift of an identity, ℓ(y, 1_{py}). The note asserts that it is an equivalence, and the bare criterion gives this as follows:
  - the counit at 1_y is a pseudo square from ℓ(r 1_y) to 1_y, which gives a retraction;
  - the adjunction applied to (y, 1) → r(ℓ(y, 1)) gives the section.

  That should be written out, because item 7 states no such clause.
- The dimension-zero factorisation z ≃ v λ_f(x) holds, and so does its consequence for preserving maps.

**§2, the dimension shift: holds.** The induction alternates variance correctly.
- **d = 1.** J(hg) ≅ v · Ff · u⁻¹ is invertible, because:
  - the universal lift has an invertible θ;
  - u and v are invertible on points;
  - Ff is invertible because A is groupoidal.

  J then reflects invertibility.
- **d > 1.**
  - The target arrow is lifted from the source lift. This gives a *target* lift in the hom fibration P(x, y) → W(w₀, w₁), which is cartesian.
  - The hom of the outgoing comma is the cartesian comma (g, f, θ : Jg·u → v·Ff), with the groupoidal side A(a, a′) now in the target position.
  - Every point of P(x, y) has invertible θ, by the dimension-zero factorisation and because b inverts vertical arrows.
  - The vertical bound drops to d − 2.
  - The induction hypothesis in the dual variance applies, with the reflecting map g ↦ Jg·u.

  Iterating the comma via (1) of `-squares` gives cocartesian, cartesian, cocartesian and so on. That matches (CF-hom), which is coop-dual at each level.

**§3, the comma is a fibration: holds at argument level.**
- The left adjoint uses the connection min : I × I → I (g_{0t}). The counit (s, t) ↦ (a_m, b_t, J(b_{mt})u_m) with m = min(s, t) is built from cartesian time coordinates only, so it is pseudo, with pseudo-square components.
- The triangle reduces to b_{mt} b_{0m} ≃ b_{0t}, the subdivision of one arrow.
- Lifts are recognised by the degree-one case of the lax detection lemma.
- In the (CF-wh) calculation the only interchange cells that occur are mixed cells of the product Y(x, y) × Y(y, z) under composition. They are invertible by item 3. No Gray interchange of two arbitrary cells is claimed, and the note says so.

**What this changes relative to PR 1866.** That review said that (T) needs the arrow object with GH-cocartesian codomain. `-comma` §3 *proves*, in any interpretation with the finite shape inputs of §6, that the outgoing lax comma of a groupoidal family is a fibration by the bare criterion. It also proves that the universal arrows are those with invertible comparison. So (T) is not needed even as an ambient fact. Its use in the low-cut proof (the "Use in the low-cut proof" paragraph) goes through:
- A = G, F = hx, J = 1;
- U is the restriction on equivalence arrows;
- U is stable under transport, by property 1.

## 3. Boundary propagation (`-boundary`): no circularity

**§1, the transition respects collapse: holds.**
- The pair (b̂z, e) factors through s = G ⊗ σ_m, even though z need not.
- Naturality t_{b(z⊗I)} ≃ s*t_{b′} is reading **R1** of PR 1866: restriction to families is natural along maps of presentations. So R1 is now used here as well as in detection.

**§2, (1) on a cylinder: holds.**
- The lax graph gluing glues the family of inclusions (b₀*R, b₁*R) into (b₀*E, b₁*E), with comparison the restriction of t_b. The comparison is invertible.
- The identity of X ⊗ I factors through the full restriction. That uses **fullness on homs with parameters**: the tautological cell X ⊗ I → X ⊗ I lies between two maps into the restriction and lifts.
- The point rule of item 4 alone would not do. The groupoidal points of X ⊗ I are not known to factor through the ends.

**§3, the induction: holds.** Steps 1–5 check out.
- Step 1 uses fullness on homs again, to lift the identity of K ⊗ D^r from its boundary.
- Steps 2–3 apply the lax detection lemma with endpoints and mixed cell in the boundary of h. The degrees are m + 1 ≤ r + 1, and r + 1 for the principal cell.
- Step 5 is the presentation K ⊗ D^{r+1} = (X ⊗ I) ⊔_{X ⊔ X} (K ⊔ K), which follows from cocontinuity of K ⊗ −.

**Order of dependence (checked).** At cut d:

  core_{d−1} and B_{≤d−1}  ⟹  restriction lemma at d  ⟹  finite closure at d and (1) at d  ⟹  B_d  ⟹  (completion at d)  core_d.

- B_1 needs only (1) at d = 1 with R = U, which is the point condition.
- No step at cut d uses B_d or core_d.
- The completion at each cut is the internal construction, so the whole tower is conditional on the two comparisons *at every cut ≤ d*. The follow-up's statement is consistent with this. The owner's filing should say it explicitly.

## 4. The internal sequence (`-internal`): no external splitting of N

**I-1: no external splitting.** Every induction over N in §§1–6 is internal.
- The predicate is a full restriction of N, by item 4's relative map test at a groupoidal generic point.
- Zero and successor are given on it.
- Initiality splits the inclusion.
- The step "the full restriction is a groupoid, so it can be its own parameter" is what makes the successor case legitimate under item 4's point-test rule. I checked it in each use: §2 rows of the equality test, §4 passing, and grid §2.

Specific points:
- N is groupoidal, because initiality splits Core(N) → N.
- Lambek holds at the invertible level.
- Disjointness of 0 and s comes from ⊤ ⊔ N ≃ N and descent.
- X_{sn} ≃ F_G(X_n) uses disjointness and the change of index from N only. The note rightly does not claim that forgetting the index gives F(X_n).
- §7, the only place where grades split externally, is labelled as a sufficient check and nothing depends on it.

**Decidable equality (§2): holds.**
- Recursion into the cartesian exponential 2^N gives e : N × N → 2.
- The diagonal lands in the true summand J, by induction on Δ*J.
- The section Δ : N → J is an equivalence by the row test, with zero row ⊤ and successor row ∅ ⊔ s(J_n).
- So the diagonal of N is a coproduct summand. Grid §4 uses this to get [∂Dᵈ, N] ≃ N for d ≥ 2.

**Change of index for the tensor (§2): holds, with one input and one missing line.**
- The input: (G × L) ⊗ M ≃ G × (L ⊗ M) for **every** L. That is the groupoid product comparison G ⊗ W ≃ G × W for all W, not only W = Dᵏ, which is what the prompt's Background states. §6 records it as an input.
- **I-2 (a line is missing).** §1 ("base change along maps of groupoids preserves the finite pseudo colimits in use") and grid §4 ("if Y is groupoidal these base changes hold by item 7") both apply item 7's pseudo base change to a pulled-back map, G ×_N F → F or Z ×_Y T → T. The note has shown that a map into a groupoid is a fibration (§2). The missing step is that its pullback is one. That needs **stability of the bare criterion under pullback**, which item 7 does not state. It holds, because the pseudo comma, the pseudo cotensor and the adjunction data are all limits that commute with base change. It should be stated once.

**The signature (§3): admissible under item 5.**
- Targets are X and [D, X].
- The kernel comparison has source X ×_{N×Y} X, a pullback over the base. That is the form item 5 allows, as with Im_B.
- Images are given over N × Y.
- One precision: "with boundary obtained by applying i" has to be a separate invertible cell constructor ∂c ≅ [S, i] π, with target a hom of [S, X]. That is how the original low-cut signature is read too.

**Passing (§4) and the first comparison (§5): hold.**
- X → Y passes because every cell G′ ⊗ Dʲ → X has its grade factor through G′, since N is groupoidal.
- T passes by finite closure.
- Δ : (X, i) → (K_N X, k) with π₁ is a split pair, and k ≃ Δ i π₁ by the contraction constructor. So by the lemma T ≃ Q(K_N X, k), and the first comparison is equivalent to monicity of t, as claimed.
- The reduction of the boundary operation to "the second comparison lifts through B(t) ×_{[D,Y]} [D, T] → B(t), and that forces equivalence" is correct.

**Split-pair lemma (§6): holds. A shorter proof is available.**
- Write U = Map(M, Z), V = Map(L, Z), q = a*, s = p*, u = k*, v = i*. Then u ≃ s ∘ (v q).
- Homotopy fixed points rotate: Fix(gf) ≃ Fix(fg) for any f : U → V and g : V → U, by the mapping-torus equivalence T(gf) ≃ T(fg).
- With f = vq and g = s this gives Fix(u) ≃ Fix(vqs) ≃ Fix(v), using qs ≃ 1.
- The induced map (x ↦ qx) is homotopic to the rotation map (x ↦ vqx), since v acts on Fix(v) homotopically trivially.

That replaces the homotopy-group bookkeeping. The script's 72 cases on B(S₃) → B(C₂), 24 of them moving the section, are consistent with it.

## 5. The grid lemma (`-grid`): holds at argument level

- **Order splittings.** These are internal recursions into 3^N, checked as in the equality test.
- **§2, the triangle.**
  - The strengthened induction with a free second index a is the right device. Without it the successor step would need coefficients at sm and the hypothesis at m.
  - The step R_{m,a} ⊔_{P(m,a)} P(sm,a) is correct.
  - So is the specialisation a = m by base change along a groupoid.
- **§3, the two triangles.** Gluing them over the diagonal cocone space, with the diagonal squares kept as paths, is right. The note's warning that dropping them would glue only over vertex maps is correct.
- **§4, the reductions.**
  - (C-ker) reduces to c_X and c_T.
  - At cut one, (C-bd) reduces to c_Z at V ×_{Y₁} X and T ×_{Y₀} V.
  - At d ≥ 2 it reduces to base change along V → [S, Y] together with Q([S, X], [S, i]) ≃ [S, T], using [S, N] ≃ N.

  "Y groupoidal ⟹ these hold by item 7" needs I-2.
- **The script.** Its 4,096 labellings with 64 classes × 64-element orbits are the 𝔽₂ shadow of §3's statement, and it runs as stated.

## 6. Finite inputs, and what the kernel has

| Input used | Where | Kernel |
|---|---|---|
| fullness on homs with parameters | `-boundary` §2, §3 step 1; `-comma`, use in low cuts | **yes**: (FULL-lift), every k ≥ 0, arbitrary W, no premise |
| groupoid product comparison G ⊗ W ≃ G × W for all W | `-internal` §2; `-comma` §1 (pseudo arrows of a groupoid) | **yes**: gap mark (source), "some input is grpd_1 ⟹ mix", with (C1′) |
| commuting square I × I, connections min, max : I × I → I, composition of edges | `-comma` §3 | yes: I × I by (C1′); min and max are maps of pasting objects whose square goes to a coherence, so they are `inv` by (COH-inv); composition is CaTT composition |
| walking-square presentation I ⊗ I ≃ (square of edges) ⊔_{∂D²} D², and the principal mixed atom D^{n+1} → Dⁿ ⊗ I | `-squares` §1, so everything downstream | **not a rule.** The atom map is a CaTT_G term. The pushout presentation is the (D¹, D¹) case of the computad presentation of Gray tensors. In the kernel that comes through (K2)/(K2′) (`grpd-datum.md` §7.1.4: argued, checked, relative to Lemma F at every m). The owner should cite that, or derive the (D¹, D¹) case directly; it needs Lemma F only at m ≤ 2, which the Agda has. |
| N as an initial algebra, 2^N, disjoint coproducts | `-internal` §§1–2 | yes: INIT, cartesian exponentials, disjointness from DESC (spec §9.2) |
| R1 (restriction natural along maps of presentations) | `-boundary` §1, detection | not stated in spec §9.2 (as `groupoid-core.md` §1.16 already records) |
| pullback stability of the bare criterion | `-internal` §1, `-grid` §4 | the kernel has (DESC-pb) |

The kernel's FULL-uni tests at a generic global point w : ⊤ → W in context, not at groupoid-parametrised points. For the internal inductions this is at least as strong, because the induction steps are derivations at a generic point.

## 7. The telescope route (`-telescope`)

This is consistent, and nothing else needs it. It is external: the sequential colimit is not a former, and §4 says so. Its §2 monicity argument is the tower version of the split-pair lemma, and the rotation proof of §4 above applies to it too.

## 8. For the filing

- Record the follow-up as a reduction, at argument level. The p-low core has the lifting rule in every interpretation of items 1–7 in which, at every cut ≤ p − 1, the two comparisons hold. In grid form:
  - c_X and c_T;
  - at cut one, two more base changes;
  - at d ≥ 2, base change along V → [S, Y] and Q([S, X]) ≃ [S, T].

  Add the finite inputs of §6 and R1.
- Add C-1 and I-2 as one-line lemmas.
- If there is a round 6, it should ask exactly for those base changes of the one pseudo coequaliser T along X → Y, T → Y and V → [S, Y]. It should also say that item 7 gives them only along fibrations, and that t is only known to pass.
  - The in-house attempt that derives c_Z from passing ("Lemma (base change along any map)", `groupoid-core.md` §1.16) was found to fail at step 2 by another check.
  - So the comparisons are the open step.

Owner: "Get the groupoid core by comprehension".


**Correction (2026-12-22, from `invertibility-cores-exactness-r6-response-check-2026-12-22.md` §6).** §3's acceptance of "(C-bd) needs only that the comparison lifts through the mono" is wrong: the constructor followed by the cocone always gives that lift. What is needed is that the mono is an equivalence, which follows if the comparison is an equivalence (or detects the mono). The reduction with the full equivalence is unaffected.
