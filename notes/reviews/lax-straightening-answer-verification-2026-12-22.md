# Review: verification of the lax-straightening researcher answer (PR 1173)

Independent review, 2026-12-22. Scope: the "Verification" section of `notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md` and its check script, the spec §9.2 claim for (A), and the rewritten `notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md`, with the five points the author thread asked about. The script runs (`python3 -I`) and reproduces 5/4, 14/10 and 2/1.

**Verdict.** (1)–(4) hold. Two corrections are needed: R1, the D² bullet's refutation is argued from the wrong example (the conclusion stands), and R2, the outbox prompt overclaims in one sentence and leaves the orientation implicit. Neither changes a conclusion.

## (1) Five versus four, and the old D² bullet

- **5 vs 4: correct.** Lax transformations Δ1 ⇒ ΔD over S = D² are maps S ⊗ I → U with constant ends. Collapsing the ends gives ΣS (Loubaton Prop. 2.3.3.6), so they are the maps D² → U(1, D) = D. Those are the parallel pairs a ≤ b of D, which number 5, and D has no non-trivial equivalences, so there are 5 components. Maps ∫Δ1 = S → S × D over S are maps D² → D, also 5 of them. In a product projection a cell is distinguished iff its D-component is invertible, so M_{≥2} leaves 4, and M_{≥1} leaves 2 (the constants, matching strong transformations into the core). **Every class M ⊆ M_{≥2} fails on objects of this one hom.** All functors give 5 = 5.
- **R1 (the old bullet).** The verification says the fifth map "is" what the prompt's D² bullet claimed corresponds to no lax transformation. It isn't: the bullet is about a different pair, 0 ↓ D² → E with E the locally posetal fibration (t_f, t_g, A₀ ≤ A₁). The conclusion is still right, but it needs its own computation. Here it is.
  - Straighten: F = D²(0, –), so F(1) = I and F(α) picks α. For G, G(1) is the 2-category on t_f, t_g with A₀ ≤ A₁, and G(α) = A₁, because the cartesian lift of α at q is a₁ ≤ q.
  - A lax transformation has κ₁ : I → G(1) with arrow image c ∈ {A₀, A₁}, and identity naturality cells at f and g. Its coherence at α is the 3-cell α ⊗ e of S ⊗ I, which goes from the composite through n_f to the composite through n_g (the same direction as in §2's suspension). In the lax row of `conventions.md` §3 (Gf ∘ κ_x ⇒ κ_y ∘ Ff) this reads c ⇛ A₁.
  - Both c = A₁ and c = A₀ (via A₀ ≤ A₁) qualify. So h₀ and h₁ *both* correspond to lax transformations, and h₀'s coherence is the non-invertible modification A₀ ≤ A₁ of U. The count is 2 = 2, **so the bullet is false at full height, as the verification says.**
  - The count depends on the orientation. With the oplax row the coherence reads A₁ ⇛ c, there is 1 transformation against 2 functors, and the bullet would hold. The fibration side forces the lax row, because a functor over S induces G(f) κ_x ⇒ κ_y F(f) by cocartesian factorisation, which is also HHLN's direction. Please replace the sentence with this computation, or a pointer to this review.

## (2) One-edge descent: Gray vs cartesian comparisons. Correct.

- With Gray comparisons, the datum (g, f) has the lax square f ⇒ g. A functor I × I → D needs a commuting square, so it is the restriction of no map. This is §4, and it is the Gray-square defect again.
- With cartesian comparisons: over I a cocartesian fibration is the collage (A × I) ⊔_{A×1} B. A map over I from the collage of t to the collage of t′ is (r, s, a map A × I → Q over I with ends r and st). By cocartesian factorisation along t′ the last item is a natural transformation t′r ⇒ st in Fun(A, B′) (strictly natural, since A × I is a product). So restriction is bijective on 1-cells. k-cells use the collage of t × Dᵏ, so the same argument works for k-cells. **Descent holds on one edge.**

## (3) Right-morphism theorem, degree one. Checked independently.

- I rederived formula (3): the hom in V_I Y from a to b is pairs (u, v) over a common base arrow, together with a vertical cell va ⇒ bu. The cocartesian lift of a along f comes from factoring c₁a through c₀ over the identity, with an invertible filler. Base change of the three M_ij along (–)∘f uses cocartesianness of the c_i, and V_I commutes with base change. So the lift is cocartesian, and "distinguished iff ends distinguished and mixed cell invertible" holds in degree one. The cartesian case is dual, as stated.
- I also checked §6 by hand. Functors X → B are triples (r, s, k) with min(k, r) ≤ s. The 1-arrow test forces r = s = e, which leaves k ∈ {x, e}. The mixed cell at b is invertible iff e ≤ min(k, e), i.e. k = e. That gives 2 and 1, which matches the script and PR 1174's Agda.
- I followed the higher-degree induction and the cube-density step only at the level of the cited statements, as the verification did (GH Fibrations Prop. 3.2.12, Prop. 4.3.6, Thm 2.2.29, §3.3 limit closure). I see no gap in the outline. The one step to watch is that the legs (u, v) ↦ (va, bu) of (3) are maps of fibrations. That is whiskering stability (CF-wh), which is assumed. **This remains followed, not proved, at higher degree.**

## (4) The §9.2 component rule at every level gives the all-degree mixed test. Correct at sketch level.

- At level 1: the ℓ^♮-component of a k-cell is typed into [D¹, E′]^♮. By C1′ the marked cotensor is the localisation at all mixed cells, so α's mixed (1+m)-cells at cocartesian arrows are invertible for every m > 0, not only m = 1.
- At level n: the component on the level-n lift data of the hom fibrations, for generalised elements T → E (which is how CF-hom is stated), is typed into that level's marked cotensor. This gives invertibility of α's mixed (n+m)-cells at distinguished n-cells. Because the components are mates of the total-space component (§9.2, line on DESC_{k+1}), this is a *property* of α, not extra data. That is what makes it equal to Response 2's test (5), as opposed to a choice of witnesses.
- Two points to state in §9.2. First, the vertex condition (k = 0 components are maps of fibrations, i.e. preserve distinguished cells at every level) is part of the test. Second, the identification relies on Response 2 (1), whose higher-degree proof is followed, not checked (3).

## (5) The rewritten outbox prompt

- **Lead question: right.** "All functors with cartesian cells", at every S, together with descent at every μ, is the direct generalisation of HHLN Thm E. It survives every known example: §2 (5 = 5), §3 and §4 (vanish with cartesian cells), and, by R1, the old E example (2 = 2 in the lax row). It asks for the general theorem and allows a redefinition of the diagram side's higher cells, which conforms to standard 11. Q3 (descent for cocartesian functors) is a genuine separate question.
- **Self-contained:** yes, with three fixes.
  - **R2a (overclaim).** "So no class strictly between all functors and the functors that preserve the distinguished cells of degree ≥ 2 matches the diagram side" is not what the example shows. It shows that no class *contained in* the M_{≥2} functors matches, because classes containing the fifth map are not ruled out. Reword it to say that.
  - **R2b (orientation).** State the direction of a lax transformation's naturality cell explicitly (Gf ∘ κ_x ⇒ κ_y ∘ Ff, the one a functor over S induces), and say that S ⊠ I is meant in the Gray order that produces it. Under the other order, (a) fails already at S = I with 1-categorical fibres, and the E example then gives 1 against 2. I suggest adding the E example to *Known* as a calibration: in the lax order both maps correspond, one with a non-invertible modification as its coherence.
  - **R2c.** The *Cocartesian functors* bullet states a deep result with no citation. It is the content of a previous response, and the outbox rules exclude prior responses. Either state it as a claim with its proof idea (V_K Y is a fibration of the same variance, identified by evaluation on free fibrations), or drop it and let Q3 define the right morphism object directly, which it can do in one sentence.

## Disposition

R1 and R2a–c go to the author thread ("Re-derive DJ and its consequences over L"). R2 should be fixed before the prompt is listed as ready to send. The PR 1174 Agda (the Response 2 §6 count) passed its honesty review separately (PR comment).
