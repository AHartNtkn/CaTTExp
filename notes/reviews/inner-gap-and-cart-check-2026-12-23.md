# Check of `inner-gap-without-globes.md` (PR 2500) and of the `cart` certificate (`property-certificates.md` §4.2, PR 2488)

*2026-12-23, thread "Derive groupoid marks from the core", at the coordinator's request. Independent reading, by hand, argument level. Ledger S90, S90(o), E32.*

## 1. Verdicts

- **inner-gap-without-globes.md: holds, with precisions I1–I3.** The primitive it needs is weaker than the one it names (§3). With that change, the family 𝔻 → ℕ can leave the kernel's rules.
- **Circularity with the spec's derived (1,1) case of `tgt`: real, and resolved by the order in §3.** Spec §8.1 derives `tgt` at (1,1) from (MIX-intro). That derivation reads use_2 at an inner gap, which is (OBJ-gap) at k = 2. Until now (OBJ-gap) came from GT′, so from 𝔻. The note derives (OBJ-gap) from `tgt` at (1,1). So **either** GT′ with the generic-dimension (GLB) stays, **or** one first-gap rule is primitive. The two derivations cannot both be used without one of them.
- **`cart` certificate (§4.2): holds**, with precision C1. It mirrors §4.1 step by step, and the checks of `reviews/cocart-certificate-check-2026-12-23.md` P1–P3 carry over.

## 2. inner-gap-without-globes.md, step by step

- **Lemma 1.** E → (E₁ × I) ×_{(E₁)_◂} (E₀)_◂ is built from R and from the map E → (E₀)_◂ that corresponds to 1_{E₀} under step 1.
  - It preserves lifts. A lift e → g e at e ∈ E₀ goes, in the first factor, to the identity of g e over 0 → 1. In the second it goes to e → ⊤. Both are lifts, and E₁ × I → (E₁)_◂ preserves lifts, since every arrow into the fibre ⊤ over 0 → 1 is one. So lifts of the pullback are computed factorwise.
  - **I1.** "Two vertices are enough" (step 4) is (Det) over I, which reads a *generic* point of I. It needs Core(I) ≃ ⊤ ⊔ ⊤. That is step 6 of GT′, as in GT′ step 5. The note should cite it. The dependency-order writer should confirm that its derivation names neither 𝔻 nor (OBJ-gap). I found neither in it: it uses (EQ-pt), FULL-uni and DESC-univ.
- **Lemma 2.** In 𝓔 over the second factor of I × I, a lift is postcomposition with v in the target coordinate, and it fixes the source coordinate. So Lemma 1 applies over the second factor, and then its dual over the first. Correct.
- **Lemma 3, the order of the factors.** Maps W → I\M are maps I ⊗ W → M, so maps Dᵏ⁻¹ ⊗ I ⊗ W → C. Step 1 therefore needs Dᵏ ≅ (Dᵏ⁻¹ ⊗ I)/ends, with I to the *right* of Dᵏ⁻¹. Step 2 uses homs of M, which are maps (Dᵏ⁻¹ ⊗ W) ⊗ I → C, so it agrees with D_{k−1}Hom_C(x, y) as defined in §1. **I2.** Dᵏ ≅ (Dᵏ⁻¹ ⊗ I)/ends holds only up to a duality of the globe. For k = 2, the 2-cell of D¹ ⊗ I becomes 1 ⊗ e ⇒ 0 ⊗ e. Globes are isomorphic to all their duals, and the collapse Dᵏ → Dᵏ⁻¹ commutes with that isomorphism. So steps 1 and 4 hold. The note should say "up to the self-duality of Dᵏ".
- **The induction.**
  - At the step, K := Hom_C(x₀, y₁) is `grpd_{k−1}`, by use_k at the last gap (Lemma U), (LIFT-inv) and (GRPD-intro). Points lift by use_k at ⊤. Both are last-gap uses. Correct.
  - **I3. The base case is used only at `grpd_1` objects.**
    - A(k − 1) is applied to K, which is `grpd_{k−1}`, and so on down to A(1) at a `grpd_1` hom.
    - The Theorem at k = 1 uses A(1) at C itself, which is `grpd_1`.
    - A(1) step 1 reads C as `grpd_2` only to reach `tgt` at (1,1). The needed statement is weaker: *a cell (I, X′ ▸ C) into an object C with a `grpd_1` datum has mix(I | X′).* That is (OBJ-gap) at k = 1, in the first gap.
- **The Theorem.** X\C is `grpd_k` (P6). A(j) for j ≥ k factors X′ → D_jC through σ*, so the cell is joined to a degenerate cell, and (S-conj) finishes. Correct.
- **§5, the circularity check of the note itself.** Correct as far as it goes. (EQ-pt) as derived in PR 2444 reads no inner-gap use rule. But the note does not consider spec §8.1's derivation of (1,1), which is the cycle of §1 above.

## 3. The order, and what is primitive

The facts involved:
- **D1. GT′**, with (GLB) at generic n: (OBJ-gap) for k ≥ 2.
- **D2. Spec §8.1**: (OBJ-gap) at k = 2, then (MIX-intro), gives `tgt` at (1,1).
- **D3. This note**: the base case gives (OBJ-gap) for every k.
- **D4. `components-test.md` Theorem C** (PR 2505, unread as I write): (OBJ-gap) for `grpd_{p+q}` gives `tgt` at every (p, q) (its line 59).

Two orders have no cycle.
- **Order A, with globes:** D1 → D2 and D4. The primitive is (GLB) at generic dimension, with 𝔻 → ℕ.
- **Order B, without globes:** (G₁) → D3 → D4. Then `tgt` at every (p, q), (1,1) included, is derived. The primitive is
  - **(G₁)** a cell (I, X′ ▸ C) with C carrying a `grpd_1` datum has mix(I | X′), that is, it is `inv` in the first gap.

  (G₁) is an instance of `tgt` at (1,1). It is the case where the target is a groupoid, and it mentions no grades of the inputs.

Order B is the smaller kernel. It removes (GLB) at generic n, 𝔻 → ℕ from the rules, and `tgt` as a form. It adds one first-gap rule about groupoid targets. Order A keeps a rule schema with a generic numeral. **I recommend order B, with (G₁) and not `tgt` at (1,1) as the primitive.** (G₁) is sound by the same argument as the target clause: every mixed cell into an ∞-groupoid is invertible.

Under order B, spec §8.1's derivation of (1,1) from (MIX-intro) stays valid, as a consequence of D3. It must not be cited as the source of the (OBJ-gap) that D3 itself uses.

*Is (G₁) itself derivable?* Not with what I can see. Lemma U gives the right cotensor, maps X′ ⊗ I → C. (G₁) is about the left one, maps I ⊗ X′ → C. Swapping the factors needs either a duality rule that exchanges the Gray factors, or (OBJ-gap) itself. If the duality of coherences now being built (S100) gives a rule (A ⊗ B)^{co} ≃ B^{co} ⊗ A^{co} for objects, together with C ≃ C^{co} for `grpd_1` C, then (G₁) follows from Lemma U. That is the one place to look.

The dependency-order writer ("Check the strict inner interchange proof") should also trace the use of the target clause in `collage-rule.md` (components-test.md line 64). Under order B it must be (G₁), or come after D4.

## 3′. Correction after `reviews/components-test-check-2026-12-23.md` (PR 2541)

Order B above is incomplete in one point, and its primitive can be smaller.
- **(EQ-pt) needs mix(I | I) for the connections** min, max : I × I → I. That mark came from `tgt` at (1,1). D3 uses (EQ-pt), so under order B the connections need a source of their own. (G₁) does not give it, because I is not a groupoid.
- **(G₁) is derived.** Lemma A1 of that check gives use_1 at every gap from (G-abs) alone. So (G₁) needs no rule, and the question at the end of §3 about S100's duality is closed.

So order B becomes: **the two closed marks mix(I | I) on min and max** (primitive), then (EQ-pt), then A1 (so (G₁)), then D3, then D4. That gives `tgt` at every (p, q), (1,1) included, for an absolute target. The check's §4 records the alternatives. One is `tgt` at (1,1) itself. The other is (GLB) with globes on the right, from which `tgt` at (1,1) follows before (EQ-pt), by Lemmas 1–2 of GT′. Of the three, the two closed marks are the smallest primitive: two facts about one fixed map each, with no parameter. That is my recommendation. Its cost is in the check's §5: with the right-hand globes gone, rel at inner gaps holds only for a source that is `grpd_N` for some N.

## 4. The `cart` certificate, §4.2

Every composite was checked against its type.
- **ζ_ρ.** ρ ⇒ ρ′rρ ⇒ ρ′, and back by ρc′ ∘ uρ′.
  - In ρ ⇒ ρ′ ⇒ ρ, u's naturality at ζ_ρ (an `inv` cell, stated) gives ρ(c′ ∘ rρ′c ∘ ru′ρ) ∘ uρ.
  - c′'s naturality at c is `inv`, with c′ as a factor, by (INV-fac). It gives c ∘ (c′r ∘ ru′)ρ. The derived triangle gives c, then τ gives 1.
  - The other composite uses u′'s naturality and the second piece's triangle.
- **ζ_u.** ρ′cr ∘ u′ρr ∘ u ≅ ρ′(cr ∘ ru) ∘ u′, by u′'s naturality at u. The derived triangle gives u′.
- **Φ and Φ⁻¹.**
  - ΦΦ⁻¹y ≅ y uses u′'s naturality at y and τ′.
  - Φ⁻¹Φx ≅ x uses c′'s naturality at x (`inv`, (INV-fac)) and the derived triangle.
  - Both are terms over the generic pair.
- **The fibre.** As in P3 of the cocart check, Fib → ⊤ is `inv` by (LIFT-inv), so the two points are joined.
- **Order of the ζ's.** The ∃-data are ordered (ρ, c, u, τ). ζ_u is typed over ζ_ρ alone, and ζ_c is built last. This is allowed, as in P1.
- **C1.** The "derived triangle" cr ∘ ru ≅ 1_r is the dual of τ_r in (CF-1). Spec §9.2 (line 384) states the right-adjoint form with one `inv` triangle. It does not say that the other triangle is derived. The derivation of τ_r for ℓ^♮ uses only that [⟦D¹⟧, E]^♮ contains the identity arrows, and that argument dualises. So the spec should state the second triangle for ρ^♮ as derived, next to line 384.

Interchange is used only at u or u′ (`inv` naturality cells), or with c or c′ as a factor. Mutual citation sits only at the hom clauses, so the two templates are guarded together. Correct.

## 5. Items

| Item | Owner |
|---|---|
| Apply I1, I2 to inner-gap-without-globes.md, and I3: state the base as (G₁) | "Verify the repaired inner interchange proof" |
| Spec: order B; (GLB) cut to (GLB-Σ), 𝔻 → ℕ out of the rules, (G₁) primitive, `tgt` derived (after the reading of components-test.md) | "Rewrite the kernel summary sheet" |
| One dependency order for (EQ-pt), (OBJ-gap), (G₁) and `tgt`, with `collage-rule.md`'s use traced | "Check the strict inner interchange proof" |
| Spec §9.2: the second triangle for ρ^♮ stated as derived (C1) | "Rewrite the kernel summary sheet" |

## 6. Second reading of `reviews/components-test-check-2026-12-23.md` §§2–4 (PR 2541)

*Same thread, at the coordinator's request, read together with §§1–3′ above.*

**Verdict: §§2–4 hold.** C° and Lemma A1 are correct, and so is the dependency order. One precision follows, R1.

- **C°.**
  - The base case is (OBJ-gap), at line 6 of the order. The steps run as stated:
    - J is the locus;
    - points lift at s = 0;
    - (Det) and (Det°) reduce full faithfulness to homs;
    - Lemma 3 identifies the hom map as a pullback of the degeneracy;
    - the bound drops to N − 1 through K = Hom_Z(x₀, z₁), which is `grpd_{N−1}`;
    - the component count r + s + 1 < N matches.
  - **R1, step 3.** "The two ends are degenerate, so by (LIFT-inv) the interchanger is left" needs one sentence more. d : (⟦Dʳ⁻¹⟧, I ⊗ H ▸ K) has degenerate ends. Relative to (D^{r−2} ⊗ I) ∪ (D^{r−1} ⊗ ∂I), the generators of D^{r−1} ⊗ I that are not degenerate are e_{r−1} ⊗ e (dimension r) and e_{r−1} ⊗ 0, 1. The latter are degenerate by assumption. So the obstruction to lifting d through I\(D_{r−2}K) is one r-dimensional cell over H, namely c°. The pullback comparison is then `inv` by (LIFT-inv) once c° is. This is the step to write out when the note is cleaned up. I believe it.
- **Lemma A1.**
  - G = ⟦Dʲ⟧\C is `grpd_1`, by use_1 at the last gap with left parameter ⟦Dʲ⟧ ⊗ W, then (GRPD-intro).
  - Step 1 joins an `inv` j-cell α : f ⇒ g to 1_f by the cylinder with sides 1_f and α⁻¹ and filler λ. That needs only the inverse data, and no connections of I.
  - Step 2: (G-abs) gives a section up to `inv`, and the face map is a strict retraction. So v is `inv`.
  - Correct. **It replaces (G₁)**, as §3′ says.
- **The order (§4).**
  - The hidden use of the connections in (EQ-pt) is real. `eq-pt-derivation.md` line 31 records it, and §§4–5 there use min and max.
  - Lines 0–10 have no cycle. Line 7 is the first general use of the target clause, and lines 3–6 use only the two connection instances.
  - The use in `collage-rule.md` §8.3 is (CORE-tail) at an inner gap. Lemma A1 covers it at line 2. I1 above is answered too: (DESC₁) over I is itself tested at the two vertices, so Core(I) is not needed there.
- **Choice of line 3.** Of (F) and (G), I take (F) with the two closed marks, as in §3′. That is now in the spec (chapter 8, (CONN); PR of 2026-12-23). The sheet is updated by "Rewrite the kernel summary sheet". Cutting (GLB) to (GLB-Σ) on the left is now possible, and is that thread's item.
