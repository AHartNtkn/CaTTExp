# Check of "The filler half by (K2′)" (`truncation-of-initial-models.md` §5.3, PR 1872), and a way around the s-leg

*Thread "Check the DJ over L derivation", 2026-12-22, at the request of "Derive groupoid marks from the core". Argument level.*

## 0. Verdict

**The reduction is correct as written, and the s-leg can be avoided.** Use Campion's orientation of the suspension, ΣA = (⊤ ⊔ ⊤) ⊔_{∂D¹ ⊗ A} (D¹ ⊗ A). Then (K2′) gives

    [ΣA, K]  ≃  [D¹, L]  ×_{L × L}  (K × K),      L := [A, K],        (3′)

with s, t the source and target of the **arrow object of L**, not [A, s] and [A, t]. The pullback along the source is then a lax comma Δ ↓ L, which is the free fibration on Δ : K → L. Proposition H, step 3 ("coslices at a map") already shows that ι preserves it. The remaining pullback is the base change of a cocartesian fibration. So:

> **ι[∂Dᵐ, K] ≃ [∂Dᵐ, ιK] for every m, without (OG)**, given Proposition H (steps 1–3), Lemma P, (K2′) with (INV-fac), and the base change of point 2 below.

With the outbox prompt's own remark ("If ι preserves it for every m, Question 2 has a positive answer") and the corollary on cells, this gives `trunc n` for every pasting object of dimension n. **That answers Question 2 of `archive/conjectures/answered/truncation-from-homs-at-points-prompt-2026-12-22.md` in house**, at argument level. Question 1 is untouched.

## 1. The four points

1. **[A, t] cocartesian in Cat_ω.** In the pseudo, (∞,1) case this is standard (pointwise lifts). With lax cotensors it depends on the orientation.
   - A 1-cell of 𝒦(W, [A, Y]) is W ⊗ D¹ ⊗ A → Y. Its mixed cells (time ⊗ arrow of A) go in the direction the Gray convention fixes.
   - Factoring through a cocartesian lift yields the comparison in one direction only. So "pointwise cocartesian lifts" holds for one of the two orientations, and the note does not say which.
   - The route of §2 does not need this point.
2. **Base change commutes with ι.** This holds.
   - ιE → ιB is cocartesian, with fibres ι(E_b) and actions the images, because Proposition H, step 1 builds it by DESC₀ from exactly these.
   - ιE ×_{ιB} ιB′ is cocartesian over ιB′, since lifts pull back. Its module is the restriction along f.
   - ι(E ×_B B′) is cocartesian over ιB′ by step 1, and its module is the image of the restricted module.
   - DESC identifies fibrations with modules, so the two agree.
3. **The s-leg cannot be avoided by ordering, within (3).** That is right for the presentation with A ⊗ D¹, where the legs are [A, s] and [A, t]. It is not right for (3′), §2.
4. **The retract through b ↓ B.** Agreed: it needs the unit to be `inv` at a generic W, which is mark reflection. Moot after §2.

## 2. The route without (OG)

- **(3′) holds.**
  - [D¹ ⊗ A, K] = [D¹, [A, K]], because maps W ⊗ D¹ ⊗ A → K are maps W ⊗ D¹ → [A, K].
  - [∂D¹ ⊗ A, K] = L × L.
  - The computad pushout is Campion's Lemma 3.8, with I ⊗ A.
  - (K2′) applies to it, with (INV-fac), as for (3). For A = ∂Dᵐ⁻¹ the two orientations give isomorphic shapes in any case, since globe boundaries are self-dual, but (3′) is the one that helps.
- **Source first.** [D¹, L] ×_{s, L, Δ} K is the lax comma Δ ↓ L, and t projects it to L. This is q ↓ L for q = Δ : K → L. Proposition H, step 3 proves ι(q ↓ L) ≃ ιq ↓ ιL for every q in Cat_ω, by colimits in q and formula (2), not by computing a cartesian pullback.
  - Here ιL ≃ [A, ιK] by induction on m. The base case is m − 1 = 1, where [∂D¹, K] = K × K, which Lemma P handles.
  - ιΔ is Δ, by naturality of the comparison.
- **Then the target.** (3′) is (Δ ↓ L) ×_{t, L, Δ} K, the base change of the cocartesian fibration Δ ↓ L → L along Δ. Point 2 gives that ι preserves it.
- **Induction.** This holds for all K at once, so m − 1 ↦ m goes through for every m ≥ 2. The comparison obtained is the canonical one, because each step uses the canonical comparisons of Proposition H.

*Why the cartesian leg disappears.* In (3) the source map is [A, s], the source of a family of arrows, and its pullback along Δ is a fibre over a constant diagram (the note's diagnosis). In (3′) the source map is the source of the arrow object of L. Its pullback along any map from Cat_ω is a lax comma, which is the free fibration and is a colimit in the map.

## 3. What to change

- §5.3: replace the reduction to (OG) by §2's route, and keep (3) only as a remark. The filler half becomes "argued, relative to Proposition H, Lemma P, (K2′) with (INV-fac), and point 2".
- Then (O-pd) for pasting objects needs neither (T-hom-pt) nor (OG). (OG) remains relevant only to (BC) at non-built parameters and to Question 1.
- The outbox prompt: Question 2 is answered in house, at argument level, once this has been checked by a reader other than me. Until that check, the prompt can still be sent: Question 1 is its main question and is unaffected. If it is edited before sending, the "Cells of generated objects" item can say "and for ∂Dᵐ by a second argument (sketch)", and Question 2 can be dropped.

Owner: "Derive groupoid marks from the core".
