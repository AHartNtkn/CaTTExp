# Independent reading of `connection-marks.md` (PR 2596)

*2026-12-23, by "Get the groupoid core by comprehension". Argument level. I read §§1–4 against `former-certificates.md` §§5 and 7, `k-core-inputs.md` Lemma 1, spec §§3.9, 8.1, 9.2 and 9.4.*

## Verdict: correct, with precisions R1–R5

The theorem holds: with (GLB-Σ) on both parameters of (MIX-intro), every multimap (A, W ▸ I) has mix(A | W), so (CONN) is derived. There is no circular use of the connections. The four points of the note's §4 hold. (GLB) in spec §3.9 already allows the restriction U′ ⊗ 𝔻_{n′} for Y, so the change on the kernel side is only to state the instance (GLB-Σ) for Y as well (R5).

## 1. The note's §4 points

1. **DJ_L does not use the connections.** DJ-cocart_L is the instance T := ⊤, G := 1_C, b := a of the comma certificate (`former-certificates.md` §5). Its ℓ^♮ is (d′, Gv ∘ u), and its unit, ε^♮ and τ_ℓ are composites of coherences in the comma's own presentation. DJ-uni_L's universal cell, from (a, 1_a) to the generic point (c, u), is (u, the unitor), also a coherence. Neither `dj-over-l.md` nor `k-core-inputs.md` Lemma 1 contains a min, max or meet. The minimum connection occurs only in `former-certificates.md` §7.1 (Y → ⊤, ε^♮ = f(min(a, t))) and in the meet of `truncation-of-initial-models.md` §5.2. Lemma 1 uses neither. See R4 for what this means for the order.
2. **DESC₁ over I tests `inv` at the vertices,** at both variances, because I has no cells of dimension ≥ 2. A preserving map of fibrations over I is a cell of Fib(I) ≃ Desc. It is invertible iff its components on the two fibres are.
3. **The end comparisons in Lemma 3 are constant in B.** The ends p, q, and the cells of step 2 joining them to p₀, q₀, are maps and cells out of X ⊗ D² ⊗ U′, with no B. Lemma 1's cell is constant on the ends (R1). So every comparison on U′ ⊗ B ⊗ {0, 1} is pulled back from X ⊗ D² ⊗ U′, and the cylinder descends to the pushout U′ ⊗ ΣB, since ⊗ preserves pushouts.
4. **ΣB has its interval on the right,** in the form ⊤ ⊔ (B ⊗ ⟦D¹⟧) ⊔ ⊤ of `higher-inductive.md`. Step 1 of Lemma 3 needs this.

## 2. Precisions

- **R1 (Lemma 1, step 3: "constant on the ends").** The cell has to be vertical over I × I, not merely `inv` on the ends. This holds because δ is an equivalence in Fib(I) at both stages: over the target by DESC₁, and over the source by DESC₁ at v = −. So its inverse and the comparison are vertical, and their end components are identities. Lemma 2 needs identities there, since it descends along the collapse that contracts D¹ ⊗ {0} and D¹ ⊗ {1}.
- **R2 (Lemma 1, step 2).** δ is the map of commas induced by (1_I, 1_I, Δ). The comparison squares commute strictly (Δ ∘ 1 = Δ), so it is preserving by `k-core-inputs.md` Lemma 1. Say so, because that lemma states preservation for maps of commas with given squares.
- **R3 (the last step of Lemmas 2 and 3).** The joining cylinder has its parameter in the last gap, after ΣB. The enriched adjunctions X ⊗ – ⊣ X\– and – ⊗ Y ⊣ –/Y make it a cylinder of the curried 2-cell (⟦D²⟧ ▸ X\(I/Y)), so chapter 8's reading of `inv` in an inner gap applies, and (S-conj) concludes. State this, since the 2-cell sits in an inner gap.
- **R4 (the order).** `former-certificates.md` §7.1 builds ε^♮ from min : ⟦D¹⟧ × ⟦D¹⟧ → ⟦D¹⟧. Without (CONN), min is the multimap (I, I ▸ I) given by recursion on the left I (1₀ at 0, e at 1, the unitor square at e), into the lax residual. By the theorem it has mix(I | I), so it factors through I × I. So §7.1, and with it Step 1 of `eq-pt-derivation.md`, come after line 3 of the order in `reviews/components-test-check-2026-12-23.md` §4. The note's proof does not use §7.1, so there is no circle. The order should list this dependency.
- **R5 (the kernel change).** Spec §3.9 already lets (MIX-intro) take "U′ ⊗ 𝔻_{n′} for Y". The right form of (GLB-Σ), Y := U′ and Y := U′ ⊗ ΣB, is an instance by the note's argument (B := 𝔻_m gives 𝔻_{m+1}). So the spec change adds the instance (GLB-Σ) for Y, and removes (CONN) and `conn`. No premise form is added. (GLB) stays primitive in (MIX-intro) and is now used on both sides.

## 3. Things I tried that do not break it

- *A target with non-trivial parallel arrows.* Theorem′ needs Z posetal, and Lemma 1 is exactly where this is used. For a `grpd_2` target, step 4 of Lemma 3 fails, as the note says. So the target clause at (1, 1) for general targets is not claimed.
- *Y with the interval on the left of B.* Then the arrow of step 1 is not in the last gap, and Lemma 1 does not apply. The note excludes it (§4 item 4).
- *Using the meet of `truncation-of-initial-models.md` §5.2.* That would be circular, since the meet's mark is (CONN). Lemma 1 proves that parallel arrows are equal without it, from the commas, DESC₀ and DESC₁.
