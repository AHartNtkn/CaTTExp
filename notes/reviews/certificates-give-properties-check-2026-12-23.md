# Check of `certificates-give-properties.md` (Theorem P)

*2026-12-23, thread "Extend classifiers and fibration colimits". This is an independent reading of PR 2661, by hand, at argument level. The three points of its §5 were read first. Ledger S97 (c), S101.*

## 1. Verdict

**Theorem P holds,** for the present kernel and for the kernel without marks, in C, D and Gl. Three precisions are needed, one for each point of §5. None of them changes the result.

## 2. The three points

**1. The cells of Step 2 in C: right.** The §4.1 recipe uses the following cells:
- premise `inv` cells (η, τ_ℓ, and the naturality cells of ε, read as C-invertibility);
- interchange cells with one of these as a factor. These are invertible by (INV-fac), which is the Gray localisation (L-inv) in C;
- the derived τ_r.

τ_r is a finite term in the premises and coherences, through the identity arrows. The fibre of Φ is contractible because Φ is invertible by finite cells. No `inv` concluded from a tower occurs. The recipe is a term at the generic pair, so it is a continuous family of paths over X₀ × X₀, and h(x₀, –) contracts X₀. This also uses completeness, to read invertible cells as paths. That holds in C and D (P4 of `reviews/kernel-without-marks-soundness-check-2026-12-23.md`).

**2. "The same r^♮ at every depth": right, with precision R1.** The fibred hom map p_{x,y} is a fibration *over the parameter* T = E × E, so its (CF-1) block uses the *relative* restriction map [⟦D¹⟧, Hom]_T^♮ → (p_{x,y} ↓ Hom_X)_T^♮. The derived triangle is available there because the derivation needs only identity arrows, and the vertical identity arrows over T exist.
- **R1.** The derivation of τ_r is cited at the point base (`comparison-triangles-check` §4; the Agda shadow `Descent/HalfAdjointCF1` is over the point). Step 3 needs it over a parameter T, in the relative cotensor. The argument is the same, but the note should say that it is read over T.
- Hom_E(x, y) is a limit term formed from p, as the note says, so nothing is chosen again.

**3. The clause functor preserves ω^op-limits: right once two things are fixed (R2, R3).**
- **R2. W depends on the deeper evidence.** (CF-wh) is `dist-pres` of whiskering, and `dist` at the hom level reads the lifts of the hom fibration's evidence. So Step 3 should read

      Ev^{≤n+1}(p) ≃ Σ_{e₀ ∈ X₀(p)} Σ_{e_h ∈ Ev^{≤n}_{cart}(p_{x,y} / T)} W^{≤n}(p, e₀, e_h),

  with e_h the evidence for the *one* hom fibration over T, not a Π over points. Since each factor is a property, the induction goes through as written.
- **R3. A negative occurrence.** `dist-pres` is "for every χ with Dist(χ), Dist(h ∘ χ)". Its domain Dist(χ) is read from the argument's evidence, so as written F is contravariant there, and "F preserves ω^op-limits" is not yet well-posed. The fix is to read Dist in the clause functor independently of the evidence. One can take GHF's cocartesian cells (`reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` §2, P1), or dist relative to any evidence, which is the same by (EI), `former-certificates.md` §9.2. Then F is built from Σ and Π over spaces that do not depend on the argument, evaluation of the argument at subjects, and pullback. So it preserves ω^op-limits. The terminal sequence converges at ω, and the kernel's evidence-relative `dist` agrees with this reading by 9.1–9.2 there.

## 3. The rest

- *Step 1, Steps 4–6:* right. The closure of (−1)-truncated maps under limits is the whole of Step 4. Uniformity follows because the recipe is a term, so it is natural in T.
- *§3, C:* the remark that "C only for certificates without towers" is not needed for Theorem P is right. Theorem P reads the `inv` entries of a tower as C-invertibility, while KS §46.1 is about the soundness of tower-concluded `inv`.
- *§3, Gl:* right in both kernels. For the kernel without marks it uses Claim 3.1 of `kernel-without-marks-rules.md`, which has its own check owner.
- *§4, what breaks Theorem P:* right. A free τ_r or a general r breaks it (the 1-categorical example of the soundness check, §2.1), and so does a proof-relevant clause. The demand on a new declared mark (a uniform ζ) is the right condition.
- *Second route:* Riehl–Verity in the (∞,ω) setting. I agree that the recipe route is the one of record.

## 4. Items

| Item | Owner |
|---|---|
| R1–R3: three sentences in `certificates-give-properties.md` | "Prove the whole kernel sound" |
