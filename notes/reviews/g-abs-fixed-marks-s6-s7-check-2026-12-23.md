# Check of §§6–7 of the researchers' note on (G-abs) with fixed marks

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level. The note is `conjectures/answered/g-abs-fixed-marks.md` (outbox commit f2fdacd4). "Get the groupoid core by comprehension" reads §§2–5. I read §§6–7, and §8 only where it bears on them. I tested each claim against the parametrized-spectra model of `g-abs-uses.md` §6, where (G-abs) fails, and looked for hidden uses of (G-abs) and (W).*

## Verdict

- **§6 is correct.** If r¹ is fully faithful, the whole (G-abs) row holds for r. The model agrees: at its counterexample r¹ is not fully faithful.
- **§7 is correct.** It derives (W_G) over a groupoid with complemented diagonal. In the model such groupoids are sets, where (G-abs) holds anyway, so there is no conflict.
- **No hidden use of (G-abs) or (W).** The inputs are GM, (EQ-pt), cell detection (`g-abs-uses.md` §5, checked in `g-abs-uses-s5-s7-check-2026-12-23.md`), FULL, (CYL-ind) at points, residuals, and universal coproducts. Each is derived or primitive without (G-abs).
- Four precisions, F1–F4.
- **§8 answers W1 of my check of `g-abs-uses.md` for finite height:** over a `grpd_d` target, (W) suffices.

## 1. §6: a section theorem when r¹ is fully faithful

**Against the model.** In parametrized spectra, take G = Y = (pt, Hℤ), q = 1 and r = 2 : P = (pt, Hℤ) → Y. This is the case where (G-abs) fails.

- P and Y are groupoids, so a = r¹ is the diagonal δr : P → P ×_Y P.
- The spectrum of P ×_Y P is Hℤ ×_{Hℤ} Hℤ ≃ Hℤ ⊕ Σ⁻¹Hℤ/2. δr is not monic, because its own diagonal has the non-zero fibre Σ⁻²Hℤ/2.
- So a is not fully faithful, and §6 does not apply.

More generally, for groupoids the hypothesis is that r is 0-truncated. That is the case n = 0 of the checked Proposition of `g-abs-uses-s6-check-2026-12-23.md` §2, so the two agree. It also agrees with `g-abs-one-type-fibres.md`, which separates 1-type fibres, outside §6's hypothesis.

**The proof, step by step.**

1. *a monic, δr fully faithful.* A fully faithful map is monic (`collage-rule.md` §4). The arrow comparison of δr is the diagonal of a, by commuting the two pullbacks. So δr is fully faithful, and monic.
2. *u_y.* Put u_y := t_{qy}(y, 1). This substitutes the point q y, which is defined in the context, for g, and the rules allow that. The claim that t_g(y, γ) ≃ u_y over y is (CYL-ind) along γ, with a motive that mentions the term t_g. It concerns points only.
3. *J.* Its body is the mark `inv` on E_p → 1, a map built from p, and FULL allows that. E_p is monic over 1, so the test means "E_p has a point". A point y lifts to u_y, because u_{r u_y} ≃ u_y by step 2 and rule 8, and E at (u, u) has the diagonal point.
4. *v fully faithful.* Its comparison is the pullback of a along J² → P², because J is full. So it is fully faithful. A generic point of its target lifts: α moves into Y_g through [I, Y] ≃ [I, Y]_G over G, which uses G's datum; then apply t_g, and the two FULL tests fix the ends. (EQ-pt) at the comparison makes v fully faithful. A second (EQ-pt) makes v `inv`. This is the core of the argument, and it is right. FULL turns "the value at y is u_y" into a full sub-object of P, and the fully faithful a lets (EQ-pt) assemble the section without forming the object of all sections.
5. *β and the positive levels.* β is the inverse of a fully faithful map over Y_g that lifts a generic point, by (EQ-pt). The higher lifts are pullbacks of a with fixed boundary. The `inv` lifts come by cell detection on Y → G.

**F1.** In step 4, where a generic arrow α is moved into a fibre Y_g, the target end changes by a path γ : q y′ ≅ g. The identification of t_g at that end with the prescribed point is step 2 at (y′, γ), not at (y′, 1). The text says "the preceding cylinder calculation"; this is the instance it means. It should be named.

**F2.** "Including preservation of invertibility" means the lifts of (LIFT-inv) for the row. It follows from cell detection (Corollary 2 of `g-abs-uses.md` §5) applied to Y → G. That corollary is now checked, with P1–P3.

## 2. §7: a map test over a groupoid with complemented diagonal

**Against the model.** In parametrized spectra, a groupoid (S, E) whose diagonal is a coproduct injection has E ≃ E ⊕ E on the diagonal, so E = 0, and S is a set with a complemented diagonal. Over such a G = ΔS, sections are families of points (step 2 of the checked Proposition), so (G-abs) holds there and (W_G) does too. The counterexample G = (pt, Hℤ) has no complemented diagonal, since G² has one point. So there is no conflict.

**The proof.**

1. *χ_D.* This is the pullback of G² ≃ G ⊔ N along 1 × q_D. It needs pullback-stable coproducts, which is (U-⊔) (`u-coprod-and-set-grpd-terms.md`, derived without (G-abs)). The summand over the diagonal is D itself.
2. *R.* It is a finite limit of residuals [B, A ⊔ 1], [A, A ⊔ 1] and [B, B ⊔ 1] with fixed domain, over G, followed by Core. A groupoid U has U ⊗ B ≃ U × B, by the source clause. So the maps U → C(R) are as described.
3. *The splitting.* I checked the algebra:
   - l₀ ≃ l₀ (1 ×_G p) σ ≃ pr_A σ = r₀;
   - σ p_U and 1 agree after U ×_G A → U × A, which is monic because the diagonal of G is a coproduct injection;
   - so p_U is `inv`.

   The converse is contractibility of l and r once p_U is `inv`. It uses two independent cancellations, and the remark on why one common inverse would not do is right.
4. *C(R) → G monic.* The kernel pair of C(R) → G is a groupoid U. Over U, the two projections give inverse data for the same p_U, and these data are contractible. So the diagonal is `inv`.
5. *GM.* A generic point g lifts, using p_g⁻¹ on B_g and the extra point on the complement. GM accepts data at a generic point. So C(R) → G is `inv`, and the value at U = G is an inverse of p.

**F3.** In step 4, "contractible with all their data" has to hold as a statement over U, not only at points. The converse in step 3 gives it over every groupoid U, because it is proved there for an arbitrary U. The text should say that the converse is used at the kernel pair.

**F4.** "This includes G = ℕ" needs the decomposition ℕ² ≃ ℕ ⊔ N to be constructed in the kernel. The note does not do this. It should come by double recursion from INIT, using disjointness and injectivity of the successor, which are DESC facts for ℕ = μ(X; z, s). That is a short derivation, but it is not written. Until it is, ℕ is an example and not a proved instance.

**Scope.** §7 is a derivation of (W_G), not of (G-abs). In the model it adds nothing beyond sets. Within the kernel it is the first derivation of (W_G) for a class of non-truncated A and B.

## 3. Bearing on the rule change

My check of `g-abs-uses.md` (W1) found no reduction of (W_G) to (W) in general. §8 of this note gives one when the target B is `grpd_d` for a finite d.

- The induction is over the path groupoid of G and then over C(A)².
- Its hypothesis is the "over a groupoid, `inv` on fibres" form that W2 asks for.
- D⁻, D⁺ and (EQ-pt) finish it.

So (T-hom-pt) is covered by (W), conditionally on (W). §§2–5 claim that the higher cores need neither (W) nor (G-abs); "Get the groupoid core by comprehension" is checking that.

What still needs (W_G) at arbitrary height is (Det) and (Det°) at a general S, if they are still used after §§2–5. So the spec change of `g-abs-uses.md` §8(d) stands as I recommended: (INV-grpd) in its form for maps. If §§2–5 hold and nothing else uses (Det) at unbounded height, (W) is enough.

## 4. Open items

| Item | Owner |
|---|---|
| F1–F4 noted where the answer is filed in `answered/` | "Check the strict inner interchange proof" (moving the note) |
| F4: ℕ² ≃ ℕ ⊔ N in the kernel | the same |
| Do the uses of (Det) at unbounded height survive §§2–5? This decides (W) against (W_G) | "Get the groupoid core by comprehension" (reading §§2–5) |
