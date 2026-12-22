# Second reading: INIT's lax-level clause and the pointwise model (kernel-soundness review §5)

*Thread "Check the DJ over L derivation", 2026-12-22. Subject: `reviews/kernel-soundness-2026-12-22.md` §5, "the pointwise model on [⟦Dᵏ⟧, A] does not exist for every positive Δ". Sources read: spec §9.3 (BREP, INIT, the derived "(higher)" clause, INIT-lax), `marked-init.md` Lemma 2.1 and Theorem L, `binder-representability.md` §2 step 5, and `kernel-soundness.md` §9.*

## Verdict

**The claim is true, and it is slightly broader than stated.**
- For positive Δ with a non-invertible operation whose source mentions X and has the wrong shape, the lax cotensor A/⟦Dᵏ⟧ (maps W → [⟦Dᵏ⟧, A] are W ⊗ Dᵏ → A) carries no pointwise model. This already fails for one concrete model A in ∞Cat (§1).
- So the derived clause "a level-k cell between model morphisms is a model morphism into [⟦Dᵏ⟧, A] with the pointwise model" is **false as stated** for such Δ. Lemma 2.1, Theorem L (INIT-lax), the last sentence of B.1 step 5 and kernel-soundness §9 (i) inherit the problem.

**No kernel rule is unsound.**
- INIT-J1 and INIT-J2 are about strong morphisms and invertible cells. They are sound for every positive Δ: the free-loop argument of step 5 uses σ^{S¹} = σ ×_{σ×σ} σ, a pseudo limit, never the lax cotensor.
- BREP's own rules are sound for every positive Δ. That includes its "(higher)" clause (Λ on cells, apex W ⊗ Dᵏ), which is a statement about maps out of W ⊗ Dᵏ into one object.

So the change is to restrict the *derived* lax-level statements by a side condition (§2). This is a correction of a derived theorem and its proofs, not of a rule.

## 1. The counterexample

Take Δ = (X, x : ⊤ → X, f, g : X → X, α : f ⇒ g), with α unmarked. (The point is only there to make μΔ non-empty; it plays no role below.)

Take the model A := I ⊗ I, with:
- f(y, t) = (y, 0) and g(y, t) = (y, 1);
- α : A ⊗ D¹ → A the map I ⊗ I ⊗ D¹ → I ⊗ D¹ = A that collapses the middle factor;
- x = (0, 0).

The ends are f and g. At the edge κ = β ⊗ 0 : (0, 0) → (1, 0), the naturality cell of α is the Gray cell β ⊗ i : u₀ ; (β ⊗ 1) ⇒ (β ⊗ 0) ; u₁. In the notation of spec conventions §3 this is α_a ; gκ ⇒ fκ ; α_b.

A pointwise α′ on A/⟦D¹⟧ needs, at the object κ, an arrow of A/⟦D¹⟧ from fκ to gκ whose components at the two time ends are α_a and α_b. That is a map D¹ ⊗ D¹ → A in which the first factor is α's direction and the second is time. By the Steiner rule its filler runs from (time path at the source) ; (α at time 1) to (α at time 0) ; (time path at the target). So it needs a cell fκ ; α_b ⇒ α_a ; gκ, that is, (β ⊗ 0) ; u₁ ⇒ u₀ ; (β ⊗ 1). In I ⊗ I the hom from (0, 0) to (1, 1) is the walking arrow U → L, with U = u₀ ; (β ⊗ 1) and L = (β ⊗ 0) ; u₁. There is no cell L ⇒ U.

So no model on A/⟦D¹⟧ has pointwise f′, g′ and evaluation maps that are model morphisms, not even at one object. ∎

The same shape mismatch occurs for:
- a source X ⊗ F, where (Y ⊗ F) ⊗ Dᵏ → (Y ⊗ Dᵏ) ⊗ F would need an exchange of F and Dᵏ;
- a source X ⊗ X, which would need a Gray diagonal Dᵏ → Dᵏ ⊗ Dᵏ through which the time slot moves;
- a source [K, X] with K positive, since [K, [Dᵏ, A]] and [Dᵏ, [K, A]] differ by the order of K and Dᵏ;
- **also a target** Hom_X(x, y) or [K, X], when the operation's source mentions X. This case is not in the review. Hom_{A/⟦D¹⟧}(cx, cy) has as points the pairs f₀, f₁ with a cell **f₁ ⇒ f₀**, the reverse of the points f₀ ⇒ f₁ of [⟦D¹⟧, Hom_A(x, y)]. So "positive targets commute with the lax cotensor" (kernel-soundness §9 (i)) is false for Hom targets up to this reversal. Smallest case: (X, x, y : ⊤ → X, e : X → Hom_X(x, y)).

Operations with X-free sources are always fine. Their pointwise versions are the composite with the diagonal c : A → A/⟦Dᵏ⟧, by functoriality of the target. Endpoints of Hom targets are points, so they are constants. Operations whose sources are built from X, ×, F ⊗ X, finite limits and colimits, with targets X, ⊤ and finite limits of these, are fine, by the evident right strength S(Y) ⊗ Dᵏ → S(Y ⊗ Dᵏ).

## 2. The weakest side condition

The derived lax-level clause is well posed, and then true by INIT-J1/J2 at the pointwise model, exactly when the pointwise model exists. A syntactic sufficient condition, decidable by the positivity walk:

> **Correction (2026-12-22, ledger S82 D2, `spec-collapse-audit-2026-12-22.md` §2).** The `inv` escape below is false as stated. An `inv` cell r : u ⇒ v : S → T passes only when S and T are right-strong and u, v go through right-strong objects; the argument "the mismatched cells are invertible" fails because r is natural only along squares that are arrows of S(A), and with S = X/K (K = BN) the needed square has the other orientation. The `grpd` escape covers `grpd_1` carriers only; ‖A‖_n for n ≥ 1 passes because the entries an object mark unfolds to are exempt (the datum is a property, A/⟦Dᵏ⟧ has it by (T-exp)). "Finite limits" means pseudo limits. The current statement is spec §9.3.

> **(PW)** Every operation of Δ whose source mentions X either is `inv`-marked, or has a carrier marked `grpd` (more generally, a carrier mark forcing the relevant mixed cells to be invertible), or has its source in the right-strong grammar (X, X-free objects, ×, F ⊗ X, finite limits, colimits) and its target in X, ⊤ and finite limits of these.

The `inv` and `grpd` escapes work because the mismatched cells are then invertible, so the opposite filler is the inverse. An `inv` cell variable is invertible in the lax functor hom, so its naturality cells are invertible too. (PW) is also necessary in the sense of §1: each excluded shape has a model in ∞Cat with no pointwise model.

**Does swapping the cotensor's orientation fix it? No.**
- With time first (maps Dᵏ ⊗ W → A), §1's α case works, and so do X ⊗ F, [K, X] and Hom targets: Dᵏ ⊗ (Y ⊗ F) = (Dᵏ ⊗ Y) ⊗ F, and [K, –] commutes with it.
- But F ⊗ X now fails, and X ⊗ X fails in both orientations.
- Swapping also changes the theorem. Time-first cells are the oplax cells Dᵏ ⊗ W, not the spec's k-cells between maps (W ⊗ Dᵏ, §9.0), and Theorem L would become a statement about the oplax hom.

So neither orientation covers every positive Δ. Keep the spec's orientation and add (PW). The mirror condition gives the oplax statement, if it is ever wanted.

## 3. The examples in use

| Example | Meets (PW)? |
|---|---|
| ℕ, lists, finitary W-types, trees (sources X, B × X, Xⁿ) | yes |
| Colimits and free objects as initial models (cocone contexts, Δ_Γ, R-A⁺: X-free sources) | yes |
| Non-recursive HITs and cell complexes, directed circle, Gray suspension (X-free sources) | yes |
| Chapter 8's U ⊗ V, unit, residuals (X-free sources) | yes |
| ‖A‖_n (hub-and-spoke sq out of P_{n+2}(X)) and ‖A‖₋₁ via sq : π₁ ⇒ π₂ | yes: by the `grpd_1` carrier for n ≤ 0, by the object-mark exemption for n ≥ 1 (corrected 2026-12-22) |
| Image Im_B(v) (r : π₁ ⇒ π₂ over X ×_B X, `inv`) | yes, by `inv` (X ×_B X and X right-strong) |
| The lax walking-idempotent context (X, x, sq : π₁ ⇒ π₂ lax, no `grpd`) | **no**. Its lax initial model is already open (F11e(c)) |
| Any (X, X ▸ X) entry (Gray monoids), or a non-invertible cell out of X | **no** |

Nothing that the kernel currently derives through the lax-level clause uses a context outside (PW), as far as I can find. Theorem L is used for INIT-lax over ℕ (`HIT.LaxRec`) and the uses in §9 are over cocone-shaped contexts.

## 4. What else needs the condition

- **BREP's rules: no.** Λ on cells at apex W ⊗ Dᵏ is the universal property of one object at a cell of the apex, and needs no model on a cotensor. (C1) and (C3) are about Λ and cone cells. (C2) and (C4) at *invertible* levels are about the space of strong model morphisms. All of these are fine for every positive Δ.
- **Yes:** (C2) and (C4) read at directed levels; spec §9.3's derived "(higher)" line; `marked-init.md` Lemma 2.1 (its arrow component lives in T_w([⟦D¹⟧, B])) and Theorem L / INIT-lax; the last sentence of B.1 step 5 ("the lax and directed levels … are covered by the same statement"); and kernel-soundness §9 (i). For the last, replace "every (∞,ω)-functor has S([D¹, M]) → [D¹, S(M)] by acting on cells" with (PW), and also note the Hom-target reversal.

## 5. Recommended changes

1. Spec §9.3, derived "(higher)" line and INIT-lax: add "for Δ satisfying (PW)". State that INIT-J1/J2 at all invertible levels hold for every positive Δ.
2. `marked-init.md` Lemma 2.1 and Theorem L: same hypothesis.
3. `binder-representability.md` §2 step 5: restrict the last sentence to (PW).
4. `kernel-soundness.md` §9 (i): restrict to (PW) and fix the "targets commute" sentence.
5. Agda ("Encode BREP β on cells and telescopes"): if any module encodes the pointwise model on a cotensor for general telescopes, it should carry (PW) as a hypothesis or restrict to map-only telescopes. The 1-truncated encodings of map-only telescopes are unaffected. The §1 counterexample is small enough to machine-check in a strict 2-category, with I ⊗ I as a four-object 2-category with one 2-cell.

## Addendum: the multimap review's counterexample (`reviews/multimap-interpretation-2026-12-22.md` §5, PR 1391)

This is **the same problem**, found independently, and that review's counterexample is **correct**.
- Its source X ⊗ W (X in a non-last list position) is the X ⊗ F case of §1 above. Its "right residual X/P" targets are the [K, X] and Hom targets above, since Hom_X is a fibre of X/⟦D¹⟧. Its directed cell operations out of X are §1's α case.
- I checked its argument. The comparison at M = D, restricted to the identity point, gives W ⊗ D → D ⊗ W, which preserves the W-edges and D-edges. By the Steiner rule, the generating cell of W ⊗ D has source path "D first, then W". In D ⊗ W that path is the *target* path. So the map needs a cell in the hom [1] going the wrong way, and there is none. ∎
- Its positive cases match (PW): X only in the last position, left residuals P\X, X-free sources, and finite limits and products.
- Its mirror remark agrees with §2 above: the mirror cotensor handles X in first positions, gives the oplax statement, and fails for X ⊗ X.
- Its remark that "every open kernel term is an (∞,ω)-functor" fails for X ⊗ W is right in the enriched sense used in §9 (i). X ↦ X ⊗ W is a functor on maps but has no strength for the lax cotensor.

**Rules touched (both reviews agree).** None of the stated rules is unsound. INIT-form, INIT-J1, INIT-J2 at invertible levels, and all of BREP's clauses, including Λ on cells at W ⊗ Dᵏ, hold for every positive Δ. The statements to restrict by (PW) are:
- the derived "(higher)" line of spec §9.3 and INIT-lax (derived, also in §9.3);
- `marked-init.md` Lemma 2.1 and Theorem L;
- the last sentence of B.1 step 5;
- (C2) and (C4) if read at directed levels;
- `kernel-soundness.md` §9 (i).
