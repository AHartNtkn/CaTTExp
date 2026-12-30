# Building trinit in the native checker: plan

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. Ledger E32 (1), S74(b). Source: `truncation-of-initial-models.md` (Theorem T, Lemma F, §§3–4), §7 item 1 there.*

**2026-12-30: for ℕ this is done in another way.** `nat-is-a-set-by-recursion.md` gives the datum from recursion and two families, without (U-⊔), the order or the height, and vignette 184 has the terms. The steps below are still the plan for the other signatures, unless that proof carries over (S94).

Since K33 the checker refuses `trunc n` for an initial model: (T-init) is derived and the checker has no term for it. This note lists what the term `trinit_Δ` needs, in the order of the proof, what the checker has for each step, and who builds what is missing. The target is the smallest real instance, ℕ at n = 0 ("ℕ is a set"), as a checked `.ktt` library that the producer registers the way T-cum lemmas are registered (K24), so that `trunc_witness` can return it.

## The steps for ℕ, n = 0

S(Y) = ⊤ ⊔ Y. P := P₂, the object of parallel pairs of 1-cells. h_C : P(C) → P(C) is (u, v) ↦ (u, u).

| Step | What it needs | In the checker |
|---|---|---|
| L1. ℕ ≃ ⊤ ⊔ ℕ (Lambek) | INIT, the coproduct ⊤ ⊔ ℕ as a μ, INIT-J2 | yes: μ, rec, cone (05, 09) |
| L2. P(ℕ) ≃ P(⊤) ⊔ P(ℕ) | P preserves the coproduct: a map W → A ⊔ B splits W (spec §9.2, (U-⊔)) | **no**: needs the (U-⊔) clause (`truncation-of-initial-models.md` §7 item 1) |
| L3. h_ℕ commutes with L2 | naturality of h, fill at ⊤ (P(⊤) ≃ ⊤) | partly: ⊤'s filler is T-lim built at the empty diagram (K24) |
| F1. Y := P(ℕ) ⊔ ⊤, a_⊥ : S(Y) → Y | coproduct recursion, (U-⊔) for the case split | needs (U-⊔) |
| F2. Φ : L\Y → L\Y, the transpose of a_⊥ ∘ S(f) ∘ a⁻¹ | residuals, evaluation, currying (K14), a⁻¹ from L1 | yes in principle: `lres`, `evl`, `cutc` |
| F3. r : ℕ → L\Y by recursion | INIT into a residual | yes |
| F4. lt : ℕ × ℕ → ⊤ ⊔ ⊤, max, the height ht | recursion; L ⊗ ℕ ≃ L × ℕ, which uses ℕ `grpd_1` by (O-init-g) | recursion yes; the ⊗/× comparison needs ℕ's grpd_1 datum, which (O-init-g) gives as a lemma through the k-core (`groupoid-core.md` §1.31): **not built** |
| F5. q_h satisfies Φ's recursion | case split of L × ℕ along lt | needs (U-⊔) |
| F6. r ≅ q_h, q_1 (INIT-J2) | cone along a strong model morphism | yes |
| F7. restriction along (1, s ∘ ht); in_L full and mono | Prop. U: coproduct inclusions are full and mono | **no**: needs disjointness, from gluing ⊤ and ∅ over ⊤ ⊔ ⊤ (DESC₀, K15) and (U-⊔) |
| T4. fill_ℕ from h_ℕ ≅ 1 | conjugation by the boundary family (the lid lemma, `grpd-datum.md` §4.1 (b)) | composition, inverses, (INV-fac), (COH-inv): yes; the lemma itself is not written as terms |
| grpd datum | (O-init-g) at k = 1 | not built (E32 (9a)) |

## (U-⊔) from kernel rules (2026-12-23)

"Verify coherence for homwise Steiner diagrams" handed (U-⊔) to this thread. It is not a kernel rule (the sheet's §7 has none), so it is not added as a clause. From the sheet it is: for f : W → A ⊔ B, glue R_μ(W, f) by (DESC₀); (DESC-univ) makes colim[E] → glue `inv`; (DESC₁) with θ the inverse of the pieces' comparisons gives v : glue → W over A ⊔ B, (DESC₁) again the map back, and (DESC₂) with (LIFT-inv) the two `inv` cells. The step that the checker cannot take is (DESC₁) at u′ = (W, f): it needs (W, f) to be an object of Fib(A ⊔ B), that is, `cocart` evidence for f. For an arbitrary W that evidence is Lemma G0's explicit data (spec ch. 9 §9.2), a scheme instance, and the checker has neither schemes nor evidence (S85, held until S101). The same gap is in K15 itself: its pieces are `cocart` on the checker's word (E32 (9c)). So (U-⊔), and with it L2, F1, F5 and F7 below, wait for the scheme and evidence layer.

## Order and owners

1. (U-⊔) from (DESC₀), (DESC-univ), (DESC₁), (DESC₂) and `cocart` evidence (above): this thread (handed over by "Verify coherence for homwise Steiner diagrams"), after the scheme and evidence layer (S85, held until S101).
2. The lid lemma at level 1 as a `.ktt` lemma (T4), independent of (U-⊔): this thread, now.
3. F2, F3 and the parts of F4 that are plain recursion (lt, max on ℕ as multimaps (ℕ, ℕ |> ⊤ ⊔ ⊤)): this thread, now.
4. ℕ's grpd_1 datum by (O-init-g): with E32 (9a), this thread, after S101 settles whether marks stay.
5. L2, F1, F5, F7 on top of (U-⊔): this thread, after step 1.
6. Assembly and registration (`-- kcheck: trunc-init NAME`), and the general signatures of §1: this thread.

(T-hom-pt) needs DESC₁ at both variances, (G-abs) and cocartesian fibrations (`rule-replacements.md` Part B), none of which the checker has. It stays open with this thread after (T-init).

## Review of this plan (2026-12-23)

`reviews/t-init-terms-plan-check-2026-12-23.md` (PR 2609): the plan follows Theorem T and Lemma F, and gives the term from the present rules once (U-⊔), ℕ's grpd_1 datum and the lid lemma exist as terms. Its points, and what changes here:
- **T1.** In F4, ht is the height on P(ℕ): the 0-source, then ℕ's height.
- **T2.** ℕ's grpd_1 gates more than L ⊗ ℕ ≃ L × ℕ: lt, max and the diagonal (1, s ∘ ht) : L → L × ℕ are read on products, and the diagonal has no counterpart into L ⊗ ℕ. So step 3 can build lt and max as multimaps out of ℕ ⊗ ℕ now, but their use waits for step 4 (the ch. 8 product row, through the gap-mark source clause).
- **T3.** For (O-init-g) at k = 1, take the Core_def route (needs (MIX-refl) and (MIX-iso), written down), not the closure route, which rests on the unchecked `localisation-from-descent.md`.
- **T4.** Under S101 every `inv` in the plan becomes a ≡ cell, and the `.ktt` terms would be rewritten. The lid lemma (vignette 48) is the most mark-heavy step; it stays as a check of the shape, and its ≡ form is written when S101 is settled.
- **T5.** (U-⊔) needs evidence only over a discrete base: compose f with A ⊔ B → ⊤ ⊔ ⊤ and split there (the spec's T-coprod row, Lemma G0). Over ⊤ ⊔ ⊤ the `cocart` structure of f is still evidence (Lemma G0's data); taking it on the checker's word would add a case to E32 (9c), so this waits for the evidence layer too, but it shrinks what that layer must express to fibrations over a discrete base.
