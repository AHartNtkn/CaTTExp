# Reading: §§2 and 3 of `descent-proof-with-lifts-check-2026-12-23.md` (Lemmas N, T, R and Proposition B with lifts)

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Argument level. I wrote the earlier versions of this step (`fibrations-by-lifts-sheet-text.md` §3, PRs 3298 and 3302). Both were wrong: the first in the variable e, the second without the unit. f ; g is f first.*

## Verdict

**Right.** Lemmas N, T and R and Proposition B, part 1, hold as written, at argument level. There are three precisions (R1–R3), and none of them changes a statement. With them, the reading of the old Proposition B (`colimits-fibre-by-fibre-check-2026-12-23.md`) carries over to the form by lifts.

## Lemma N ✓

- The cell a ; ℓ_{t₁} is a point of Q at t₀, because its image over X is a ▹ p ; f₁. The filler makes that ≡ f₀ ; k, so its k-component is k, and its r-component is the filler followed by c. That needs the filler to be strong, which is exactly the hypothesis.
- The step "apply j to arrows of L and Q along φ" is j at W := ⟦D¹⟧-points over φ. Those are points of the whole objects L and Q, so Inv(P) covers them. It is the only place where the pointwise reading would not suffice, as test (b) of `fibrations-by-lifts.md` predicts.
- **R1.** The proof gives the inverse as the comparison of two representing objects, α(φ) and w₀. To write it as a term, as the sheet now does with N_F (§7), one needs both directions: δ from the arrow of Q along the constant φ, and δ′ from |ε⁻¹| along φ. `descent-comparison-form.md` §1a, steps 1–4, does this. Its step 4, that the two composites are identities, is the uniqueness half of Inv(P) on cells. ✓

## Lemma T ✓

- (i) The arrow (1_e, f) : (e, 1) → (e, f) has filler 1 ▹ p ; f ≡ f, which is strong. Lemma N gives ℓ_{(e, f)} ≅ ℓ_{(e, 1)} ; α(1_e, f). The unit derivation of the sheet text (§2) makes ℓ_{(e, 1)} the inverse of a_e. ✓
- (ii) (ℓ_t, |o|⁻¹) is strong by c. ℓ_t ; θ_t ≡ ℓ_t, and the base component of θ_t is an identity, by o and t. So P(θ_t) ≡ P(1), and θ_t ≡ 1 by the injectivity half of j. ✓

## Lemma R ✓

- **R2. S is well typed.** A point (a′, k, r) of Q is a strong arrow t → (e, 1) of T E, by r. It is a cell between maps Q → T E by (lift) at an arrow into the limit T E = E ×_X [I, X], whose clause for the directed entry takes r as the filler. So S := α(a′, k) ; a_e is a map of whole objects. ✓
- Step 1 uses that α preserves composites of arrows up to coherence. α is a map, so this is (coh). The step also uses the naturality of a at a′. a has type ≡, so its naturality at any arrow is invertible. ✓
- Steps 2 and 3 are as stated. In step 3, P(v) as an arrow of T E is ρ_t followed by η(v). This is the identification of arrows into T E by their components, again (lift) at an arrow. ✓
- Steps 4 and 5 give a two-sided inverse of P, so the four parts of Inv(P) are terms. ✓
- *Hypotheses.* a and t are used, and nothing else beyond α, o, ℓ and c. The counterexample of §1a there, a reflection, shows that a cannot be dropped. A reflection has an invertible α · ρ, but no unit a for which Lemma R applies.

## Proposition B, part 1 ✓

- Step 1: T P is the colimit of the T E_v. This is §1b there, (universal)⁻ at ≡ for the cartesian fibration P ×_X [I, X] → P. ✓ The other thread is moving (universal) at ≡ to a derived row ("Make the kernel uniform", `universality-from-last-structures.md`). The step then cites that derivation instead.
- **R3. Gluing a and t (step 2).** The text says the units "agree along the maps q, because the unit is determined by j". In detail: for a map of fibrations q : E_v → E_w, the composite q ; a_w restricted along η and a_v ; q are both ≡-cells α_w ∘ η ∘ q ⇒ q, given c_q. The ≡-cells between two maps form a contractible type here, because a is the unique cell under ℓ (the derivation of the unit in the sheet text). So they agree, coherently, and glue over the pseudo colimit. Say "unique under ℓ" in place of "determined by j". ✓
- Step 3: ℓ_v ; q_v and Tq ◃ ℓ_w agree up to c_q, because a map of fibrations sends lifts to lifts and two lifts are joined uniquely. So ℓ_P, a lax cell between maps out of T P, is glued from compatible components. θ_P restricts to the image of θ_v, which is ≡ 1. ✓
- Step 4 uses C-3: a cell between maps out of a **pseudo** colimit is invertible iff its restrictions are. That is right here, because every index cell is labelled. ✓
- Step 5 ✓.

## What changes elsewhere

- `fibrations-by-lifts-sheet-text.md`: the corrections of §5 there are made.
- Sheet §7: the canonical map of (universal) at → names the inverse of sq as the term N_F of Lemma N. No entry Inv(sq) is added.
