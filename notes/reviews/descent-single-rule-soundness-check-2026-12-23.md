# Check: `descent-single-rule-soundness.md` (PR 3411) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. The points checked: that Proposition E's identification does not use (effective), and that the ⊗-cylinder and "any h" at → are handled, not only fibred maps. Argument level.*

## Verdict

**Proposition E holds, and so do §§2–4.** The identification of the pushout with the total object uses no descent. "Any h" is handled throughout: what is used is that the naturality square σ is of type ≡, never that h preserves lifts. Two write-ins follow (P-1, P-2), both one sentence. Neither is a gap.

## Proposition E

**(⇐) at ≡.** E ×_S (B ⊔_A C) ≃ ι_B*E ⊔ ι_C*E is universality at ≡. That is derived from last structures with a source N ×_P X (`universality-from-last-structures.md`, read). No descent. ✓

**(⇐) at →.** The map P(t) → E is invertible by `descent-is-effectivity.md` Proposition 2. I checked its inputs against that note, and they are those listed: Lemma 1 (Π(E, Z) is a family of the other variance), universality at ≡, the entry Inv(P) of Fib, and (lift) at an arrow, or (pairs) if the sheet adopts it. Proposition 2 is stated for **any** fibration over A ⊗ I, not one given as a glue. So it applies to the F that (Glue_→) provides. ✓
- *The cylinder.* (A ⊗ I) ×_A E₀ is the pullback along A ⊗ I → A ⊗ ⊤ ≅ A, by (A1) and the unit of ⊗. That is the ⊗-cylinder, not A × I. The difference is what Proposition 2 is about: maps out of the pullback are multimaps (E₀, I ▸ Z) with the vertical squares inverted, and not all multimaps. ✓
- *Any h.* (Glue_→) asks for F with transport h for arbitrary h. In C this is Loubaton's lax transformations (Prop. 4.1.3.28, Cor. 4.1.3.30), and the proof uses nothing about h but t ≅ h. ✓

**(⇒)** uses (glue-tr), which needs the first clause. It is assumed on that side. ✓ The second clause is checked on the legs: m₀(e) goes to the transport of e along the identity. ✓

## §2, Theorem R

- *Pointwise.* A pushout of a pullback, with S pointwise, is pointwise. ✓
- *Transitions, step 3.* τ_u = Φ(u₀, u₁, σ). Here u₀ and u₁ are vertical maps of fibrations, being transitions in Fib_J. σ is the naturality square of h, of type ≡ because naturality in 𝒱^J is strong. h itself is arbitrary. The Theorem of `descent-comparison-form.md` §3 asks exactly this: maps of fibrations at the ends, and σ of type ≡. ✓ **"Any h" is handled.**
- **P-1.** Step 3 identifies τ_u on the cylinder piece "elementwise", (x, i, e) ↦ (x, i, u₀ e). Maps out of (A ⊗ I) ×_A E₀ are not determined by their values at pairs (x, i), since A ⊗ I has Gray cells that are not pairs. They are determined by the multimap (E₀, I ▸ Z) at the end 0, together with the inverted squares. That is (a) of `descent-comparison-form.md` §1, which the sheet derives, equivalently Proposition 9 step 1 of `descent-is-effectivity.md`. Say that the comparison τ_u ≡ Φ(u₀, u₁, σ) is made there, on E₁ and on that multimap.
- At ≡ the use of (DESC-maps) in 𝒱 is fine (derived, sound). ✓

## §3, T5

- *Componentwise.* (A ⊗ I)^Gl is componentwise with (G2). The pullback is componentwise because G preserves limits, and the pushout because colimits are componentwise. ✓
- **P-2.** The structure map of S^Gl passes through (G2), which is not invertible. So "λ on the cylinder piece is (x, i, e) ↦ (φ(x, i), ψ₀ e)" is again elementwise, and should be read through P-1. λ and Φ(ψ₀, ψ₁, σ) agree on E_{1,C}, and on the multimap (E_{0,C}, I ▸ F′) at the end 0. There the image of the generating arrow under φ_S is G of the syntactic one, by the formula for (G2) on labelled pairs (`canonicity-new-kernel-assembled.md` §17.3). By (a) in C^{(J)} they are then ≡. With this, λ preserves lifts by the Theorem of §3 in C^{(J)}. ✓
- "Any h" again: h_C is arbitrary, and σ is the glued cell, which is of type ≡. ✓

## §4 and §5

- The rule's type is a property, so its transition cell is determined. ✓
- λ exists without descent, as the map induced on a pushout in a comma category. ✓
- The old §15 becomes a check of a derived body, and its inputs are now consequences of Proposition E in C. ✓
- §5: the D-image of (effective) is a derived term, not a rule instance. ✓

## For Theorem R

The note replaces `theorem-r-proof.md` §4.9′ (b) and (c). I will point §4.9′ at it, keeping (a) and the old (b) and (c) as the record.
