# Localising a family at a family of arrows not indexed by a groupoid

*2026-12-23, ledger S115, "Settle the kernel mark judgment", at the coordinator's request. Argument level, **unread**. This is the case that the reading of `equivalences-without-directed-descent.md` (§3 of its check, PR 3330) left open: Proposition B′ of `lost-results-still-wanted.md` §2.3, and step K2 of `reviews/yoneda-kan-check-2026-12-23.md`, for a family w : V ⊗ I → E with V not a groupoid.*

## 0. Answer

**With the present rules it holds.** The step that was open is (C2)⁻ for one cartesian fibration. (C2)⁻ is derived from (effective) at →, in two read proofs. **It does need descent at →**, but the kernel has that rule anyway, and it cannot be dropped: (effective)⁺ at → is independent of the other rules (`descent-is-effectivity.md` §8). So the item is closed. The row "colimits and localisations of families" in the table of `equivalences-without-directed-descent.md` §4 keeps D→ for a general V, as it says.

## 1. The step

Let C be the base, E a fibration over C, and w : V ⊗ I → E a family of vertical arrows. Let L := E[w⁻¹] be the pushout of V ← V ⊗ I → E. For c : K → C put P := V ×_C (C ↓ c), a cartesian fibration over V by base change of C ↓ c → C (lift→, no descent). The proof of B′ needs:

> **(K2)** Q := (V ⊗ I) ×_V P → P is the localisation at the arrows (p, 0) → (p, 1).

*Proof from the present rules.*
1. By (C2)⁻ for the cartesian fibration P → V, Q is P ⊗ I with its squares inverted at the arrows that are vertical over V. (C2)⁻ is Corollary 3 of `second-variance-from-the-first.md` (read twice), or the dual of Corollary 3 of `descent-is-effectivity.md` §3 with (effective)⁻ from its §5 (read). Both rest on (effective)⁺ at → and on (universal) at ≡, with no circle (`reviews/second-variance-from-the-first-reading-2026-12-23.md` §5).
2. A map P ⊗ I → Z that inverts every arrow (p, 0) → (p, 1) and the vertical squares factors through P ⊗ ⟦J¹⟧, with ⟦J¹⟧ the free invertible arrow. ⟦J¹⟧ ≃ ⊤, and P ⊗ – preserves this equivalence (it is a left adjoint, by the closure of §8 of the sheet). So the map factors through P, uniquely. ∎

The rest of B′ then goes as written, with part 1 of Proposition B in the form by lifts (`reviews/descent-proof-with-lifts-check-2026-12-23.md` §3). The cells a, o and t descend to L, and θ_L is invertible because its restriction to T E is.

## 2. Without descent at →

The question that is left is whether (K2) holds for every V *without* (effective) at →. This matters only for counting which rows need that rule, since the rule stays.
- *No refutation from the usual model.* In ω-categories with × in place of ⊗, all rules hold but descent at → (`descent-comparison-form.md` §4a). There (V × I) ×_V P = P × I and (K2) holds trivially. So that model does not separate (K2) from the other rules.
- *The pushout form needs nothing.* If L is defined as the pushout of E ← (V ⊗ I) ×_V P₁ → P₁ with P₁ := V ×_C [I, C], then B′ holds without descent at →, by the argument of the check's §3. What needs (C2)⁻ is only that this L is the plain localisation E[w⁻¹].

A model that refutes (K2) without descent at → would need ⊗ to differ from × while descent at → fails. The model of `cells-of-structures.md` §3 is of that kind. I have not computed (K2) in it, and it is not worth doing for a row count, so I leave it.

## 3. Items

| Item | Owner |
|---|---|
| A reading of §1 | requested from the coordinator |
| (K2) without descent at → | not pursued: it only affects which rows count as needing D→ |
