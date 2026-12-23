# Localising a family at a family of arrows not indexed by a groupoid

*2026-12-23, ledger S115, "Settle the kernel mark judgment", at the coordinator's request. Argument level, **read, holds with two corrections, made** (`reviews/localisation-of-families-check-2026-12-23.md`, L-1 and L-2). This is the case that the reading of `equivalences-without-directed-descent.md` (§3 of its check, PR 3330) left open: Proposition B′ of `lost-results-still-wanted.md` §2.3, and step K2 of `reviews/yoneda-kan-check-2026-12-23.md`, for a family w : V ⊗ I → E with V not a groupoid.*

## 0. Answer

**With the present rules it holds**, for every V and every base. The step that was open is (C2)⁻ for one cartesian fibration. (C2)⁻ is derived from (effective) at → (Corollary 3 of `second-variance-from-the-first.md`). **It does need descent at →**, but the kernel has that rule anyway, and it cannot be dropped: (effective)⁺ at → is independent of the other rules (`descent-is-effectivity.md` §8). So the item is closed. The row "colimits and localisations of families" in the table of `equivalences-without-directed-descent.md` §4 keeps D→ for a general V, as it says.

## 1. The step

Let C be the base, E a fibration over C, and w : V ⊗ I → E a family of vertical arrows. Let L := E[w⁻¹] be the pushout of V ← V ⊗ I → E. For c : K → C put P := V ×_C (C ↓ c), a cartesian fibration over V by base change of C ↓ c → C (lift→, no descent). The proof of B′ needs:

> **(K2′)** Q := (V ⊗ I) ×_V P → P is the localisation at the cells y ⊗ c, for y a cell of P of any dimension: the I-direction with P as a parameter.

*(Corrected, L-2: the first version said "at the arrows (p, 0) → (p, 1)". That is false when V has non-invertible arrows. For C = ⊤ and V = I, Q = I ⊗ I, and inverting the two arrows across leaves a 2-cell that need not be invertible.)*

*Proof from the present rules.*
1. By (C2)⁻ for the cartesian fibration P → V, Q is P ⊗ I with its squares inverted at the arrows that are vertical over V. (C2)⁻ is Corollary 3 of `second-variance-from-the-first.md` (read twice). It rests on (effective)⁺ at → and on (universal) at ≡, with no circle once read with §4 of `descent-is-effectivity.md` (`reviews/second-variance-from-the-first-reading-2026-12-23.md` §5). *(Corrected, L-1: the first version also cited the dual of Corollary 3 of `descent-is-effectivity.md` §3 with (effective)⁻ from its §5. That route is circular: its dual needs (effective)⁻ with L⁻(h), which §5 gives only through (C2)⁻.)*
2. A map P ⊗ I → Z that inverts every cell y ⊗ c is a map I → P\Z whose arrow is invertible: a lax transformation whose components and naturality cells of every dimension are invertible. So it factors through ⟦J¹⟧, the free invertible arrow. ⟦J¹⟧ ≃ ⊤, and P ⊗ – preserves this equivalence (it is a left adjoint, by the closure of §6 of the sheet). So the map factors through P, uniquely. The vertical squares inverted in step 1 are among the y ⊗ c, so they change nothing. ∎

The pushout V ← V ⊗ I → E inverts exactly these cells, since V ⊗ I → V is V ⊗ (I → ⟦J¹⟧). So (K2′) is what B′ uses.

The rest of B′ then goes as written, with part 1 of Proposition B in the form by lifts (`reviews/descent-proof-with-lifts-check-2026-12-23.md` §3). The cells a, o and t descend to L, and θ_L is invertible because its restriction to T E is.

## 2. Without descent at →

The question that is left is whether (K2′) holds for every V *without* (effective) at →. This matters only for counting which rows need that rule, since the rule stays.
- *No refutation from the usual model.* In ω-categories with × in place of ⊗, all rules hold but descent at → (`descent-comparison-form.md` §4a). There (V × I) ×_V P = P × I and (K2′) holds trivially. So that model does not separate (K2′) from the other rules.
- *The pushout form needs nothing.* If L is defined as the pushout of E ← (V ⊗ I) ×_V P₁ → P₁ with P₁ := V ×_C [I, C], then B′ holds without descent at →, by the argument of the check's §3. What needs (C2)⁻ is only that this L is the plain localisation E[w⁻¹].

A model that refutes (K2′) without descent at → would need ⊗ to differ from × while descent at → fails. The model of `cells-of-structures.md` §3 is of that kind. I have not computed (K2) in it, and it is not worth doing for a row count, so I leave it.

## 3. Items

| Item | Owner |
|---|---|
| A reading of §1 | done (`reviews/localisation-of-families-check-2026-12-23.md`), L-1 and L-2 made |
| (K2′) without descent at → | not pursued: it only affects which rows count as needing D→ |
