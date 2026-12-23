# Independent reading: (unit) by contraction (ledger S117)

*2026-12-23, "Check kernel derivations and decidability". This is the independent reading that S117 asks for, of `morphisms-by-contraction.md` §9 and of the sheet as merged in PR 3526 (§6 *The rule*, *Inputs beside the carrier*, §11 *Uniqueness*). Its author did not propose the form. The attack is `kernel-combination-attack.md` §11, rows 1–13. Argument level.*

## Verdict

**Sound, decidable, with unique types. No condition on C is needed. The sheet's text is right as it stands, with two clarifications that are not repairs.**

## 1. Soundness

- *The model.* For a first Δ, the morphisms υ → τ over t, with cells of type ≡ at the entries, form a space M. It is contractible, because μΔ is initial (Theorem R for (lift), with the old (unit) as the input). The same holds for a last Δ and τ → υ.
- *The rule.* A type C over Γ, h is a family over M, because h is the only generic datum and there is no generic object. p⦃h⦄ is transport of p along the path from [τ] to h. (unit-β) holds because that path is the constant one at h = [τ].
- *Why any C is fine.* Transport along a path is defined for every family. Types that mention h contravariantly, through fibration data of h_X, or through groupoid data, are all such families (attack rows 1 and 10–12). The polarity condition of (nat) is needed there only because (nat) has a generic object B and a non-invertible h. Here neither is present.
- *Strength.* The derivation back (note §9, *Strength*) goes by contracting the components of a cell [τ] ≡ h with (coh′), in the order of Δ. So the rule is equivalent to "M is contractible", and adds nothing beyond what first and last mean.
- *The two multimap lines.* With (f, κ) generic and contracted to ([α], the lift cells) or ([σ], the lift cells), the space is contractible by the line itself. ✓

## 2. Decidability and unique types

- The term p⦃h⦄_{Φ,τ,C} displays Φ, τ and C.
- The generic h has the morphism type of sheet §6. That type is a fixed formula with recursion on the length of Φ, so the context Γ, h is formed by a terminating program.
- The checker substitutes [τ] for h in C, using [τ]_X and the cells of (lift), and compares the result with p's type syntactically. This needs the cells of (lift) to have exactly the morphism types (U-1 of `decidability-new-kernel.md` §4.9). They do, since (lift) concludes "[σ] : υ → σ", a morphism in the §6 sense.
- The type of p⦃h⦄ is C at the given h, and (unit-β) has the same data. ✓

## 3. The text on the sheet

| Place | Reading |
|---|---|
| §6 (unit), "C a type over Γ and h : υ → τ" | ✓. **Clarification 1:** for a based first Δ, h is a morphism over t. §6 says "morphisms are over t" in general, so this already holds, but (unit) should say "(over t)". Without t, M is not contractible, and the sheet's own example (X, z, p : X → A) would be carried to the wrong point (attack row 2) |
| §6, "There is no condition on C" | ✓ (§1) |
| §6 *Inputs beside the carrier*, the two lines with κ generic | ✓. **Clarification 2:** "contracted to [α]" means the pair (f, κ) is contracted to ([α], the cells of (lift)). Say so, so that the substitution is one of a pair |
| §11 *Uniqueness*, the higher levels "by (unit) at the type t ≡ t′" | ✓. t and t′ have to be multimaps or cells, as C must be. That is the case for every use listed |
| `grpd_k` on a last carrier | ✓. τ : Δ[B] includes the datum on B, so h ranges over morphisms from groupoid-like structures, and M is contractible (row 3) |

## 4. Open

None. The two clarifications go to "Make the kernel uniform in CaTT style".
