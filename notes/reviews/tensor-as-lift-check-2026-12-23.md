# Check: (tensor) as the disk case of (lift) (`tensor-as-lift.md` §2)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. The author is "Make the kernel uniform in CaTT style". Ledger S123. By hand, argument level.*

## Verdict

**The equivalence holds, with the computation cells, (unit) and (unit-β), and with sides X⃗ and Y⃗.** No strength is added or lost, given the other rules. In the independence models the enlarged (lift) fails exactly where (tensor) fails. Three write-ins (T-1 to T-3).

## 1. f|_Ξ is a structure of Ξ, also with sides

Take the planar tree with f at the root and the generic cells aᵢ of the disks as vertices without inputs. The word is X⃗, Y⃗ with all shapes in the gap after X⃗, since no input stands between them. So the operation case gives a cell of the shape D^{dim a₁} ⊗ … ⊗ D^{dim a_m} in that gap, and its boundary is the composite that Ξ displays, because the faces of aᵢ are the generic cells below it. This is the check that (tensor) makes at the universal multimap, with X⃗ and Y⃗ beside it. ✓

## 2. From the rule to (tensor)

**T-1. Restriction commutes with maps.** Both steps use (f ; g)|_Ξ ≡ (f|_Ξ) ; g, as structures: a cell at every entry, each over the earlier ones. It is one planar associativity for each entry, moved along those at its faces. These are coherences over the same tree, so they fit.
- *c ; d ≡ 1.* υ_Ξ ; (c ; d) ≡ (u|_Ξ) ; d ≡ (u ; d)|_Ξ ≡ [υ_Ξ]|_Ξ ≡ υ_Ξ. So c ; d and 1 are both morphisms υ_Ξ → υ_Ξ, with cells at all entries. (unit) for ⟦Ξ⟧ joins them. ✓
- *d ; c ≡ 1.* (u ; d ; c)|_Ξ ≡ (υ_Ξ) ; c ≡ u|_Ξ. So (u ; d ; c, these cells) and (u, refl) are two pairs (f, κ) for the same α := u|_Ξ. (unit) of the rule joins both to [α]. Then (unit) for T, whose only entry is u, gives d ; c ≡ 1. ✓

**T-2. Dimension 0.** The rule has kᵢ ≥ 1. A factor D⁰ in (tensor) is an input ⟦D⁰⟧, which is inserted by the derived case k = 0 (`kernel-assumptions-sections-1-2-check-2026-12-23.md` §2.1). All other pasting contexts follow from disks as now.

## 3. From (tensor) to the rule

- *(lift).* Let H := X⃗\A/Y⃗. Each entry of α is a cell between multimaps with sides. By (shape) for one disk it is a multimap with the input ⟦D^{dim}⟧, so by currying a cell of the same dimension between multimaps ( ▸ H), entry by entry. So α is a map g : ⟦Ξ⟧ → H. Put [α] := u ; c⁻¹ ; g, uncurried. Its restriction is u|_Ξ ; c⁻¹ ; g ≡ υ_Ξ ; c ; c⁻¹ ; g ≡ α. ✓
- *(unit), (unit-β).* Multimaps f correspond to maps T → H, and by c to maps ⟦Ξ⟧ → H. By T-1 a κ : f|_Ξ ≡ α goes to the cells of a morphism υ_Ξ → α̂ on c ; f̂. So the pairs (f, κ) correspond to the morphisms from the first structure ⟦Ξ⟧, and those are contractible with [α̂] as centre. A contractible object of pairs has (unit) and (unit-β) for every C (`kernel-assumptions-sections-1-2-check-2026-12-23.md` §1). ✓

**T-3. What the proof uses.** First structures, residuals, (shape) with sides for one disk, planar coherence, and (nat) at maps. It uses none of (prod), (img), (cells), (effective). So the equivalence holds inside each model that has these.

## 4. The independence models

| Model | m = 1 | m ≥ 2 | (tensor) |
|---|---|---|---|
| 𝒦ₙ (`tensor-rule-independence.md` §1a) | holds, ⟦Dᵏ⟧ represents k-cells | **fails** iff some k₁ + … + k_m > n | fails for the same dimensions |
| 𝒱ₙ (§§1, 2 there) | holds | **fails** iff k₁ + … + k_m > n | the same |
| 𝒢, 𝒬, idempotents split, 𝒩, M3, M4, M5 | holds | holds | holds |

*𝒦₁ at m = 2, k₁ = k₂ = 1.* A structure α of Ξ is four points, four arrows and a family x ↦ α_x of 2-cells over K. A multimap (I, I ▸ A) has one 2-cell, and its restriction is the constant family. So [α]|_Ξ ≡ α has no solution if the family is not constant, for example at A := ⟦Ξ⟧. (unit) does hold there: (lift) is what fails. In 𝒱₁ the second 2-cell t_x plays the same part.

So the enlarged rule is a real assumption at m ≥ 2, as (tensor) is, and it is the same one.

## 5. Should the sheet take it?

*Yes.* It is one sentence in place of a rule and an operation: *a cell of shape Dᵏ¹ ⊗ … ⊗ Dᵏᵐ between multimaps is a multimap with these disks as inputs.* The check of Ξ by SC moves with it. It agrees with the reduction of the other inputs: what is left of "Inputs beside the carrier" is this rule for m ≥ 1, kᵢ ≥ 1 with sides, and the residuals on lists. The sheet should say "adjacent" disks: for (⟦D¹⟧, B, ⟦D¹⟧ ▸ A) one uses m = 1 twice.
