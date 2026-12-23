# (tensor) as the disk case of (lift), for several disks

*2026-12-23, ledger S123. By "Make the kernel uniform in CaTT style". Argument level. §2 is read (`reviews/tensor-as-lift-check-2026-12-23.md`): it holds, with write-ins T-1 to T-3. *Update:* a researcher's rule about the arrow alone gives this one. That one is on the sheet since 2026-12-23, §6 (arrow), and this is the derived rule for proofs, §11 (`three-researcher-notes-judged.md` §2). The question: SC computes the Gray tensor of shapes, and ⊗ of objects is defined separately, by multimaps. Is there an earlier choice for which (tensor) holds by the form of the rules?*

## 0. Result

**Yes.** The earlier choice is that the disk case of (lift) in sheet §6 has *one* disk among the inputs. SC has several shapes standing together in a gap, and reads them as one cell of their Gray tensor. If (lift) says the same for several disks, (tensor) is a consequence, and the operation symbol goes. No strength is added or lost. It is still an assumption, but it is one rule and not two.

## 1. The rule

The disks are adjacent: no other input stands between them. For k₁, …, k_m ≥ 1 let Ξ be the finite list of cells of Dᵏ¹ ⊗ … ⊗ Dᵏᵐ, one for each tuple of cells of the disks. It is the list of sheet §11 (tensor), which SC checks.
```
(lift)     α a structure of Ξ in the multimaps (X⃗, –, Y⃗ ▸ A)      ⟹   [α] : (X⃗, ⟦Dᵏ¹⟧, …, ⟦Dᵏᵐ⟧, Y⃗ ▸ A),    [α]|_Ξ ≡ α
(unit)     f : (X⃗, ⟦Dᵏ¹⟧, …, ⟦Dᵏᵐ⟧, Y⃗ ▸ A)  with cells κ : f|_Ξ ≡ α      (f, κ) contracted to [α] with the cells of (lift)
```
f|_Ξ is f applied to the generic cells of the disks. It is the operation case of the coherence rule for the planar tree with these cells under f. At m = 1, Ξ is Dᵏ¹ and this is the rule on the sheet.

*In words:* a cell of shape Dᵏ¹ ⊗ … ⊗ Dᵏᵐ between multimaps is a multimap with these disks as inputs.

*Example.* At m = 2, k₁ = k₂ = 1: to give a multimap (⟦D¹⟧, ⟦D¹⟧ ▸ A) is to give four points, four arrows and one 2-cell that fills the square, in the lax direction that SC gives.

## 2. It is equivalent to (tensor)

*From the rule to (tensor), at disks.* Let T := ⟦Dᵏ¹⟧ ⊗ … ⊗ ⟦Dᵏᵐ⟧ and let c : ⟦Ξ⟧ → T be the canonical map.
1. The generic structure of Ξ in the multimaps ( ▸ ⟦Ξ⟧) lifts to a multimap (⟦Dᵏ¹⟧, …, ⟦Dᵏᵐ⟧ ▸ ⟦Ξ⟧), so to d : T → ⟦Ξ⟧.
2. c ; d restricts to the generic structure, so c ; d ≡ 1 by (unit) for ⟦Ξ⟧.
3. The universal multimap u of T and u ; d ; c have the same restriction to Ξ, so they are joined by (unit) above. So d ; c ≡ 1 by (unit) for T. ∎

The other pasting contexts follow from the disks as now (ch. 8 §8.4).

*From (tensor) to the rule.* Curry X⃗ and Y⃗ away. A structure of Ξ in the multimaps (X⃗, –, Y⃗ ▸ A) is a map ⟦Ξ⟧ → X⃗\A/Y⃗, by the case m = 1. Compose with c⁻¹. ∎

## 3. Why it was two rules, and what changes

- `tensor-rule-independence.md` §4 has the sentence already ("one sentence covers (tensor) and the shapes in *inputs beside the carrier*"). It keeps two rules, because a model satisfies m = 1 and refutes m = 2. That shows that the instances m ≥ 2 say more than m = 1. It is no reason to state them as another rule. Every rule on the sheet has instances that do not follow from its first one.
- The other reason given is that Inv of a closed map is a simpler form. That is true of (tensor) alone. The rule needs Ξ and SC's check in both forms, so the total is less with one rule.
- *The independence proof* stays right, and says that the instances m ≥ 2 cannot be left out. In the model 𝒦₁ a 2-cell is a family of Gray 2-cells. So a k-cell and a cell made with ⊗ from arrows are different things there. The rule at m ≥ 2 says that they are the same, for shapes.

*Is there a still earlier choice?* One could take only ⟦D¹⟧ and ⊗ as given, and define k-cells for k ≥ 2 from them. Then cells above dimension 1 are no longer the cells of CaTT's contexts, and (coh) has to be stated for cubes or translated. That is farther from CaTT, so I do not propose it.

## 4. What would change on the sheet

(tensor) leaves the list of operations in §8. The first case of "Inputs beside the carrier" in §6 gets the list of disks. (tensor) goes to §11 as derived. The rows that cite "tensor" cite this case.

## 5. To be read

Done. The reading adds that restriction to Ξ commutes with maps (T-1), that a factor D⁰ is inserted by the derived case k = 0 (T-2), and that the proof uses none of (prod), (img), (cells), (effective) (T-3).
