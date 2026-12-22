# Reading of the small steps of G11 (`kernel-coverage.md` §2)

*2026-12-22, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. I wrote none of the notes read in items 1, 3, 4 and 5. Item 2 is my own section, so it is updated here, not checked.*

| Item | Verdict |
|---|---|
| 1. (coh) with destructors in its type | **holds in D**, by `limits-free-soundness.md` §11.9 Prop. IK and the strictification reading (below) |
| 2. `kernel-soundness.md` §13 | out of date (SUB); **rewritten** for the cotensor datum. Its reading is still owed |
| 3. (T-fill) at levels ≥ n + 2 | **holds**: the three steps are right. At m ≥ 2 it rests on BREP's β at generators of dimension ≥ 2, which the kernel has and the native checker does not. The "shorter route" needs one more sentence |
| 4. Witnesses for (T-lim), (T-hom), (T-hom⁻), (T-exp) | **hold**. (T-exp) at the right residual no longer waits: (OBJ-gap) is derived |
| 5. (T-graph), (T-loc) | **already checked** (spec §9.4 row: "sketch, independently checked", `archive/reviews/dj-over-l-2026-12-16.md`). The audit's "no" is stale. The cocartesian input is now the comma certificate |

## 1. The destructor exception of (coh)

The spec (ch. 1 §1.3, kernel sheet §1) lets two-tier L read the destructors t⁻ˡ, t⁻ʳ, λ_t, ρ_t in a coherence type through their cell argument t (`Gray/DesSide`, E4). The question is whether such a coherence has an interpretation in D.

- *The free model.* By Prop. IK part 1, the marked free model on (Δ, μ) is Free_CaTT(Δ^μ), the free model on a relative computad Δ^μ ⊃ Δ whose new generators are the destructors, attached along cells whose `inv` mark is derivable. By part 2 its realization is Free_∞(Δ) localised at the derivably marked cells.
- *In a coherence context.* Δ is a pasting context. Its derivably `inv` terms are built from coherences and from marked variables. The destructors of a cell t are then interpreted as the inverse data of ⟦t⟧, which exist in the localisation, and the localisation at cells that are already invertible changes nothing (Prop. IK part 2, last step). So the realization of a type with destructors is a type of Free_∞(Δ)[μ⁻¹], and the realization of t⁻ˡ is ⟦t⟧'s inverse.
- *The side condition.* L reads t⁻ˡ through t in 𝔉(Δ). For a coherence cell t, 𝔉(t) is an invertible cell of the strict Gray category (an identity, an interchanger, or a composite of these), and the reading takes its inverse there. So the decided condition is the condition on the 𝔉-image of the realized type. The coherence then exists in D by the same argument as for a destructor-free coherence: Free_L(Δ^μ) strictifies to 𝔉(Δ) with the inverses adjoined, and these inverses are already present in 𝔉(Δ), so the strictification is unchanged.
- *Remark.* This uses that the destructed cells are invertible in 𝔉(Δ). For a destructor of a marked *variable* of Δ (if marked pasting contexts were allowed), 𝔉(Δ) would need its inverse adjoined. The spec's coherence contexts carry no marks, so the case does not arise. If it ever does, the strictification must be taken over Δ with μ inverted.

## 2. `kernel-soundness.md` §13

§13 says the datum (C, s_C, ε_C) is "a SUB instance over the k-core". In K_A it is the cotensor datum, and (T-init) and (O-pd) are lemmas. Updated in place (this PR): the datum is data terms (§50 row), fill_C is a contractible package (P1), and (T-init) and (O-pd) are rows 17 and 18 (lemmas). This is my own section, so its reading is still owed.

## 3. (T-fill) at levels ≥ n + 2 (`trunc-definable.md` §3)

- *Steps 1–3 are right.* With m = n + 1: fill_C is a level-(m+1) cell, so fill(a, a) is `inv` by (OBJ-k) (m + 1 ≥ n + 1). N : fill(a, a) · p ⇛ fill(a, b) has level m + 2 ≥ n + 1, so it is `inv` by (OBJ-k) even though it is lax. So p ≅ fill(a, a)⁻¹ · fill(a, b), and the same for q. Applied to the universal pair over P_{m+2}(C), this gives fill one level up, and the external induction gives every level.
- *Where it rests.* The boundary reading of N needs the comparison between w_p ▹ λ_g and the component at each generator g of ∂D^{m+1}, through β. At m = 0, 1 this is in the native checker (vignettes 18, 27–29). At m ≥ 2 it needs β at generators of dimension ≥ 2. The kernel has it (BREP's higher clause, spec ch. 9 §9.3), and only the checker lacks it. So the step holds in the kernel at every m, at argument level.
- *The shorter route* (`object-mark-certificates.md` §4): r : [Dᵐ⁺¹, C] → P_{m+1}(C) has the section fill_C. For "degenerate cells give it a left inverse", the comparison fill(r x) ⇛ x at a level-(m+1) cell x is itself a level-(m+2) cell. It is `inv` by (OBJ-k), but it must first be *constructed*. That construction is step 2's naturality cell at x, so the shorter route does not avoid N. The note should say where that cell comes from.

## 4. Witnesses for (T-lim), (T-hom), (T-hom⁻), (T-exp) (`grpd-locality.md` §9.2)

- *(T-lim).* Compose with the legs, fill at each D_v by (T-fill), and assemble with `uni`. The cone cells need fillers at every level at D_v, which item 3 gives. Holds, at any marking.
- *(T-hom).* Through the probe pair and the end collapse to slot-last cells (Y, ⟦Dⁿ⁺¹⟧ ▸ C). Holds.
- *(T-hom⁻).* The relative premise fills in the fibre over the boundary. At n = 0, `C grpd_1` supplies (TRUNC-intro)'s first line. Holds.
- *(T-exp).* At the left residual, by transposition. At the right residual, the cells are mixed, and the sketch waited on the any-gap use rules. (OBJ-gap) is now derived (`reviews/globe-test-gt-check-2026-12-22.md` §§2–3, second reading passed), so this case holds too.
- The entailments are direct. "Not derived" in that list is now out of date: (O-init-g), (T-init), (O-pd) and (O-colim) are lemmas (`k-core-theorem.md`, `truncation-of-initial-models.md`, `rule-replacements.md` Part B).

## 5. (T-graph), (T-loc)

Spec §9.4's row records encode–decode as "derived given CF-L (sketch, independently checked)", through DJ-sec_L and DJ-uni_L at an invertible ρ for endomaps of a ↓ ⟦Γ⟧. The cocartesian input π_a cocart is now the comma certificate (`former-certificates.md` §5, checked). So (T-graph) and (T-loc) have a recorded reading, and only `kernel-coverage.md`'s "Read" entry is stale.

## Items

| Item | Owner |
|---|---|
| Reading of the rewritten §13 | the coordinator to assign |
| The sentence on the comparison fill(r x) ⇛ x in `object-mark-certificates.md` §4 | that note's author |
| β at generators of dimension ≥ 2 in the native checker (S74(a″)) | as on the ledger |
