# The order of Γ₀ for planar patterns

*2026-12-23, thread "Settle chapter 8's multimap judgment". Rocq: `rocq/Core/PlanarOrderExamples.v`.*

**Repaired 2026-12-23 by option E below** ("Move the formalization to Rocq"). The rule computes the order of Γ₀, so Δ and A determine the index for every condition on Γ₀ (`contraction_unique`, and `kernel_one_index` for the kernel's table). The examples of the finding are now refused. The section "Finding" describes the rule before the repair.

## Finding

In Rocq, the coherence rule stores Γ₀, A₀ and the order `keep` in which Γ₀ lists the variables that are left (`Core/Contract.v`, `coh_rows_with`). It asks only that `keep` lists those variables in some order (`reordered`). The sheet, by contrast, lists Γ₀ in the order of Δ (`spec/kernel-summary.md`, "Contraction").

For the globular condition this freedom makes no difference, because only one order passes. That is `contraction_unique` in `Core/ContractOrder.v`: a pasting context has no other order.

For the planar condition of `Core/PlanarTree.v` it does make a difference. That condition reads Γ₀ through the types of its entries and not through their order, so other orders pass too. As a result, one Δ, one A and one substitution have several coherences. They all have the same type, but they are different terms. The examples in `PlanarOrderExamples.v` are checked in the kernel's table:

- **The coherence f ↦ f of type (x₀, x₁ ▸ x₂).** It is accepted with Γ₀ = Δ, and also with Γ₀ listing x₁ before x₀ (`both_typed`, `different`).
- **The coherence over one arrow x → y,** read as a multimap with one input. It is accepted with Γ₀ = (y, x, ·) as well (`arrow_other_order`).
- **The whisker of a 2-cell between multimaps by g.** It is accepted with x₀ and x₁ exchanged in Γ₀ (`whisker_other_order`).

A scratch run over the examples of `PlanarTreeExamples.v` swapped two neighbouring entries of Δ at each place. It found other accepted orders in every case: the operation case, coh_case, the whisker cases, vertex_case and leaf_case (the D¹ ⊗ D¹ square).

So uniqueness, which "Move the formalization to Rocq" handed to this thread as the planar counterpart of `contraction_unique`, is false for the rule as it stands. Nothing unsound follows, since all of these terms have the same type over Δ. What fails is the claim of `ContractOrder.v` that Γ₀ and its order "are not a choice". So does every argument that compares coherences as terms.

## Options for a repair

**A. Γ₀ in the order of Δ everywhere** (`keep` = the list of what is left, as on the sheet).
- What it gives: uniqueness is immediate for every case, and the rule is the sheet's.
- What it costs: the globular freedom goes. `ContractExamples.v` `late` (Δ whose leftovers are pasting only in another order) would be refused. More importantly, the duality results (`ContractDual*.v`, `ContractDualityExamples.v` `order`) use that freedom: the dual of a coherence over Δ is a coherence over D(Δ) with Γ₀ in the dual pasting order, which is not D(Δ)'s order. Duality would have to reorder the context.

**B. The order of Δ on the planar side only**, with any order (pinned by pasting) on the globular side.
- What it gives: it is cheap. The planar side needs to see `keep`, which today `accept : Ctx → Ty → bool` does not.
- What it costs: two indices remain where both sides accept the same leftovers in different orders. For example, take Δ = (y, x, f : x → y) and the unit law f ; 1 ⇒ f. The globular side accepts (x, y, f), and the planar side accepts Δ's order. Both are accepted today (`globular_half_with` holds for the unit law, and tree_side does too).
- A variant would keep the planar side to Γ₀ that is not globular. It fails, because the globular side refuses composites of arrows such as (x, y, z, f, g ▸ x → z), which only the planar side accepts.

**C. A canonical tree order on the planar side:** Γ₀ must be listed as its tree reads it from the root (`PlanarRigid.v` `listing`: the input subtrees from left to right, then the edge, then its producer; `listing2` with cells at a vertex).
- What it gives: everything in today's rule stays except the duplicates. For a chain of arrows the listing is the pasting order (x, y, f, z, g …), so where both sides accept, they accept the same Γ₀. The test is on Γ₀ alone, so `accept` keeps its type.
- What it costs: uniqueness then needs planar rigidity. That means a bijection preserving node types sends the root to the root, and the listing covers every entry of every accepted tree. Today both are a hypothesis or are checked on examples (`PlanarRigid.v` header). It also needs a canonical order for each case with cells (coh_case, cell_case, vertex_case, leaf_case) that agrees with the pasting order of the globular reading where vertex_case and leaf_case use one.

**D. Δ's order whenever it is accepted, another order only for the globular side when it is not.** In `coh_rows_with`, the contraction already computes Γ₀ in Δ's order, (G, κ). The rule would ask `keep` = that list when `accept G (A[κ])` holds. Otherwise it would ask `globular_half` of the reordered Γ₀, as today.
- What it gives: uniqueness splits into two cases. If Δ's order is accepted, `keep` is forced. If not, only the globular side applies, and `contraction_unique` covers it. The planar condition is unchanged, and every term built by `coh_` (which uses Δ's order) is still accepted. The sheet's (coh) clause, "in any order matching the pasting context", holds where Δ's order fails. Where Δ's order is accepted, it is the order.
- What it costs: the change is in `Contract.v` (the plain branch of `coh_rows_with`), so the proofs that take that condition apart need updating (`ContractNatural.v` `index_fixed`, `ContractOrder.v`, the completeness files). Duality has to be checked: a dual coherence whose Γ₀ is reordered is now refused if the dual Δ's own order is accepted by the planar side.

**C fails a test that D passes.** Terms are built with `coh_`, which lists Γ₀ in Δ's order. That includes `ShapeInputs.v` (restrictions, moves), `Mix.v` and every example. Under C these would be refused unless Δ happens to be in its tree's order. For example, `PlanarTreeExamples.v` `bin` = (x, y, z, w, f : (x, y ▸ z), g : (w ▸ x)) has listing (w, x, g, y, z, f) ≠ Δ's order, so `binary_composite` would fail. C would need a planar-aware builder in place of `coh_`.

**Comparison.** A is the sheet but breaks duality. B is quick but leaves duplicates exactly where the two sides overlap. C keeps the most general rule, which is standard 4, and matches the globular side on the overlap. Its proof work splits into one piece per case. But C refuses the terms that `coh_` builds (above). D keeps every accepted term, its uniqueness proof is short, and its cost is in `Contract.v` and the duality check. D was the recommendation until E.

**E. The rule computes the order (adopted).** The contraction gives what is left, in Δ's order. If that is a pasting context in some order, Γ₀ is listed in that order, which `rocq/PasteOrder.v` computes from the entries alone. Otherwise, so whenever a map of several inputs is left, Γ₀ is in Δ's order. The index stores Γ₀, A₀ and the order as before, because a term is read by recursion on it, and the row compares them with the computed ones.
- What it gives: uniqueness holds by definition, for every condition, with no case for where the two sides overlap. Nothing accepted by the globular side is lost, because a pasting context has only one order (`arranged_found`). Duality keeps its form: the order computed for the dual context is the dual order (`dual_row` in `Core/ContractDualRow.v`). `coh_` finds the order itself, so a builder never states one.
- What it costs: the planar condition sees Γ₀ in Δ's order only. Where it builds a CaTT context of its own (`vertex_case`, `leaf_case`), it has to sort that context, with the same computation.

## Status

E is in the kernel's table. Left:
1. Sorting inside `vertex_case` and `leaf_case`, and that they then don't depend on the order of Δ. Since S127 these are one case, `word_case`, which sorts its reading with PasteOrder.canonical; that it then does not depend on the order of Δ is not proved yet. `op_case`, `coh_case` and `cell_case` don't (`Core/PlanarOrderFree.v`). "Settle chapter 8's multimap judgment" (ledger S40).
2. The sheet already says the same: Θ₀ is what is left "in some order" (`spec/kernel-summary.md` §4), and for pasting contexts there is only one.
