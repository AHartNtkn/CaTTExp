# The ≡ layer in the native checker

*2026-12-23. By "Build a runnable kernel checker and dogfood proofs". Item 1 of the rebuild list (`/mnt/project-files/reviews/checker-rebuild-list-2026-12-23.md`), against `spec/kernel-summary.md` §4 and `invertible-cells-by-coherence.md` §2. It replaces the earlier refl/ind/path slice (S101), which is removed. The marks are still there. They go as items 2, 4 and 5 supply the other sources of invertible cells (§3).*

## 1. What is built

| Rule | Checker | Surface |
|---|---|---|
| t ≡_B u, for any type B | `Ty::Eqv(B, t, u)` | `t == u` |
| refl_a, a definition | the coherence over the generic cell of a's shape, at x ≡ x (`refl`) | `refl(a)` |
| \|c\|, a definition | the coherence over (x, y, c : x ≡ y), at x → y (`coh_abs`) | `abs(c)` |
| contraction (E) | `contract_head` (patterns), `gcoh` (with a list) | — |
| (coh), the pattern case | a head whose context or type has ≡ is contracted, and SC is asked of the contracted type. For ≡, only its coherence case counts | `coh h (Δ) : A` |
| (coh′), with (coh-β) | `coh G (Δ) : A via [c₁, …] p(ρ)` registers G[σ] : A[σ] and G_beta over Γ₀ : G[κ] ≡ p(ρ) | as left |
| (eqv), two inverses | `eqv(t, s, l, s′, r)` : x ≡ y, `eqvo(…)` : \|eqv(…)\| ≡ t | as left |
| values in SC | every term of type ≡ and every \|c\| has the value of an identity. A mixed coherence has the value of its contraction (`eqv_value`, and gray's supports) | — |

**Contraction.** For an entry c : u ≡ y or y ≡ u, with y a variable, the step is y := u, c := refl_u.
- "u does not depend on y" is read transitively over the supports of u and B, and c may not occur in u or B.
- The contraction is **displayed in the head** (`Head::disp`, spec §4 "Displayed boundaries"): the steps in order, each with its ≡-entry and the end it removes, then the order of the entries left. The kernel verifies the display and chooses nothing. The surface may write it (`contract [c y, …] order [x, …]`). When it is omitted, the elaborator writes it: each ≡-entry in turn, removing the later variable, in the inherited order when that is a context and in dependency order otherwise.
- What is left keeps the order it inherits. In `via` it may be permuted when that order breaks a dependency. The order used is reported, and it is the context of G_beta, so the term displays it.
- A listed cell that cannot be contracted is an error. In a pattern every ≡-entry is contracted.

**(coh′).** p(ρ) is read over Γ₀, and p must be a pattern: a checked head of variables and coherences only. A[κ] = A₀[ρ] is compared as nodes, so the comparison is syntactic. G and G_beta are primitive heads (`OpqDef` with `prim`): they have no body and are never unfolded.

**Planar.** A head over a planar context goes to the planar case.
- ≡-entries are contracted as above, also against a composite and between objects (`one-pasting-rule.md` §5).
- Cells are read by the input word (`one-pasting-rule.md` §1, `slotcell.rs`). The tree must paste to a cell, which means its shapes stand together. The type is read into the chain ΣΘ₁ ∨ … ∨ ΣΘ_m in the order of the word, and chapter 2's SC is asked there.
- Cell types carry no gap yet, so only the last gap is decided. The gap index comes with item 3.

**Vignettes.**
- 51: contraction, the refused cases, interchange with one invertible factor, displayed contractions (both ends, a reorder, refused displays), and operation-freeness (a (coh′) head inside a pattern is refused).
- 52: (coh′) and (coh-β), including §2's q and §4's J into a motive with an opaque head, together with the refusals.
- 53: (eqv).
- 54: planar ≡-entries.
- 55: planar cells. It is cross-checked with `tools/planar-pasting/reading_word.py`. All 129 one-shape trees with ≤ 3 vertices and arity ≤ 2 agree, and all 117 two-shape trees agree, with the reverse interchanger refused in every case.

## 2. The audit

`--cohinv-audit` builds, for each `inv` mark the mark judgment finds, one element (c, d) of Inv(t) by the rule:
- c : S ≡ T is one coherence over h's context, extended by the entries of the invertible top cells;
- d : |c| ≡ t is another such coherence.

Over all 41 vignettes it builds 2266 of 2506 marks. 623 of these are given directly by comparison cells, lifts and inverses (§5 of the rules note). The largest witness DAG has 5360 nodes, and there are no aborts. No mark that the old ind/path procedure built is lost (`/mnt/project-files/eqv-audit/coherence-rule-trial.md`).

## 3. Not built yet

The 240 marks that are not built come from sources that the other rebuild items replace:
- Λ on cells and the BREP labels (about 90), in item 4;
- opaque heads (43), which will export their Inv entries;
- objects with grpd_k (48) and ps factors (about 50), in item 2 and the planar gap index;
- evidence nodes (5).

The mark judgment, `has_mark`, the evidence layer and inv_l/inv_r as primitives are retired when those land. The vignettes are then rewritten so that the labels inv, ps and mix are abbreviations for entries.
