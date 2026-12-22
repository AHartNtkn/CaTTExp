# What still blocks simplifying the design (2026-12-15)

> **Archived 2026-12-22.** Snapshot of 2026-12-15. The blockers were settled or have ledger rows; §3 is corrected by `no-go-reexamined.md`.

*Thread "Map what blocks simplifying the design". Anthony (2026-12-15): "What now is standing in the way of unifying/simplifying/defining away complexity in the current design?" This note is a map, not new mathematics. It is compiled from the ledger (`open-issues.md`, sections E and S), `vestigial-review.md`, `grpd-locality.md` §6, `unified-engine.md`, `design-decisions.md` §6–12, and the threads that reported on 2026-12-15. Owners are as in the ledger.*

## 0. Short answer

Most of what looked like separate machinery has been collapsed or explained. The complexity that remains in the kernel comes from four sources:
1. One mathematical unknown: whether equality and invertibility in the free model F_V are decidable (E15(a), S37(a)).
2. One question about the foundations of the side condition: whether V is the right decision theory for reasons in the aims, or only relative to the T₁₂ signature the research came from (S49(g)).
3. One construct outside published rule classes: chapter 8's multimap judgment, and its leftovers.
4. Two choices of primitive that today's results reopen: INIT beside lim (S52; **resolved 2026-12-15**: one schema BREP, `binder-representability.md`), and the colimit heads in uniform L (S37(e′)).

Everything else on the "special" list is now kept for a proved reason (§3), not for lack of a proof.

## 1. What the 2026-12-15 results unblocked

- **E5 r5 (reviewed twice, no gap):** Conjecture 3.2 holds given SSC. CaTT translates conservatively into L⁺, so "pseudo = L + marks" holds syntactically as well as semantically. The generality ordering of §0.4 now has proofs for both directions.
- **S46 r6 (reviewed, no gap):** every kernel term is relationally parametric. The limit form of INIT is a derived presentation (spec §9.3, PR 891). This removes the reason `unified-engine.md` §5.5 gave for keeping INIT as a separate primitive. See §2 item 1.
- **S37(e′) (checked with three amendments, PR 888):** couni's coTr_n is derived in two-tier L for every pasting Γ and n. The colimit heads can leave the head table in two-tier L. Uniform L still needs `ord` on the apex.
- **S51(d):** (GRPD-intro) and (TRUNC-intro) make (T-lim), (T-hom), (T-hom⁻), (T-unit) at ⊤ and (T-exp) at both residuals admissible. These clauses are now shortcuts, not rules.

## 2. Remaining blockers

| # | What could be collapsed | What blocks it | Kind | Owner |
|---|---|---|---|---|
| 1 | INIT, colim and ⟦Γ⟧ as instances of one representability schema with lim (Anthony's 2026-12-14 question) | **Resolved 2026-12-15 (S52, `binder-representability.md`): no obstruction.** One schema BREP (representability with a binder and a cone rule) has REP and the limit form of INIT as instances and derives INIT-J1/J2 with no span translation (Prop. B.1, Agda 1-truncated), so there is no circularity. Adopted (spec §9.3). Remaining: S52(a) widest side condition, (b) BREP in the Agda binder kernel, (c) B.4 in full | done; follow-ups owned | S52 thread |
| 2 | The `inv` clause list ((OP-inv), (INV-fac_V), (PS-fac_V), (INN-fac_χ), (ORD), …) and (COH-cert) become one decision procedure; the mixed-`ord` device V + S(Δ) becomes exact | Decidability of equality and invertibility in F_V in general (r4 Q1 open; exact only when every object is trivialized, which gave (COH-ord⁺)). Option B, with (COH-cert) only in the kernel and the clauses above it, was **adopted in part 2026-12-15** (spec §3.6, `design-decisions.md` §6.7, Agda `Uniform/OptionB.agda`). The `ps`-reading clauses and the mixed-`ord` two-tier clauses stay kernel rules, until `ps` relations and the saturated quotient are added to F(Δ, μ). Beyond that remains C, the exact decision procedure | open mathematics + one deferred choice | ORPH (E15(a)); "Remove vestigial design elements" (S49(b)) |
| 3 | Three certificate mechanisms ((COH-cert), inv-intro/`can`, (INV-clock)) as one evidence judgment | Soundness of a decidable guard condition for cyclic certificates; (INV-clock) is one instance | open mathematics | "Remove vestigial design elements" (S49(b)); T1M (S21) |
| 4 | V's admissibility requirements 1–2 and the T₁₂ signature; the "simple witness" restriction in the forced lift | Is every V-coherence sound in weak models with directed inner interchange? If not, which class is right, and does it have a decidable least member? Soundness is proved only for strict admissible algebras and two-tier models. Posed generally as `outbox/weak-models-directed-interchange-every-level.md` (ready to send, 2026-12-15) | open mathematics, foundational | "Remove vestigial design elements" (S49(g)) |
| 5 | Chapter 8's multimap judgment and cuts, the one construct outside §0.3's rule classes | Option S2′ (no multimap judgment) no longer depends on S43(b): residual functoriality and the evaluation tower are ccoh heads (`residuals-unary.md` §3, Prop. T, PR 1065). S43(b) (A ↦ A^lax for arbitrary A) is a side question | see S40 | S40 (residuals thread); S43(b) side question: UFREE |
| 6 | GB-pt, the unit row at ⟦D⁰⟧, GB-probe | An equivalence-precomposition lemma for multimap spaces (from the cut rules), and ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ through INIT and the cylinders | in-house proofs, not started | "Remove vestigial design elements" (S49(f)); ORPH (S40(b) remainder) |
| 7 | Colimit heads in uniform L | coTr_n with no `ord` on the apex; relative coherence when only the strict quotient is strong Steiner | open mathematics | ORPH (S37(e′)) |
| 8 | DESC and lax functors under the same parametricity translation | DESC's conclusions name no head for the glued E and p (S41(b)); S43(b) | in progress | UFREE; PARAM |
| 9 | DESC-tr as a theorem of DESC + INIT | Essential surjectivity of TD(−1) (the monic-point condition) | open mathematics, in house only (no round 3) | UFREE |
| 10 | One mark encoding in Agda instead of about eight | S37(c) remainder, S35(d), (f) | formalization | T1M, listed in the ledger as finished, so effectively unowned |

## 3. Kept so far, and what the proofs actually show

*Corrected 2026-12-15 after Anthony's objection.* An earlier version of this section said each item below "has a proof that it can't be removed". That overstated the proofs. Each one shows only that the item is not derivable from the **other current rules**, or not by **one particular method**. None of them excludes a more general rule that has the item as a special case. `no-go-reexamined.md` takes the three main ones in turn:
- **L-×** is a special case of a proved principle: A × W is A ⊗ W with its mixed cells inverted (C1′). That gives one premise-free row, and L-×'s premise forms become clauses of a mark (ledger S53).
- **`split`'s separate limit argument** has the same shape as the entry-stable argument, with a different reflected relation (S54).
- **The `iord`/`split`/`ord` menu** is excluded only as "any law set decided by the kernel". Other general forms are open (S55).

The remaining items are facts about particular constructions, and no general form has been looked for yet:
- `t⁻ˡ inv` and `t⁻ʳ inv` as a closure rule of Inv;
- (O-colim), (O-init-g) and (T-init);
- DESC beside INIT (F12);
- INIT beside finite limits, colimits and DESC (answer of 2026-11-22). That answer does not settle S52, which is about a large limit with a binder.

"Not derivable from the rest" means that item adds content. It is not evidence against a more general rule that would contain it.

## 4. Bookkeeping found and fixed in the same PR

- `outbox/generic-cell-characterization-of-truncation.md` was withdrawn on 2026-12-15 but stayed in the outbox, and the ledger listed it as sent. It is moved to `retired/`.
- `outbox/crans-presentation-gray.md` (E16) is ready to send according to its ledger row, but the ledger's "Ready to send" said none. Both lists now name it.
