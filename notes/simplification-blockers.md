# What still blocks simplifying the design (2026-12-15)

*Thread "Map what blocks simplifying the design". Anthony (2026-12-15): "What now is standing in the way of unifying/simplifying/defining away complexity in the current design?" This note is a map, not new mathematics. It is compiled from the ledger (`open-issues.md`, sections E and S), `vestigial-review.md`, `grpd-locality.md` §6, `unified-engine.md`, `design-decisions.md` §6–12, and the threads that reported on 2026-12-15. Owners are as in the ledger.*

## 0. Short answer

Most of what looked like separate machinery has been collapsed or explained. The complexity that remains in the kernel comes from four sources:
1. One mathematical unknown: whether equality and invertibility in the free model F_V are decidable (E15(a), S37(a)).
2. One question about the foundations of the side condition: whether V is the right decision theory for reasons in the aims, or only relative to the T₁₂ signature the research came from (S49(g)).
3. One construct outside published rule classes: chapter 8's multimap judgment, and its leftovers.
4. Two choices of primitive that today's results reopen: INIT beside lim (S52, new), and the colimit heads in uniform L (S37(e′)).

Everything else on the "special" list is now kept for a proved reason (§3), not for lack of a proof.

## 1. What the 2026-12-15 results unblocked

- **E5 r5 (reviewed twice, no gap):** Conjecture 3.2 holds given SSC. CaTT translates conservatively into L⁺, so "pseudo = L + marks" holds syntactically as well as semantically. The generality ordering of §0.4 now has proofs for both directions.
- **S46 r6 (reviewed, no gap):** every kernel term is relationally parametric. The limit form of INIT is a derived presentation (spec §9.3, PR 891). This removes the reason `unified-engine.md` §5.5 gave for keeping INIT as a separate primitive. See §2 item 1.
- **S37(e′) (checked with three amendments, PR 888):** couni's coTr_n is derived in two-tier L for every pasting Γ and n. The colimit heads can leave the head table in two-tier L. Uniform L still needs `ord` on the apex.
- **S51(d):** (GRPD-intro) and (TRUNC-intro) make (T-lim), (T-hom), (T-hom⁻), (T-unit) at ⊤ and (T-exp) at both residuals admissible. These clauses are now shortcuts, not rules.

## 2. Remaining blockers

| # | What could be collapsed | What blocks it | Kind | Owner |
|---|---|---|---|---|
| 1 | INIT, colim and ⟦Γ⟧ as instances of one representability schema with lim (Anthony's 2026-12-14 question) | The comparison in `unified-engine.md` §5.5 predates S46 and has not been redone. Possible obstruction: the span translation is itself derived from INIT, so taking the limit form as the primitive may be circular | design analysis, now unblocked | **unowned** (S52, new) |
| 2 | The `inv` clause list ((OP-inv), (INV-fac_V), (PS-fac_V), (INN-fac_χ), (ORD), …) and (COH-cert) become one decision procedure; the mixed-`ord` device V + S(Δ) becomes exact | Decidability of equality and invertibility in F_V in general (r4 Q1 open; exact only when every object is trivialized, which gave (COH-ord⁺)). Option B, with (COH-cert) only in the kernel and the clauses above it, was **adopted in part 2026-12-15** (spec §3.6, `design-decisions.md` §6.7, Agda `Uniform/OptionB.agda`). The `ps`-reading clauses and the mixed-`ord` two-tier clauses stay kernel rules, until `ps` relations and the saturated quotient are added to F(Δ, μ). Beyond that remains C, the exact decision procedure | open mathematics + one deferred choice | ORPH (E15(a)); "Remove vestigial design elements" (S49(b)) |
| 3 | Three certificate mechanisms ((COH-cert), inv-intro/`can`, (INV-clock)) as one evidence judgment | Soundness of a decidable guard condition for cyclic certificates; (INV-clock) is one instance | open mathematics | "Remove vestigial design elements" (S49(b)); T1M (S21) |
| 4 | V's admissibility requirements 1–2 and the T₁₂ signature; the "simple witness" restriction in the forced lift | Is every V-coherence sound in weak models with directed inner interchange? If not, which class is right, and does it have a decidable least member? Soundness is proved only for strict admissible algebras and two-tier models. Posed generally as `outbox/weak-models-directed-interchange-every-level.md` (ready to send, 2026-12-15) | open mathematics, foundational | "Remove vestigial design elements" (S49(g)) |
| 5 | Chapter 8's multimap judgment and cuts, the one construct outside §0.3's rule classes | Option S2 (no multimap judgment) depends on lax functors out of arbitrary objects, A ↦ A^lax (S43(b)), which needs a core former for the (∞,1) coend | open mathematics | UFREE (S43(b)); S40 overall |
| 6 | GB-pt, the unit row at ⟦D⁰⟧, GB-probe | An equivalence-precomposition lemma for multimap spaces (from the cut rules), and ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ through INIT and the cylinders | in-house proofs, not started | "Remove vestigial design elements" (S49(f)); ORPH (S40(b) remainder) |
| 7 | Colimit heads in uniform L | coTr_n with no `ord` on the apex; relative coherence when only the strict quotient is strong Steiner | open mathematics | ORPH (S37(e′)) |
| 8 | DESC and lax functors under the same parametricity translation | DESC's conclusions name no head for the glued E and p (S41(b)); S43(b) | in progress | UFREE; PARAM |
| 9 | DESC-tr as a theorem of DESC + INIT | Essential surjectivity of TD(−1) (the monic-point condition) | open mathematics, in house only (no round 3) | UFREE |
| 10 | One mark encoding in Agda instead of about eight | S37(c) remainder, S35(d), (f) | formalization | T1M, listed in the ledger as finished, so effectively unowned |

## 3. Kept for a proved reason (not blockers)

- **L-× and its graded premise.** It is not derivable from any intrinsic locality definition (Theorem 3.1, Agda), and its premises are maximal (gray-cartesian-locality-classes answer).
- **`split`'s separate limit argument.** No entry-stable reading exists while `ord` ⇒ `split` (Proposition 8.3).
- **The finite `iord`/`split`/`ord` menu.** Admissibility of law sets is undecidable (r8) and not closed under unions (r9).
- **`t⁻ˡ inv`, `t⁻ʳ inv` as a closure rule of Inv.** Making them clause marks would change ICaTT's inv-intro.
- **(O-colim), (O-init-g), (T-init).** These are facts about particular objects. Truncation is not closed under colimits, and (T-init) with cell variables is undecidable.
- **DESC beside INIT.** The two are independent (F12).
- **INIT beside finite limits, colimits and DESC.** It is not derivable from them (verified answer, 2026-11-22). This does not settle item 1, which asks about a large limit with a binder.

## 4. Bookkeeping found and fixed in the same PR

- `outbox/generic-cell-characterization-of-truncation.md` was withdrawn on 2026-12-15 but stayed in the outbox, and the ledger listed it as sent. It is moved to `retired/`.
- `outbox/crans-presentation-gray.md` (E16) is ready to send according to its ledger row, but the ledger's "Ready to send" said none. Both lists now name it.
