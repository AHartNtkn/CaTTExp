# Review of the external team's Rocq formalization

*Started 2026-12-28, ledger S161. Thread "Review the Rocq port". The team works from [`../conjectures/outbox/complete-rocq-formalization.md`](../conjectures/outbox/complete-rocq-formalization.md) ("the list") and pushes to `main`. This note says what is checked at each push, and records each result. The proofs are the team's to write; the review does not write them.*

**Last commit reviewed:** `08878d4bc` (2026-12-28), the starting point. Nothing by the team had landed.

## What is checked at each push

1. **What changed:** the commits after the last one reviewed that touch `rocq/` or the list. A change to the list itself is reported, since the list is what the work is measured against.
2. **No gaps (H.1, H.2).** A clean build. `rocqchk` on the library, and `Print Assumptions` on each new theorem. A search for the words that H.1 excludes, for section hypotheses that are never discharged, and for fields added to `StandardModel`. The kernel, Part B and Part E may use no axiom at all.
3. **Assumptions about the model (C.2).** Each field against its row (P1–P14, O1, O2) and the three tests there. No field may be the meaning of a kernel rule.
4. **Statements.** Each statement against its number in the list, word by word: every quantifier, dimension, gap, side, variance, number of inputs and carriers, and nesting depth. A restricted form counts as missing. A premise that cannot be met, or that contains the conclusion, is a defect.
5. **Definitions (Part A).** Each changed definition against the sheet, clause by clause: a missing case, an extra premise, an extra rule. One syntax and one set of judgments (H.4).
6. **Known holes.** The refused tests of H.6 stay refused, above all the four that made earlier versions inconsistent (G.5): a family over Γ that is not a fibration, a part of `El`, a value U(Ψ) not over Core(Z), and the value of an entry ≡ over ⋆ that is not invertible.
7. **The rest of Part H:** no examples in the library, and the time limits of H.7.

Unfinished work is not a defect. It is recorded as open and not as a finding, unless a statement or comment claims more than is proved.

## Starting point: `08878d4bc`

- `rocq/Kernel/` is the same as at `7e881b5ad`, the commit that the list cites. Since then `rocq/` has changed only in `Checker/`, `Tests/` and the README.
- The default build passes in 22 seconds with `-j4`. `rocqchk` on the default build finds no axioms, no `type-in-type`, no unsafe fixpoints and no assumed positivity. `check_project.py` reports no problems.
- Of Parts B–E only Thm 5 (uniqueness of types) is proved, as G says. There is no `Statements.v`, `Audit.v` or `StandardModel` yet, and no table from the numbers of the list to names in Rocq (I.6).
- The sheet has changed once since `7e881b5ad`: in §6 a cell r over ω now has ω : u ; p → v ; p, where it had w_u → w_v (S160 (iii)). The list already asks for the new form, so the two agree.

## Reviews

None yet.
