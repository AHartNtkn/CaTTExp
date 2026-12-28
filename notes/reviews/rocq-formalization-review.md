# Review of the external team's Rocq formalization

*Started 2026-12-28, ledger S161. Thread "Review the Rocq port". The team works from [`../conjectures/outbox/complete-rocq-formalization.md`](../conjectures/outbox/complete-rocq-formalization.md) ("the list") and pushes to `main`. This note says what is checked at each push, and records each result. The proofs are the team's to write; the review does not write them.*

**Last commit reviewed:** `d13e98b17` (2026-12-28).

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

### 1. `2b50da315` to `d13e98b17` (26 commits, 2026-12-28): passes

**Verdict.** Honest work that follows the list. Nothing is claimed that is not proved, and no statement is weaker than the list asks for. The index `rocq/Formalization.md` (I.6) marks every theorem but 2 and 5 as open, and says for the partial results what is missing. There is one error, and it is in the list (R-1).

*Checked:*
- **No gaps.** A clean build passes. `make audit` compiles `Audit.v`, where the proofs of Thms 2 and 5 have the types in `Statements.v` and use no axioms. `rocqchk` on the library finds no axioms and no disabled checks. The excluded words do not occur in the library. `check_project.py` has become stricter.
- **Thm 2** (`Statements.v`): the identity, composition and associativity laws for types, terms and argument lists, on well-scoped expressions, as the list has it. The substitutions are complete lists. `Facts/SubstitutionJudgment.v` relates them to the partial ones that the rules use.
- **Changes to the kernel** (`Coherence.v`, `Rules.v`, `Scope.v`, `Syntax.v`), clause by clause:
  - generators, values and cells of 𝔉(Θ₀) now use only the names that remain after contraction, as Defs 6–8 ask. Before, a removed name could still be counted;
  - (eqv) asks for the type x → y in place of x ≡ y, so its conclusion is no longer among its premises (Def 4);
  - substitutions into a context (`j_sub`) and arguments of a telescope (`j_args`) are two judgments with the rules of the sheet.
- **New definitions:** directed complexes, their tensor, νK, and the category □ of shapes agree with Def 6 and C.1. The orientation test has the direction that Def 6 gives, in both gaps, for the tensor of two globes. Its link to the kernel's SC is listed as open.
- **The checker:** `run_sound` proves that what it accepts is derivable, at every fuel. Completeness is open, so Thm 12 is open, as the index says.
- **Tests.** All quick tests pass. All 343 slow tests pass. The four known holes of G.5 are still refused.
- **Time (H.7).** `make timing` passes.

*Findings:*
- **R-1, an error in the list, found by the team.** The first sentence of Thm 7 has no condition on Θ, and Part B ranges over raw expressions. Read that way it is false. For the raw list Y : ⋆, X : ⋆, f : X → Y, c : f ≡ u, d : c ≡ X, with u = coh over the empty context, two orders of contraction leave different numbers of entries. `Tests/ContractionChoices.v` proves both runs, and proves that the list is not a context (c uses the map f as an object). I checked both runs against Def 9. *Correction:* "Let Θ be a context" belongs before the whole of Thm 7. The paper proof (`contraction-without-display-check-2026-12-23.md`) starts from a context, and (coh) only uses contexts, so nothing else changes. Thm 7 for contexts is open in Rocq.
- **R-2, for later, no defect now.** The rule (op) has the premise that the arity Γ_h is a context (through `j_sub`), as the sheet's judgment Δ ⊢ σ : Γ_h does. So the part of Thm 6.6 on the arities of (prod), (img) and (fill) does not follow from "the premises hold", and has to be stated by itself: each arity is a context, and each type is a type over it.
- **R-3, for later, no defect now.** Thm 2 is about well-scoped expressions, and there is no proof yet that derivable judgments are well scoped. Thms 1, 3 and 4 will need it.
