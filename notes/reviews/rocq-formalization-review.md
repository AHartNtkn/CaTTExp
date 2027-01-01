# Review of the external team's Rocq formalization

*Started 2026-12-28, ledger S161. Thread "Review the Rocq port". The team works from [`../conjectures/outbox/complete-rocq-formalization.md`](../conjectures/outbox/complete-rocq-formalization.md) ("the list") and pushes to `main`. This note says what is checked at each push, and records each result. The proofs are the team's to write; the review does not write them.*

**Last commit reviewed:** `6c2d830b5` (2027-01-01).

## What is checked at each push

1. **What changed:** the commits after the last one reviewed that touch `rocq/` or the list. A change to the list itself is reported, since the list is what the work is measured against.
2. **No gaps (H.1, H.2).** A clean build. `rocqchk` on the library, and `Print Assumptions` on each new theorem. A search for the words that H.1 excludes, for section hypotheses that are never discharged, and for fields added to `StandardModel`. The kernel, Part B and Part E may use no axiom at all.
3. **Assumptions about the model (C.2).** Each field against its row (P1–P14, O1, O2) and the three tests there. No field may be the meaning of a kernel rule.
4. **Statements.** Each statement against its number in the list, word by word: every quantifier, dimension, gap, side, variance, number of inputs and carriers, and nesting depth. A restricted form counts as missing. A premise that cannot be met, or that contains the conclusion, is a defect.
5. **Definitions (Part A).** Each changed definition against the sheet, clause by clause: a missing case, an extra premise, an extra rule. One syntax and one set of judgments (H.4).
6. **Known holes.** The refused tests of H.6 stay refused, above all those that made earlier versions inconsistent (G.5): a family over Γ that is not a fibration, a part of `El`, a value U(Ψ) not over Core(Z), the value of an entry ≡ over ⋆ that is not invertible, and an entry whose value uses the entry itself (S166).
7. **The rest of Part H:** no examples in the library, and the time limits of H.7 (for Parts A and B in total, a guideline of 5 minutes).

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

### 2. `daed82097` to `165d72c7e` (22 commits, 2026-12-28 and 29): passes

**Verdict.** Honest work that follows the list. No further numbered theorem is claimed: 2 and 5 are proved, and the index marks the rest as open. The new results on Thm 1 depend on one unproved statement, `aligned_slice_ambient_transport`. It is an explicit premise of each theorem that uses it, and the index says so.

*Checked:*
- **No gaps.** Clean build, `make audit` and `make timing` pass. All quick tests and all 343 slow tests pass. No axioms, and none of the excluded words in the library.
- **R-1 is settled:** Thm 7 of the list now begins with "Let Θ be a context" (`a4b7e81e1`). The change of the text is only that.
- **R-3 is settled:** `Facts/TypingScope.v` proves that contexts, types, terms, argument lists and substitutions of derivable judgments are well scoped, for any checked list of definitions.
- **Two defects of the kernel, found by the team and repaired.**
  - (con) at (mor), over a signature cut after the first part of a cell between families, accepted a term with an unbound variable in a place that no premise looks at. The cut parts now are entries of their own (`over_value_first`, `over_cell_first`, `star_cell_first`), which hold only what is used. I checked that they are allowed only as the last entry of a signature at (mor), and that the inverse data left out there are not needed: (mor) does not say that a structure exists.
  - (lift) at an entry whose source is a variable of Γ: after a substitution for that variable the term no longer had the substituted type, so Thm 3 was false. The map S(h) is now always formed when the source is recorded over a part of the signature.
- **Def 1, no stored counts** (G.2.13): the numbers of parts are gone from the entries. So a part of `El` can no longer be written, and the refused tests for that case (H.6) were removed for this reason. The tests of the other known holes are unchanged and still refuse.

*Findings:*
- **R-4, a question the team left open, answered by hand.** The rule `lies_value` can use a family that no premise checks, and the team asks whether an ill-typed signature can pass because of that. I find that it cannot. Such a family over Core(Z) comes from `family_over`, so Z, the total object and the projection are all over Γ and contain no carrier. The projection is then displayed in the entry that uses it (`sliced_first`, `sliced_last`, and the second case of `lies_comma`), where it is typed. The places that do not display it (`sliced_fixed`, `sliced_cone`) occur only in last signatures, where the source contains a carrier, so it is not over Γ. This is an argument by hand and not a proof in Rocq. If it is wanted as a theorem, the statement is: if Δ is a signature by the rules and its context is typed, then every projection that the slice relation uses can be chosen typed.
- **R-5, for Thm 12, no defect now.** `Tests/PlacesAmbientTypedProjection.v` proves that the checker refuses a judgment of naturality that the relation accepts, through the same rule. So the checker is incomplete there. A repair that asks for the family in the premises of the rule would settle R-4 and R-5 together.
- **R-2** stays open for Thm 6.

### 3. `819dbd0a4` to `afc1bb07e` (7 commits of the team, 2026-12-29): passes

**Verdict.** Honest work that follows the list. No further numbered theorem is claimed. Thms 3 and 7 are proved up to two statements, which are explicit premises and marked open in the index: `aligned_slice_ambient_transport` (as before, for Thm 1) and, for Thm 7 only, `supported_naturality_with_missing_names`.

*Checked:*
- **No gaps.** Clean build, `make audit` and `make timing` pass (Parts A and B in 57.6 s). All quick tests and all 343 slow tests pass. No axioms, and none of the excluded words in the library. `Statements.v`, `Audit.v`, the refused tests and the list are unchanged.
- **Def 9, a defect found and repaired by the team.** The kernel gave an entry ≡ between objects and an entry ≡ between multimaps the same dimension. So the order was free where the sheet fixes it. `contraction_dimension` now counts a multimap as an arrow of dimension 1. This is the sheet's order. The native checker already had a mode for it.
- **Def 5.** `Kernel/PastingRules.v` states (pss), (pse), (psd) and (ps) with a gap 0 or 1 that is kept until its vertex closes, as in the sheet, and `globular_pasting_order_iff_named_ps` proves that they give the same orders as the unary trees that (coh) uses.
- **Def 4, standalone judgments.** `Kernel/Judgments.v` states Γ ⊢ E ▷ δ and the two judgments of signatures over Γ with exactly the premises of the rules. It adds no rule.
- **Removed files.** The 45 files on the old marked syntax and two standalone facts, as G.3 allows. The README says where they are in the history. No test was removed.
- **`check_timing.py`:** the limits are the same. Only the timing hook moved to a file of its own.

*Findings:*
- **R-6, main finding, for Defs 1 and 11: a term of (con) at (mor) does not record the families in its type.** Let C be a type of cells between families w and w′. In the kernel C shows only the total objects W and W′, and the rule `r_natural` asks that *some* families w and w′ with these total objects exist and are typed. Neither the term nor its type names them.
  - *Example.* Let Γ contain a map p : E → N, and let S → N be a map that uses a carrier. Take for W the pullback of E along it. The term is accepted iff there are terms in Γ for the lifts and the rest of the data that make p a fibration, cocartesian or cartesian. The term contains p and does not contain these data, so a checker has to find them.
  - *Consequences.* (i) Thm 12 needs a procedure that decides whether such data exist, from everything in Γ. I know of none, and I would not expect one. The checker now tries a finite list of candidates, and its own comment says that it can miss some. (ii) The premise `supported_naturality_with_missing_names` in the work on Thm 7 is needed only because the data can use names that the term does not contain. (iii) R-5 has the same cause.
  - *It is not unsound.* The data must exist and be typed. Only the record is missing.
  - *Repair.* The sheet already asks for it: a term records every premise, and a part is left out only if it can be computed from the rest without typing (*Displayed boundaries*, §1). So `con` and `conb` at `eMor` should carry the families fs, and the rule should read them from the term. With that, (nat) at a cell between families is checked without search, and the second premise of Thm 7 should go, since the names in the data are then names of the term. The first premise is not affected. The sheet's list of what each former carries did not mention this case, and neither did Def 11 of the list. Both now do.
- **R-4** has the same form in the slice relation, where a projection is chosen and not recorded. Recording it there would settle R-4 too.
- **R-2** and **R-5** stay open.

### 4. `d67fc5e41` (1 commit, 2026-12-29): passes, and Thm 3 is proved

- **Thm 3 (substitution) is proved** for any checked list of definitions, with no other premise. `Statements.Thm3` has the seven judgments that the list names, for all contexts and all substitutions. I compared it with the list word by word, and nothing is missing.
- **The open statement behind Thms 1, 3 and 7 is proved.** `aligned_slice_ambient_transport` was a premise in reviews 2 and 3, and is now a theorem. The renaming results no longer need a premise on slices. Thm 1 has no audited statement yet.
- **Two premises were added to the kernel**, in the relation for signatures over Core(Z): a nested signature must be first or last (`lies_structure`), and the source value of a cone must be a term of ⋆ (`sliced_cone`). The sheet says both, since U(Ψ) and terms of ⋆ are defined only for such data. The rules had accepted malformed values there, and the statement above failed for these. No accepted test is lost, and there are new accepted tests for a nested signature that uses a carrier around it.
- *Checked:* clean build, `make audit` and `make timing` (Parts A and B in 62.9 s), all quick tests and all 343 slow tests pass. No axioms.
- **R-6 stays open.** Its statement `supported_naturality_with_missing_names` is now the only unproved premise in the typing of the contraction substitution (Thm 7). R-2, R-4 and R-5 are unchanged.

### 5. `aacbe303c` to `03346a141` (22 commits, 2026-12-29): passes

**Verdict.** Honest work that follows the list. **Thm 1 and item 5 of Thm 6 (arrow) are proved**, for every checked list of definitions and with no other premise. The index marks the rest of Thm 6 as open.

*Checked:*
- **No gaps.** Clean build, `make audit` and `make timing` (Parts A and B in 64.610s), all quick tests and all 343 slow tests pass. No axioms, and none of the excluded words in the library. No test was removed. New tests check all four results of (arrow) at j = 0, 1, 2 in the first, middle and last input place.
- **Thm 1.** Eight judgments, under any local prefix, for every well-typed renaming. For ⊢ps and ⊢ct the statement asks for a bijection of the entries (**R-7**). This is right. The list said "all judgments", and for these two that is false for weakening, as the team proves (`weakening_fails_for_whole_context`). The list now says it.
- **Thm 6, item 5.** `Thm6_arrow` covers ∂ᵢ, the ends, the cell at i and the moves for every j, X⃗ and Y⃗, and also the arrow case of item 4. Nothing is restricted.
- **Def 4, no Boolean functions in the judgments.** The rule for terms now has a declarative reading, `term_row_holds`, proved equivalent to the evaluator. The records of sources and the test for a carrier are relations. The changes keep the rules as they were. The team lists what is left (`contracts_to`, the lookup of operations).
- **Def 21, a defect of the kernel found and repaired.** At j = 2 the two halves of the boundary ∂ᵢ of (arrow) ended in different terms for the same composite, so the composite did not match literally (`arrow-dimension-two-join.md`). `cmp_face` now uses one order of the two factors. The native checker is not affected, since it has (arrow) only at j = 0 (`checker/src/arrow.rs`).

*Findings:*
- **S165, a gap in our paper proof of Thm 6,** found by the team (`f7-first-part-contraction.md`). I agree with it. The formula of `rules-typed-at-every-signature.md` §4.6 for a morphism at a cell of a cone in ⋆ cannot be used when the signature is cut after the first part of that cell. A repair is proposed there. The Rocq kernel already has the repaired form for the first part.
- **R-2, R-4, R-5** and **R-6** stay open. The team has read the change of Def 11 for R-6 and lists it as to be done.

### 6. `22cc5b873` to `3f077f7cb` (4 commits, 2026-12-29): passes, and most of item 6 of Thm 6 is proved

**Verdict.** Honest work that follows the list. **Item 6 of Thm 6 is proved for (prod) and (img)**, symbols 0 to 5 of 8. (fill), symbols 6 and 7, is open, and the index says so.

*Checked*, on the merge of these commits with the repair of S166 (PR 4428, head `4774f3b0b`):
- **No gaps.** Clean build, `make audit` (seven proofs, no axioms), `make timing` (Parts A and B in 77.3 s, no file or command over its limit) and all quick tests pass. None of the excluded words is in the library. The 343 slow tests pass at `6637ee6a0`, which has the same kernel and checker.
- **Statements.** `Thm6_prod` and `Thm6_img` say, for every checked list of definitions, that the arity of each symbol is a context and its type a type over it, and that the result of every application with derivable premises is a type. Nothing is restricted.
- **Tests.** No test was removed. The four slow checks of the symbols now run in the quick tests too, and nine new ones check the image object and an application of each of the eight symbols.
- The kernel did not change in these commits.

**What reviews 1 to 5 missed: S166.** An entry over a base could be declared over its own value, and this made the kernel inconsistent. I had compared the constructors of `entry_ok` with the sheet and not seen that w stands after d. The review of the native checker found it. Repaired in PR 4428, which I reviewed: the condition stands at each of the five constructors with a value and at `right_base`, and seven new refused tests and `free_loop` cover it. The list of known holes above now has it.

### 7. `cbe0ceba7` to `fd0cb3729` (3 commits, 2026-12-29): passes, Thm 7 and item 6 of Thm 6 are proved, and R-6 is settled

**Verdict.** Honest work that follows the list and the note about the kernel. **Thm 7 is proved, and item 6 of Thm 6** for all eight symbols. The team made Part 2 and most of Part 3 of the note, and says itself what is left of Part 3.

*Checked*, at `fd0cb3729`:
- **No gaps.** Clean build, `make audit` (ten proofs, no axioms) and all quick tests and all 343 slow tests pass. `make timing` passes too (Parts A and B in 69.9 s). None of the excluded words is in the library.
- **Thm 7.** For every context, at any list of checked definitions: two contractions have the same surviving entries with the same types and the same κ, and the same order if globular. κ is a typed substitution. Without an entry ≡, contraction holds iff the presentation is a pasting context with the entries of Θ. Nothing is restricted, and the premise that stood in the typing part is gone.
- **Def 11, R-6 settled.** `con` and `conb` carry a `contraction_motive`: at a type between families the list of sources, the variance and side, and both values. `displayed_natural` reads them from there, and `natural_data_ok` asks that the families are fibrations and that the sources and both total objects are typed. The checker has no search left, so the cause of **R-5** is gone too. That the checker is complete is Thm 12.
- **Def 11, w → w′ dropped.** `natural_cells` is gone. What is left beside ≡ is the row for maps W → S, which the second part of w ≡ w′ needs. The three tests that changed from accepted to refused are of the dropped form, and the two maps from an ambient pullback are accepted as ordinary covariant types, as they should be. No refused test was dropped.
- **S ×_X E is covariant.** `not_total es`, with tests for both sides (`NestedTotalTargets.v`).
- **Left of R-8:** the composite m_σ ; W_v(h) on the left side of the square. `carried` still writes a (con) there, which needs W_v to be covariant. The index says so.

*Finding, S167* (from the native checker): a first signature whose carrier lies over Core(Z) and ⋆ is accepted as a value and refused at (form), (lift) and (mor). It is Part 4 of the note. Tried in a copy of the checker: `first_or_last` and `any_signature` both have to change. The team made the first change in `b4b36dbc5`, after the commits of this review.

### 8. `b4b36dbc5` (1 commit, 2026-12-29): passes, and half of S167 is done

`first_or_last` now has a second case for a signature over Core(Z), with `over_core` and `sliced`, as Part 4 of the note asks. `TwoBases.v` accepts a carrier over Core(Z) and ⋆, and refuses it over an object that is no Core(Z), in a last signature, and with another carrier over a different base. The facts about signatures are adapted, and no audited statement changes. At `131fc330c`: clean build, `make audit` (ten proofs, no axioms), all quick tests, all 343 slow tests and `make timing` (Parts A and B in 76.5 s) pass. *Left:* `any_signature`, for (mor). The team says so itself.

### 9. `a398290c8` to `781ea144d` (4 commits, 2026-12-29): passes, and S167 is settled

**Verdict.** Honest work that follows the list and the note about the kernel. No further numbered theorem is claimed.

*Checked:*
- **`a398290c8`, the kernel change at (mor).** `any_signature` has its second case, for a signature over Core(Z), word for word as in Part 4 of the note. The checker follows it (`any_signature_b`). `CoreSliceMorphisms.v` has the two signatures of the note and their initial parts as accepted tests, at ⋆⁺ ◁ and ⋆⁻ ▷. As refused ones it has a carrier over an object that is no Core(Z), a cell over a wrong projection, and an entry without its cell or its value. Both contractions, (lift) and (mor), pass in full at both signatures on both sides. The run that was missing in review 7 (the signature with d at ⋆⁻ ▷) is one of them. **S167 is settled.** With it, `99:52` agrees with the native checker, which was the last item of S167.
- **`0d259f685`, R-6.** (con) and (con-β) at (mor) generate the judgment of naturality from the two values that they display, with the whole list of premises. A test changes one lift of the second family and nothing else, and both terms are refused. This confirms that R-6 is settled.
- **`ca52afbc5`, R-4.** The counterexample to completeness of the checker at a naturality judgment alone has no premise left. So the present checker does not prove **Thm 12**. This does not refute Thm 12, since another program may find the projection. `source_only_projection_cannot_be_complete` proves that it cannot be computed from the source alone, so it has to be recorded, as R-4 proposes, or found in the entries.
- **`781ea144d`, toward the rest of Thm 6.** Formation of the result of (lift) at a first signature with a carrier and one operation with ambient inputs, and of the component and the identity component of such an operation at any carrier. The index says what is open: general signatures, and whiskering at inputs that depend on the carriers.
- **No gaps.** At `781ea144d`: clean build, `make audit` (ten proofs, no axioms) and all quick tests pass. All 795 slow tests pass at the kernel of `ca52afbc5`, which this commit does not change. `make timing` passes at `ca52afbc5` (Parts A and B in 85.7 s of 120 s).

**The test program (PR 4459, by the thread that keeps the native checker).** It leaves out the parts of a term that a substitution cannot change. Right by reading, since every traversal in the kernel and the checker is a renaming with `up_ren` or a substitution with `up_sub`. It was also run in a copy that enters each such part anyway and compares the result and the free variables: no difference in 2.76 million such parts of the quick tests, and none in the slow tests. `checker/cross-check.sh` with it: 10291 items accepted by both, 228 refused by both, 7 known differences (R-8), 21 without an answer in 20 s, and none with another verdict.

**A simpler end for R-8.** The thread that keeps the native checker proposes to refuse a cell between families whose map ends in a total object that is not covariant, in place of the composite on the left side and Lemma 3. I checked against `Kernel/Places.v` that no first or last signature loses an entry:
- `ok_star_cell` asks `m <> FirstOnly`, so a first signature has no such cell.
- In a last signature the source of the cell is a carrier X of it, or X.N (`from_carrier`). A last signature has no El of its own, and the source of U(Ψ) is a Core(Z), which is neither. So the target is a pullback X ×_N E_F with N and F from outside, which is covariant.
- What is left is (mor) at a signature that is neither, and there the entry has no universal structure behind it.

The condition has to be a premise of the entry. Without it the entry is accepted and its component has no type, and Thm 6 fails. *Done on the sheet and in the native checker* the same day (PR 4462, read: holds). For Rocq it is one premise in `ok_star_cell` and `ok_star_cell_first`, and `carried` stays as it is (Part 3 of the note). Run in a copy of the Rocq checker: with `cov (es ++ vis) hid bz` it wrongly refused 30 items, among them the universe of vignette 100, because the carriers around a Ψ over Core(Z) have to count as fixed. With `cov (es ++ vis) [] bz` every item agrees.

*Open for the team:* the rest of R-8 (this premise), R-2 (arities, Thm 6), and R-4 with Thm 12.

### 10. `9fdd12695` to `160451d4d` (3 commits, 2026-12-29): passes, R-8 is settled, and the typing half of R-4 is proved

**Verdict.** Honest work that follows the list and the note. No further numbered theorem is claimed.

*Checked,* at `160451d4d`:
- **R-8 is settled.** `ok_star_cell` and `ok_star_cell_first` have the premise of Part 3 of the note, `cov (es ++ vis) [] bz` of the total object where the map ends, and the checker has the same. `carried` stays. `FamilyCellTargets.v` accepts a U(Ψ) that is not covariant as a value and as a source, at both variances, and refuses it as a target from a covariant source, from itself, and with a cell ≡ on it, for the full entry and for its first part. On the native checker's vignettes 97, 99, 100, 103 and 110 no verdict differs (390 accepted by both, 11 refused by both, 7 without an answer in 20 s).
- **R-4, typing: proved.** `formed_slice_has_typed_projections`: for every slice over Core(Z) that is placed as first or last in a formed context, every projection that the rules for the slice use can be chosen with its type. This is the statement that review 2 gave a hand argument for, with no premise beyond checked definitions. It is not about witnesses deeper inside `lies_over`, and the index says so. *Left of R-4:* finding such a projection by a program, which Thm 12 needs.
- **Thm 6, items 1 to 4, for a fragment.** The context and point of (mor), every component, the type of every (lift), and the context and point of (con) at (lift), for signatures of carriers and operations into earlier carriers with any number of sources, each over Γ, a carrier, or a compound expression with its recorded part. For a compound source the fragment asks for covariance twice, in the signature and at its recorded part over the variables of the morphism. That the second follows from the first is open, and so are cells and carriers over a base. The index says both. `simultaneous_whisk_map_formation` types the whiskering of a multimap at all its inputs at once.
- **No gaps.** Clean build, `make audit` (ten proofs, no axioms), all quick tests and all 795 slow tests pass. `make timing` passes: Parts A and B in 85.2 s of 120 s. (A first run right after unpacking had two `Require` lines over 2 s from a cold disk, and passed when repeated.)

*Open for the team:* the rest of Thm 6 with R-2 (arities), and the search half of R-4 for Thm 12.

### 11. `e8fee8183` to `0cdc7ad9e` (9 commits, 2026-12-29): passes, Thm 13 is proved, and R-9 is new

**Verdict.** Honest work that follows the list. Thm 13 is proved as the list states it. The new checker shows that one relation of the kernel is weaker than Def 14 (R-9). The relation was so before these commits, and earlier reviews missed it.

*Checked,* at `0eb3abd29` and again at `0cdc7ad9e`:
- **Thm 13.** `Statements.Thm13` has both halves. For every checked list of definitions, unfolding sends each derivable judgment to one derivable without definitions. A judgment that mentions no definition is derivable with the list iff it is without. It covers all seven forms of judgment. `unfold_registry` replaces the newest definition first, in every part of the syntax. `judgment_operation_head_bound` visits every part too: signatures, values, families, motives, side conditions and the data of (nat). No premise is added.
- **No gaps.** Clean build, `make audit` (eleven proofs, no axioms), all 23 quick groups and all 795 slow tests pass. `make timing` passes: Parts A and B took 110.6 s at `0eb3abd29` and 93.3 s at `0cdc7ad9e`, of 120 s. No refused test became an accepted one. `Kernel/` has two new files (`Unfolding.v`, `OperationHeads.v`) and no change to a rule.
- **Thm 6, more of items 1 to 4.** Fields with cells, recorded sources of mixed kinds, ordinary commas, whiskering in all dimensions, and the first two components at El. `self_pull_typed_from_right_unit` has the missing cell as a premise, and the index says that it is open.
- **R-4, search.** The checker now reads a projection from the comparison that displays it. The known example that it refused wrongly is accepted.
- **Against the native checker,** all numbered vignettes of `0eb3abd29` (143 and 144 came with the last commit and were not run): the same verdict on every item with an answer, except two. The index reports both.
  - Vignette 97, line 17: native accepts, Rocq refuses. The checker at `160451d4d` accepted it. This is a gap of the search only (Thm 12).
  - Vignette 99, line 28: native refuses, Rocq accepts. This is R-9.

*Open for the team:* the rest of Thm 6 with R-2 (arities), and the search half of R-4 for Thm 12, with vignette 97 line 17.

### 12. `1b69bd8ae` to `3c11fe816` (7 commits, 2026-12-30): passes, and R-9 is settled

**Verdict.** Honest work that follows the list and the note. No further numbered theorem is claimed.

*Checked,* at `3c11fe816` (built from `74334efc2`):
- **R-9 is settled.** `lies_fixed` is the clause of Part 5 of the note. `lies_value` no longer takes a value whose family over Γ is made up. It follows `slice_value_origin`: the El of a carrier, a placed structure, or a pullback, for which only the total object and the map are read. `formed_slice_has_typed_projections` is proved again with the new clause, and keeps the projection that a comparison displays.
- **Tests.** Vignette 99 line 28, the composite of two identities and the bare map are accepted now, as Part 5 asks. An object in the place of a map stays refused. No other refused test changed.
- **Against the native checker,** on the vignettes about ⋆ and Core(Z) (82, 86 to 100, 103 and 110): 1,895 items accepted by both, 52 refused by both, 17 without an answer in 6 seconds, none different. Vignette 97 line 17 is accepted again.
- **Thm 6, more of items 1 to 4.** Morphisms at carriers over a base, the components at El given the preceding entries, and the two comparisons of the pullback along the identity. The index says what stays a hypothesis.
- **Thm 12 and Def 25.** The premises of most rules are smaller than the conclusion by a rank. The rest is open, and the index says so. For `grpd` the pieces at the generic arrow are typed.
- **No gaps.** Clean build, `make audit` (eleven proofs, no axioms), all 23 quick groups and all 795 slow tests pass. `make timing` passes: Parts A and B in 107.3 s of 120 s.

*Open for the team:* the rest of Thm 6 with R-2 (arities), the search half of R-4 for Thm 12, and Part 6 of the note (the move mv at (arrow), S178). The time for Parts A and B is now close to its limit (93 to 111 s in the last three runs), while Thm 6 still grows. It is worth making it faster before the limit is reached.

### 13. `3c11fe816` to `fb6578eb7` (9 commits, 2026-12-30): passes, with a defect of the rules that the team found

**Verdict.** Honest work that follows the list and the note. No further numbered theorem is claimed. One clause of Thm 25 is audited and marked as partial.

*Checked:*
- **R-10, a defect of the rules, found and proved by the team.** `Tests/CoreSliceLiftCounterexample.v` gives a derivable lift whose type is not formed, without axioms. So Thms 4 and 6(1) fail for the present rules. Nothing false follows, since the term cannot be used at a type that is checked. The cause is `cov_form`: it lets a nested signature be over Core only if the one around it is, against the grammar of the sheet. The repair is in [`nested-structures-over-core-answer.md`](../conjectures/outbox/nested-structures-over-core-answer.md), with what was run.
- **Part 6 of the note is done.** `arrow_move` (`Kernel/Named.v`) is one coherence at j ≥ 1, with the context and type that the note asks for. `Thm6_arrow` has a clause for it and keeps the clause for an arbitrary m.
- **Thm 25, one clause.** `Thm25_groupoid_after` says: for p : E → X with `grpd_1` data on X, in the last gap, the eight fields of Fib(X) at After are typed, for both variances, with witnesses that the proof gives. This is the statement for ▷ only. The index says that Before is open.
- **Against the native checker,** at `d6c3ae223`, all vignettes, with mv exported as a coherence: 58,220 items accepted by both, 259 refused by both, 59 without an answer in 30 seconds. The 13 lines of `replay-known.txt` for vignettes 18, 38, 40 and 74 agree now, also with the export as it is. The 104 other known differences were the fault of `kcheck` in S182. With an export that writes the identity in the first slot, the 77 listed items of vignettes 166 to 172 are accepted by both.
- **No gaps.** Clean build and `make audit` (twelve proofs, no axioms) and all 23 quick groups at `1f0a2a794`. All 795 slow tests at `d6c3ae223`, which has the same kernel and checker. The new test of `fb6578eb7` compiles and uses no axioms.

*Findings:*
- **R-11, the time limit (H.7).** Parts A and B do not build within 2 minutes any more. `make timing` alone on the machine took 117.3 s once at `d6c3ae223`, and was stopped at 120 s twice there and once at `1f0a2a794`. Without the limit the build takes 135 s. No file is over 10 s. There are 591 files with an average of 0.7 s, and a large part of that is loading, so joining small files would help most.

*Open for the team:* Part 7 of the note (R-10), R-11, the rest of Thm 6 with R-2, and the search half of R-4 for Thm 12.

### 14. `fb6578eb7` to `9f8b24852` (7 commits, 2026-12-30): passes, and R-10 is settled

**Verdict.** Honest work that follows the list and the note. No further numbered theorem is claimed.

*Checked:*
- **R-10 is settled.** `cov_form` and `cov_step` have the change of [`nested-structures-over-core-answer.md`](../conjectures/outbox/nested-structures-over-core-answer.md) word for word, and nothing else in `Kernel/` or `Checker/` changed. The old counterexample is now a proof that the lift and its type are formed. `Tests/NestedCoreChecks.v` covers all rows of §4 of the answer, the refused ones too, with controls.
- **Thms 4 and 6(1), a large part.** `ordinary_lift_rule_formation` types the result of (lift) for every first or last signature of carriers, bases, El, multimap entries and their cells over a base, with nested sources over Core. `non_core_lift_type_formation` does it for every signature that is not over Core(Z), with values and cells over ⋆. The index says that values and cells over ⋆ in a signature over Core(Z) are open. It claims neither theorem.
- **Thm 12, a part.** The descent of the checker is proved for the contractions of a signature with one carrier. The rest is marked open.
- **The audit scripts.** `check_project.py` reads comments by a faster scan. By reading, it has the same result as before.
- **No gaps.** Clean build and `make audit` (no axioms, no disabled checks), 25 quick groups and all 795 slow tests at `9f8b24852`: 0 wrong.
- **Against the native checker,** at `9f8b24852`, all vignettes: 58,390 items accepted by both, 277 refused by both, 115 without an answer in 20 seconds, and no difference. The 26 lines that were left in `replay-known.txt` all agree. The list is empty now.

*Findings:*
- **R-11, the time limit (H.7): better, still open.** 29 files were joined to others. A plain `make -j4 parts-ab` takes 107 s in a fresh tree. `make timing` was stopped at 120 s on the same machine (one run). It also records the time of each command, which may be the difference. No margin is left for more proofs.

*Open for the team:* R-11, the rest of Thms 4 and 6 with R-2, and Thm 12 with the search half of R-4.

### 15. `9f8b24852` to `0c64a5475` (10 commits, 2026-12-30): passes. Thms 4, 6 and 12 are proved

**Verdict.** Honest work that follows the list. Three more numbered theorems are proved for the current rules, and R-2 and R-4 are settled.

*Checked:*
- **Thm 4 is proved in full.** `Statements.Thm4` types the context and the type of every typed term, every part that a term displays (`Kernel/Displays.v`), and every literal expression in its own context (`Kernel/LiteralOccurrences.v`). It assumes only a checked registry.
- **Thm 6 is proved in full,** which settles **R-2**. `Thm6_result_types` covers every term rule, and items 1 to 6 are stated one by one. `Def20_binary_product_equations` settles G.2.10: the kernel's equation for (prod) is equivalent to the two equations of the projections.
- **Thm 12, the theorem, is proved.** `check_kernel_b` and `infer_kernel` are total on raw input and take no fuel. Over a checked registry the first returns true iff the judgment is derivable, and the second returns A iff the term has type A. No premise is left. This settles the search half of **R-4**. *Not finished:* the last sentence of Thm 12 asks for a run inside Rocq on the test set of H.6. Rocq now runs selected cases. The full run (`make tests-verified`) was stopped by the team before it ended, and the index says so.
- **Thm 11, a part.** `Thm11_kernel` decides the kernel's side condition SC for raw types over a pasting context with distinct names. The comparison with Def 8 (𝔉) is open and marked open. **Thm 10** has a small part, also marked.
- **One change of the kernel,** in `Places.v` (`fixed_total`, `fixed_map_total`). A pullback S ×_N E along any map E → N over Γ now counts as a fixed place inside a term over Core(Z), with no lifts recorded. This is right. It is a cone of the second form of the sheet, the pullback is preserved, and the slice check itself did not change.
- **The checker** tries every outcome of a contraction in the side condition of (coh). The example that needs this, `Tests/RawCoherenceChoices.v`, has a context that is not formed, so the kernel had no defect there.
- **No gaps.** At `0c64a5475`: clean build, `make audit` (no axioms, no disabled checks), 25 quick groups and all 795 slow tests, 0 wrong.
- **Against the native checker,** at `3b0a99d2b`, all vignettes: 61,834 items accepted by both, 284 refused by both, 104 without an answer in 20 seconds, and no difference. The last commit changes no file of `Kernel/` or `Checker/`.

*Findings:*
- **R-11, the time limit (H.7): worse, open.** `make timing` was stopped at 120 s at both commits. A plain `make -j4 parts-ab` in a fresh tree took 129 s at `3b0a99d2b` and 132 s at `0c64a5475` (107 s at review 14).

*Open for the team:* R-11, the full run of Thm 12's programs on H.6 inside Rocq, Thms 8 to 11 and 14 to 16, and Parts C to E.

### 16. `0c64a5475` to `437358589` (8 commits, 2026-12-30): passes. Thm 10 (2) is proved, and Thm 9 had an error in our list

**Verdict.** Honest work that follows the list. The new files are about the values of terms in the free structure 𝔉. No file of `Kernel/` or `Checker/` changed.

*Checked:*
- **R-12, an error in the list, corrected.** Thm 9 was false as written. It allowed a context Θ that is not operation-free. The team's example (`Tests/ContractionValueCounterexample.v`) is X : ⋆, y : ⋆, c : G ≡ y, with G a first structure. Contraction removes y and puts G in its place, so the operation-free term y becomes G, and G has no value in 𝔉. I read the example, and it is right. (coh) already asks that Θ is operation-free, so no rule is affected. The list now asks it in Thm 9 too.
- **Thm 10 (2) is proved.** `Statements.Thm10_2`: in both gaps, no operation-free term has the type of the reverse interchanger, for every order of the declarations. I compared both directions with the orientation test of Def 6. `Tests/InterchangerDirections.v` checks that the reverse type is a type and that the forward coherence is accepted, so the theorem is not empty.
- **Thm 9, a large part.** Every typed operation-free term over a pasting context has a value in the kernel's sense, unique up to the order of its chain, with the boundary that its type names. It is not yet shown that this value is a cell of 𝔉, and the index says so.
- **Thm 11, a larger part.** The kernel's SC agrees with Def 8 for maps between objects over any planar pasting context, and for cells and equations between typed operation-free terms in a connected piece. The general comparison is marked open. So is Thm 8. Thm 10 (1) has the total cell in the kernel's form.
- **Thm 12, the run inside Rocq.** The checker reuses judgments that it has already checked. Interchangers of a map with three inputs, and (lift) at m, now pass inside Rocq. The full run is not finished: the slow group on (img) and (fill) ran out of time.
- **No gaps.** At `437358589`: clean build, `make audit` (no axioms, no disabled checks), 25 quick groups and all 795 slow tests, 0 wrong. The comparison with the native checker in review 15 still holds, since the kernel and its checker are the same.

*Findings:*
- **R-11, the time limit (H.7): better, still open.** Parts A and B now build in 118 s, in `make timing` and in a plain build of a fresh tree, against a limit of 120 s. `make timing` still fails, at one command of 2.4 s (limit 2 s): `Facts/TypingRankSymbolAgreement.v`, line 106. The margin is 2 s, and Thms 8 to 11 will add more.

*Open for the team:* R-11, the full run of Thm 12's programs on H.6 inside Rocq, Thms 8, 9, 10 (1), 11 and 14 to 16, and Parts C to E.

### 17. `437358589` to `8178db334` (14 commits of the team, 2026-12-30): passes. Thms 8 to 11 are proved

**Verdict.** Honest work, and the statements are as strong as the list. With this, Thms 1 to 13 are proved for the present kernel.

*Checked,* by reading `Statements.v` and the definitions that the new statements use:
- **Thm 8.** A map of free structures (`planar_structure_map`) sends objects, maps and pieces, is a total function, is a strict functor on every piece, and preserves the single edges and plugging, in all four cases: a 0-cell on either side, and neighbours in both orders. Every diagram extends to such a map, and two extensions agree at every map and cell (`planar_diagram_extension_property`). `recursive_substitution_property` says that ⟦t[σ]⟧ is the image of ⟦t⟧ in every row, and that both values exist. It covers planar trees, and globular contexts as the trees with one input.
- **Thm 9.** t[κ] has a value in the compact pasting context, in a piece whose inputs and output are those of A[κ], with the boundary that A[κ] names. It uses the corrected premise (R-12).
- **Thm 10 (1).** The identity is the unique cell when the values agree, for objects, maps, cells and equations. The total cell is the unique cell between its two faces, and a tree without shapes has a unique total map. The statement also says when a total cell exists.
- **Thm 11.** `Thm11_geometric`: the program of `Thm11_kernel` returns true iff Def 8 holds, for every formed operation-free type over a pasting context. Def 8 is `nested_geometric_SC`. It asks for exactly one cell in 𝔉 between the values of the two ends. The values are those of Def 7: a coherence has the image of the one cell that SC provides.
- **Thm 12.** `Thm12_standalone` adds programs for ⊢ps, ⊢ct, E ▷ δ, multimaps, and first and last signatures.
- **Thm 14, a part.** `Thm14_current` collects Thms 1 to 13 for the one kernel. The index says that the comparison of the kernel with Part A (G.2) is open, and Thm 14 needs it.
- **No gaps.** At `8178db334`: clean build, `make audit` (29 closed proofs, no axioms, no disabled checks), 25 quick groups and all 795 slow tests, 0 wrong. No rule changed. `Kernel/` has one new file, a definition that was in `Statements.v`.

*Findings:*
- **R-11, the time limit (H.7): worse, open.** The free structure added about 22,000 lines. `make timing` was stopped at 120 s, and a plain `make -j4 parts-ab` in a fresh tree took 166 s.
- **R-13, readable statements (H.8), small.** `Statements.v` should import definitions only. For Thms 8 to 11 it imports files of `Facts/` that also hold proofs, and Defs 6 to 8 are spread over about 15 files there. They should stand in files of definitions, with the number of each definition.
- **R-14, two ways to run the tests: both are needed.** `make tests` runs the extracted table with a fuel bound, on the whole corpus in about a minute. `make tests-verified` runs the program of Thm 12 inside Rocq, and it does not finish on the slow groups. The comparison with the native checker needs the extracted one. The comments now say what each is for. The extracted runner could use the program of Thm 12 itself, which needs no fuel. This is a suggestion for the team.

*Open for the team:* R-11, R-13, the full run of Thm 12's programs on H.6 inside Rocq, Thms 14 to 16 with G.2, and Parts C to E.

### 18. `8178db334` to `151db681b` (3 commits of the team, 2026-12-30): passes. No new theorem of the list, and R-13 is settled

**Verdict.** Honest work. No statement and no rule changed. Thms 1 to 13 are proved, as before.

*Checked:*
- **No gaps.** At `151db681b` a build of a fresh tree passes, `make audit` passes (29 closed proofs, no axioms), and the 25 quick groups have 0 wrong. I did not run the slow tests or the comparison with the native checker, because `Statements.v`, `Audit.v` and the rules are the same. In `Kernel/` and `Checker/` one function (`names`) moved to a file of its own.
- **G.2, a part.** Work towards Def 13 and Def 14 of Part A: tensor sources of ordinary last signatures are translated in order, and two varying inputs are refused. The ordered tensor of a list of sources has its β law against planar postcomposition, and η, given a comparison with the original multimap. That comparison is a hypothesis, and the index says so. The index lists dependent cells, slices and limit targets as open.
- **R-13, settled.** What `Statements.v` imports from `Facts/` is now definitions only, also indirectly. The lemmas that are left below it are in `FreeStructure/`, where the operations on cells carry proofs. The moved definitions are the same as before.

*Open for the team:* **R-11** (`make timing` was again stopped at the limit of 120 s), the full run of Thm 12's programs on H.6 inside Rocq, Thms 14 to 16 with G.2, and Parts C to E.

### 19. `55598d509` (1 commit of the team, 2026-12-31): passes. No new theorem of the list

Only files of `Facts/` changed, and no statement, rule or checker file did. The new lemmas type the comma object of a map with its lift, the data of the lifts of a pulled back family, and arrows between families whose source is an ordered tensor. All are steps towards G.2 for Def 13 and Def 14. The build passes, and the diff has no axiom, no unfinished proof and no disabled check. I did not run `make audit` and the tests again, since nothing that they check changed. Open for the team: as in review 18.

### 20. `55598d509` to `ba3a2459b` (14 commits of the team, 2026-12-31): the proofs pass. The new test program needs too much memory (R-15)

**Verdict.** Honest work. No new theorem of the list, and no statement or rule changed (`Kernel/`, `Statements.v` and `Audit.v` are the same).

*Checked:*
- **No gaps.** At `ba3a2459b` a build of a fresh tree passes, `make audit` passes (29 closed proofs, no axioms), and the 31 quick groups have 0 wrong.
- **The tests run the proved checker.** This is what R-14 suggested. The extracted runner and the replay of our native checker's items now call the program of Thm 12, and not the table with a fuel bound. The replay uses equality of terms as it stands. Before, it ignored the order of the entries in coherences, which no proof covered. Refusal tests can name the exact failure they expect. Three more cases of H.6 are in: the over-value that is not invertible, the pointed cores, and the circle.
- **S1, begun.** `Soundness/` has the degree induction of Lemma S: a family of solutions with chosen lifts has a section that commutes with every shape map and extends a prescribed one. The lifts are derived from a lifting property of the matching fibration, for a fixed inclusion of shapes. The index names what is still an input: the model of O1 and O2, packages whose inclusion varies, and contractibility as a lifting property. These are arguments of the theorems and not axioms. Excluded middle and indefinite description are arguments too, and H.2 allows them in Part C.
- **Thms 15 and 16, begun.** Both dualities are defined on pasting contexts and trees, and preserve them. The action on terms is open.
- **G.2, a part.** The total object, the projection, the lift target and its comparison are typed for the pullback of a family at every variance and side (Def 21). The rest of the lift is in progress.

*Findings:*
- **R-15, the new test program needs far more time and memory: open, for the team.** Slow groups 3 to 7 (the small universe, and the four groups of slices over Core) do not finish on a machine with 16 GB, the size that H.7 names. Each was run alone and was stopped for lack of memory. Single cases of groups 4 and 6 also need more than 10 GB. At `8178db334` the same five groups took 3 to 17 seconds each. The other five slow groups pass. The earlier program shared equal terms and left out the parts that a substitution cannot change (`Tests/share.ml`, now removed), which may be the reason. No verdict is wrong: these cases have none.
- **The comparison with the native checker is slower too.** On 20 vignettes at 5 seconds for each item there is no different verdict. Of 18, 38 and 217, which are of medium size, 42, 34 and 16 items have no answer, and five larger files did not finish in a minute. With the earlier program 38 took 2 seconds with every item answered, and now takes 207. So a full comparison is not practical until R-15 is repaired (S170). The earlier program can still be built from `55598d509`.
- **R-11, build time: worse.** Parts A and B took 248 s in a fresh tree with `make -j4` (166 s in review 17, limit 120 s).

*Open for the team:* R-11, R-15, the full run of Thm 12's programs on H.6 inside Rocq, Thms 14 to 16 with G.2, and Parts C to E.

### 21. `ba3a2459b` to `507df4c83` (15 commits of the team, 2026-12-31): passes. Thms 15 and 16 are proved for operation-free syntax

**Verdict.** Honest work. Two partial theorems of the list are new, and their names and comments say that they are partial. No rule changed: in `Kernel/Syntax.v` two abbreviations are written out, and `Kernel/Orientation.v` is new and only defines the two dualities.

*Checked:*
- **No gaps.** At `507df4c83` a build of a fresh tree passes, `make audit` passes (no axioms), and the 31 quick groups have 0 wrong.
- **`Thm15_operation_free`, `Thm16_operation_free`.** For contexts, types, terms, argument lists and substitutions that are built from variables and coherences only: the total dual and the mirror send derivable judgments to derivable ones, and commute literally with substitution. This is Thm 15 (1) and (2), and the same for Thm 16, on that fragment. I compared the action with Defs 23 and 24. The dual exchanges the ends of every cell and keeps gaps and the order of inputs. The mirror reverses inputs, sends gap g to n − g, and exchanges the ends of cells of even dimension. Both keep ≡ between objects. A reflexivity goes to the reflexivity of the kernel with its arguments reordered, which Thm 15 (3) allows. The other judgments (⊢ps, ⊢ct, signatures) are not in the statement. All formers beyond coherences are open.
- **Def 21, a part.** Six of the fields of the fibration on a pulled back family are typed.

*Findings:*
- **R-15, partly repaired.** The checker now shares shifted signatures and tests free variables by a proved fast test. I ran the cases of slow groups 3 to 7 one at a time, with 25 seconds and 4.5 GB for each: 396 of 430 are accepted, and 34 have no answer. (I stopped before the last 33 cases of group 7.) The cases without an answer are 3: 8 to 10; 4 and 5: 86 to 91; 6: 41, 52, 54, 55, 97 and 124 to 133; 7: 41, 52, 54, 55. Group 4 as a whole still runs out of memory at 16 GB. The other five slow groups pass.
- **The comparison with the native checker** is as slow as in review 20: 38 takes 199 s, with 34 items without an answer at 5 seconds. No verdict differs.
- **R-11, build time: better, still open.** Parts A and B took 179 s (248 s in review 20, limit 120 s).

*Open for the team:* R-11, R-15, the full run of Thm 12's programs on H.6 inside Rocq, Thm 14 with G.2, the rest of Thms 15 and 16, and Parts C to E.

### 22. `507df4c83` to `f9be44cf3` (21 commits of the team, 2026-12-31): passes. Three more partial statements

**Verdict.** Honest work. No rule changed and no theorem of the list is completed. The three new statements say in their names and comments that they are partial.

*Checked:*
- **No gaps.** At `f9be44cf3` a build of a fresh tree passes, `make audit` passes (34 closed proofs, no axioms), and the 31 quick groups have 0 wrong.
- **`Thm15_opaque`, `Thm16_opaque`.** They extend the statements of review 21 to terms with opaque symbols. A checked list of definitions built from variables, coherences and opaque symbols goes to a checked list, and judgments over it go to judgments over the image. That is what the list asks for definitions under Thms 15 and 16. The built-in symbols (prod), (img) and (fill), and all other formers, are open.
- **`Thm25_ordinary_chi_pullback`.** For a checked family, the pullback of its χ along any map has an invertible first projection, at every variance and side. It is a step towards the base change of families in Thm 25. What is left of that step is to identify this projection with the χ of the pulled back lift, and the commits after the statement work on it.

*Findings:*
- **R-15, as in review 21.** I tried again the cases of slow groups 3 to 7 that had no answer, and the 33 of group 7 not tried before. Of all 463 cases, 419 are accepted and 44 have no answer in 25 seconds and 4.5 GB: 3: 8 to 10; 4 and 5: 86 to 91; 6 and 7: 41, 52, 54, 55 and 124 to 133, and 6: 97.
- **R-11, build time: 252 s** (179 s in review 21, limit 120 s). The processor time went from 534 to 773 seconds, so it is not only the load of the machine.

*Open for the team:* as in review 21.

### 23. `f9be44cf3` to `eaf5fd3d8` (34 commits of the team, 2026-12-31): passes. No new statement

**Verdict.** Honest work. `Statements.v`, `Audit.v`, the rules and the checker are unchanged. The commits prove lemmas towards the base change of χ in Thm 25 and make the proofs and the tests faster.

*Checked:*
- **No gaps.** At `eaf5fd3d8` a build of a fresh tree passes, `make audit` passes (34 closed proofs, no axioms), and the 31 quick groups have 0 wrong.
- **The test runner.** Points of contractions now go through a separate check that shares the computed rows. `verified_check_point_exact` and `verified_test_materialized` prove that it gives the verdict of the full checker on the same judgment, so the tests are not weaker.

*Findings:*
- **R-15, a little better.** Cases 52, 54 and 55 of slow groups 6 and 7 now pass. Of all 463 cases of groups 3 to 7, 425 are accepted and 38 have no answer in 25 seconds and 4.5 GB: 3: 8 to 10; 4 and 5: 86 to 91; 6 and 7: 41 and 124 to 133, and 6: 97.
- **R-11, build time: 213 s** (252 s in review 22, limit 120 s). The processor time went from 773 to 643 seconds.

*Open for the team:* as in review 21.

### 24. `eaf5fd3d8` to `587e9af6b` (21 commits of the team, 2026-12-31): passes. No new statement

**Verdict.** Honest work. `Statements.v`, `Audit.v` and the checker are unchanged. The commits go on with the base change of χ in Thm 25 and make the proved checker faster on the operation symbols.

*Checked:*
- **No gaps.** A build of a fresh tree passes, `make audit` passes (34 closed proofs, no axioms), and the 31 quick groups have 0 wrong.
- **The declarations of the operation symbols.** `Kernel/Operations.v` splits `kernel_symbol` into named parts. I put the old definition beside the new one in Rocq and proved them equal at every symbol number, so no rule changed.
- **The tests** of the operation symbols use a shared form of these declarations, and `symbols_exact` and `symbol_applications_exact` prove it equal to the kernel's.
- **`make timing`** passes with the guideline of R-11: Parts A and B 194 s, the tests 46 s, Parts C and D 16 s, Part E 47 s, slowest file 6.1 s.

*Findings:*
- **R-15, better.** 20 more of the 463 large cases of slow groups 3 to 7 pass, so 445 are accepted. 18 have no answer in 25 seconds and 4.5 GB: 3: 8 to 10; 4 and 5: 86 and 87; 6 and 7: 41, 124, 125, 132 and 133, and 6: 97.

*Open for the team:* as in review 21, without R-11.

### 25. `587e9af6b` to `1a577d15a` (76 commits of the team, 2027-01-01): passes. All slow tests pass, and one definition is corrected

**Verdict.** Honest work. `Statements.v`, `Audit.v` and the rules are unchanged. The team found and repaired a definition of `Kernel/Notions.v` that was too weak, which my earlier reviews had missed.

*Checked:*
- **No gaps.** A build of a fresh tree passes, `make audit` passes (34 closed proofs, no axioms), and the 34 quick groups have 0 wrong. `make timing` passes: Parts A and B 206 s, no file or command over its limit.
- **Truncated over a base (§9 of the sheet; `trunc_over`).** The datum at n = −2 is an inverse of the map, so both composites have to be identities. The Rocq definition had only one of the two equations, which makes the map a split monomorphism and not an equivalence. It now has both (`a49045d92`), with a test that shows them. No rule and no audited statement uses this definition, so nothing proved before is affected. `Facts/RelativeTruncation.v` now proves the inverse at every level.
- **The checker** finds the inputs of a transport without building it. `cell_transport_inputs_exact` proves that the result is the same.
- **The tests of H.6.** Two more rows of the list are in: the lift and the contraction at the lift for ⊤ ↓ X and X ↓ ⊤ over ⋆, and the two globes, where the directed 2-cell is refused at the placement of the signature and the same signature without it is accepted. A contraction whose premises have passed is now accepted by a proved shortcut (`verified_test_materialized`, `verified_test_verdict`).

*Findings:*
- **R-15, the tests: settled.** All 18 cases that had no answer pass. The ten slow groups now pass as a whole, each in one run with less than 11 GB: 802 tests, 0 wrong, in under 2 minutes together.
- **R-15, the comparison with the native checker: better, open.** 38 takes 37 s with 7 items without an answer (199 s and 34 in review 21). I ran every sixth vignette, 47 files, with 5 seconds for each item, 110 seconds for each file and 4.5 GB. 28 files finish, and the others run out of time or memory.
- **A known difference in the order of contexts.** In 3 of these files (86, 98 and 260) 31 items have a type that is not literally the one of `kcheck`. In those that I looked at, both types name the same composites, and only the order of the entries in the contexts of coherences differs. `checker/README.md` says that this can happen. The earlier program put them in one order first, and the replay does not since review 20. It is not an error of either checker. But a comparison cannot tell these items from real differences by itself.

*Open for the team:* R-15 for the comparison, the full run of Thm 12's programs on H.6 inside Rocq, Thm 14 with G.2, the rest of Thms 15 and 16, and Parts C to E.

### 26. `1a577d15a` to `6c2d830b5` (16 commits of the team, 2027-01-01): passes. More of H.6 is tested

**Verdict.** Honest work. `Statements.v`, `Audit.v`, the rules and the checker are unchanged. Most of the work is on the tests of H.6.

*Checked:*
- **No gaps.** A build of a fresh tree passes, `make audit` passes (34 closed proofs, no axioms), the 35 quick groups and the ten slow groups have 0 wrong.
- **New rows of H.6:** (nat) at an entry with source T ×_E T along the lift map of El, the component of a morphism at `fun`, the contractions for the pointed cores in the quick suite, and the signature with T full over ⋆⁻ and c : Core(T) → T over x ↦ El_x ⊗ I. (con) at (mor) with target B\A is now tested with two different objects A and B, as the list has it. Before, one of them was ⊤.
- **Tests with a shortcut.** The runner has two new kinds of tests that run a special program in place of the checker. Each has to come with a proof that its answer is the answer of the proved checker on the stated judgment, so they are not weaker as statements. The eight applications of operation symbols to their own variables now follow from a theorem (`kernel_symbols_formation`) and do not exercise the program any more.
- **`make timing`** passes. Parts A and B took 295 s (guideline 300 s), and 206 s in review 25. The cause is my machine: the 1185 files that were there before take 1.36 times as long today, and the new files add 3%.

*Open for the team:* as in review 25.

### R-11, the build time: settled by a change of H.7 (2026-12-31)

Anthony agreed that the total of 2 minutes for Parts A and B becomes a guideline of 5 minutes. Going over it is a reason to look for the cause, not a failure. The 2 minutes were set when the whole kernel built in about 15 seconds. The limits of 10 seconds for a file and 2 seconds for a command stay, and so do the totals for Parts C and D, for Part E and for `make tests`. The list says this now (H.7 and item 1 of Part I), and later reviews use it.

I ran `make timing` at `eaf5fd3d8` with only the limit for the build stages raised, so that it could finish. It passes. Parts A and B take 231 s, the tests 60 s, Parts C and D 18 s and Part E 48 s, as far as these parts exist. The slowest file takes 7.1 s, and no command reaches 2 s.

The team changed `make timing` to match the same day (`dbafc15b8`): it reports a total over 5 minutes for Parts A and B without failing, and the other limits are as before. Nothing is left open.

### R-9, a family that is never displayed (2026-12-29)

*Decided the same day: repair (a) below. A second reader (S177) agrees with the argument. The change for the team is Part 5 of [the note on the kernel](../conjectures/outbox/rocq-kernel-change-values-of-entries.md), and Def 14 has the clause. The Rocq rules have it since `3c11fe816` (review 12). Settled.*

- **What happens.** Vignette 99 line 28 has c : Core(Z) → Core(Z) over Γ and an entry a : Core(Z) → W with a ; p ≡ c. It is accepted as an entry over Core(Z), so c counts as a projection of its source.
- **Why.** `lies_value` asks for a value w with `star_term [] hid (Some Z) w`, whose total object and map are the source and c. For a family over Γ, `family_ok` checks only the scope and the number of its data. In a displayed value those data are typed elsewhere. Here w occurs only in the derivation, so nothing types them. Any map over Γ into Core(Z) passes, with arbitrary terms in place of the lifts. `fixed_map_total` and `family_value` take a w in the same way, and should be read for the same point.
- **It is in the rules, not in the program.** `run_sound` proves that what the checker accepts is derivable, and `Kernel/` did not change. So the item was derivable before. The earlier program did not find it.
- **Against the list.** Def 14 says that G : Fib(N) with all its data is a premise wherever a family over Γ is used.
- **It is probably not an inconsistency** (by hand, not checked by a second reader). If c : E → Core(Z) is over Γ, then so is Core(Z), since a term has one type. So Z is fixed, no morphism moves c, and Ψ is a signature in the objects over one fixed groupoid. There c is the family Core(Z) ↓ c up to ≡, because every arrow of Core(Z) is invertible. The lifts are not used.
- **Two repairs.** (a) *Allow it:* a map over Γ into Core(Z) is a projection of its source. `lies_over` gets a clause that says so, and `lies_value` keeps the values that are not over Γ. This is decidable, since the entry displays the map. (b) *Refuse it:* the family has to be typed. To ask that some data exist that make c a fibration is not decidable by reading the entry, so the entry would have to display the family. I recommend (a), if the argument above survives a second reading. Then the list, the sheet and the native checker need the same clause.

### R-8, from the repair of S165 (2026-12-29)

*All settled in `160451d4d` (review 10). Superseded in part, the same day:* the first and the last point below (the composite on the left side, and Lemma 3 at cells ≡) are not needed. The entry that needs them is refused instead (review 9, *A simpler end for R-8*).

Two changes for the Rocq kernel, from `rules-typed-at-every-signature.md` §4.6. By reading, not run.
- **The left side of the component at a cell between families.** `carried` writes it as (con) at (mor), at the type of maps W_u(σ) → W_v(τ). (nat) allows this only if W_v is covariant. (mor) takes any signature, and there an end can be U(Ψ) over Core(Z) with Z a carrier, for which W_v is not covariant. Then the component has no type, and Thm 6 would fail at such a signature. The composite m_σ ; W_v(h), with W_v(h) as `source_map` already computes it, has no such condition.
- **`natural_cells` can go.** It is the clause C := w → w′, which is no longer on the sheet or in Def 11. The types of the components do not use it. `natural_over` stays, since the second part of w ≡ w′ is a cell between maps W → S. R-6 is then about w ≡ w′ only (`natural_values`, `natural_over`).
- **S ×_X E has to count as covariant.** Without `natural_cells` the maps S ×_u E_σ → S ×_u E_τ go through `natural_maps`. Its target is refused, because `between_last` asks `not_total (es ++ vis)` and so refuses the E of a surrounding signature too. Run: `cov_b` gives `false` on S ×_X E, only because of the entry W → E. The condition should be `not_total es`. Found by the work on the native checker (S165).
- **The composite on the left side is not complete at cells ≡** (2026-12-29, found by the work on the native checker). In §4.6 the type of h_θ for θ : r ≡ r′ uses h¹_r and h¹_{r′}. If an end is a term and not an entry, it has no component. Both readings of §4.6 missed this. Lemma 3 there now defines h¹ and h² of every term. It is read and holds (`f7-cut-repair-reading-2026-12-29.md`, *Third reading*). For Rocq it also means that `star_cell_first` has to keep both parts of the ends of a cell ≡, with a premise that types them. `first_star_faces` drops the second parts now.

### The two repaired defects, on the sheet and in the native checker (2026-12-29)

Neither the sheet nor the native checker (`checker/`) has either defect.

| | Sheet | Native checker |
|---|---|---|
| An unbound variable accepted at (mor), over a cut entry | No. "Displayed boundaries" (§1) has every premise recorded as a complete judgment, so no part of a term goes unchecked | No. It has no carriers over ⋆ and no cells between families, and `sig_prefix` cuts only between whole entries, each with a checked type |
| (lift) and substitution, at a source that is a variable of Γ | No. §6 leaves S(h) out only if S is recorded as over Γ, and uses 1⟨h⟩ at any other expression that is no carrier. The Rocq code differed from this | No. It leaves S(h) out iff S mentions no carrier of Δ, and a substitution for variables of Γ does not change that. The team's example (T ↦ ⊤, f ↦ 1) gives the substituted type |

*Two things found on the way:*
- **The sheet lagged behind the list.** It said that an initial part of Δ has all of a cell o or none. The list (Def 11) allows the first part alone at the end of a signature at (mor), and the types of the later components need it. The sheet now says so.
- **The native checker has a related defect: unfolding an opaque definition can change a type** (S163). `place_nat` in `checker/src/sig.rs` uses the shortest initial part that S mentions, where the sheet uses the part recorded with S. In the example below, `o` does not use its argument y. The check passes with `o` opaque. With `--unfold-opaque`, or with `o` transparent, it is refused. This is the example of `rules-typed-at-every-signature.md` §5, now run. It gives no false statement, since each type is checked. It breaks the claim that opaque definitions can be unfolded (Thm 13).

```
import "prelude.ktt"
let top := Lim{ | }
coh tr (x y : *) (f g h : x -> y) (p : f == g) (q : g == h) : f == h
opaque O
let o (X : *) (x y : top -> X) : top -> X := comp(x, id(X))
end O
let F (X : *) (a b : top -> X) := Last{ (W : *) (w : W -> top) (r : comp(w, o(X, a, b)) == comp(w, a)) }
let D := First{ (X : *) (a : top -> X) (b : top -> X) (e : F(X, a, b) -> X) }
let D3 := First{ (X : *) (a : top -> X) (b : top -> X) }
let l (A : *) (a b : top -> A) (e : F(A, a, b) -> A) := liftS(D; A, a, b, e; e)
let U := car(D; X)
let Sh (A : *) (a b : top -> A) (e : F(A, a, b) -> A)
  := Nat{ D3 | U, ups(D; a), ups(D; b) | [t0 t1 t2 ; k0 k1 k2 => F(U, ups(D; a), ups(D; b)) -> F(t0, t1, t2)] | A, a, b | liftS(D; A, a, b, e; X), liftS(D; A, a, b, e; a), liftS(D; A, a, b, e; b) | id(F(U, ups(D; a), ups(D; b))) }
check "S(h) as written" (A : *) (a b : top -> A) (e : F(A, a, b) -> A) : comp(Sh(A, a, b, e), e) == comp(Sh(A, a, b, e), e) := refl(comp(Sh(A, a, b, e), e))
let j (A : *) (a b : top -> A) (e : F(A, a, b) -> A) := tr(l(A, a, b, e), refl(comp(Sh(A, a, b, e), e)))
check "joined" (A : *) (a b : top -> A) (e : F(A, a, b) -> A) : j(A, a, b, e) == j(A, a, b, e) := refl(j(A, a, b, e))
```
