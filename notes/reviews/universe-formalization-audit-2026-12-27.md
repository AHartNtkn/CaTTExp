# Audit of the researchers' two Rocq branches

*2026-12-27, ledger S143. By "Check the researchers' universe formalization". The branches are `rocq/directed-universes` (head 9bf7111f, 88 commits) and `rocq/context-extensions` (head 3bae559f, 24 commits). The notes behind them are read in [directed-universe-answers-reading-2026-12-27.md](directed-universe-answers-reading-2026-12-27.md).*

**The branches were deleted on 2026-12-28**, with Anthony's agreement. Their last commits were `9bf7111ff6f79027d7a382e2f10072439a547697` (`rocq/directed-universes`) and `8a2d15c23813a20587010659e0e3d18b4a927861` (`rocq/context-extensions`). The second has four commits after the head audited here. By their text and file headers they are more of the same: whole families, constant positions and iterated paths in their own checker, with typing results only. They change nothing below. No open pull request or other branch contained either one. File names below refer to these commits. A git bundle of both is in the project files, `archive/researchers-rocq-branches.bundle`.

**Neither branch is merged, and none of their rules or signature forms is adopted.** This note says what they prove, so that nobody has to read them again to find out.

## 0. Verdict

- **Both are honest.** There are no admitted proofs, no axioms and no switched-off checks, and their status texts claim no more than the files prove (§1).
- **Neither proves anything about universes in the sense of S139.** They define checkers for new declarations and prove that the checkers are sound for *typing*: the table of declared constants stays well formed. No theorem says that a declared universe is first, that it classifies anything, or that the rules are sound in a model or canonical (§§2, 3).
- **`rocq/context-extensions` treats the universe as a special case, not as an instance.** Closure under formation is a clause of its own, and a sheet with this clause admits no induction (§3).
- **Both contain the planar defect that main repaired in S140**, because they branched before the repair (§1).
- **What can be reused** is proof work that mentions no universe: §6.

## 1. Build and assumptions

| | `rocq/directed-universes` | `rocq/context-extensions` |
|---|---|---|
| Build from scratch, Rocq 9.3.1 | succeeds, no errors | succeeds, no errors |
| Named results checked with `Print Assumptions` | 2,361, all closed under the global context | 1,105, all closed under the global context |
| `Admitted`, `Axiom`, `Parameter`, disabled guard or universe checks | none | none |

The second row covers the files that each branch adds or changes. The probes named below, `Probe.v` and `Probe2.v`, and the script for this row are in the project files under `universe-audit/`. Their status texts claim no more than the files prove.

**Both have the planar defect of S140.** The branches left main before the repair in `Core/PlanarTree.v`, so their kernels type f ∘ (g, 1) ≡ f ∘ (g, g). On `rocq/context-extensions` main's regression test `PlanarSubstValue.v` fails, as it should on a kernel with the defect. `rocq/directed-universes` has the same `PlanarTree.v`. The results named in §§2 and 3 say that the checker respects the typing rules, so on the branches they are about the defective kernel. Among the files that the branches add or change, only the relabelling of the planar test unfolds the defective reading, and its proof also holds for the repaired one (§5). What §6 says was checked against the repaired kernel.

## 2. `rocq/directed-universes`: literal mere closure

The rule is the literal one of `conjectures/outbox/directed-universe-mere-closure.md`. `Generate seed` appends closed constants K, its groupoid data, F, F → K, and the two membership witnesses of the seed. `Close` takes a closed diagram q : A → B, b : B → P, and a presentation of each generic fibre. It appends the two inverse data for Im_P R_F(q ; b) → P.

| Question | Answer |
|---|---|
| Do the premises match the note? | Yes. Each presentation has a comparison with the fibre and membership data at every external object slot. Temporary representatives are not provided for. |
| What is proved about the checker? | Sound and complete for a fuel-free specification (`UniverseProgramSpecification.v`), and later declarations preserve earlier typings. |
| Are there examples? | Generation at ⊤, a second universe seeded by the first, and closure at the terminal diagram. Circular and missing evidence is refused. |
| Is the completed family univalent, or is there a classifier? | Neither is there. No file defines the completion or U. |
| Do the closure consequences follow? | Partly. Membership moves along a path of family arrows, and one identity closure gives membership for the family itself, *given* a presentation of its second fibre. Descent along a cover is proved *given* the comparison triangle, whose construction is open. |
| What do their own texts list as open? | The comparison for reindexed presentations, detection of closed monic maps, dependent elimination, soundness, canonicity. |

## 3. `rocq/context-extensions`: first and last over a context

- **The constants do not depend on the clauses.** `Direct.generate` checks the sheet and then appends the same seven constants: names, their groupoid data, the family, and separation. Two sheets that pass give the same table (proved in a probe). The clauses decide only which later commands are accepted.
- **"First" is therefore a list of permitted commands** (introduction, comparison, induction into a part), each of which appends typed constants. The soundness theorems say that the stated premises were checked and that the table is well typed. That the commands together express a first property is not stated or proved.
- **Closure under formation is a clause of its own** (`inherit`), read by a syntactic traversal of a first or last expression (`presentation_slots`). A comparison out of a sheet with this clause has to forward it to the same clause of the target.
- **So there is no induction for the universe.** Comparison by ordinary proofs, and induction into a part, both refuse every sheet with an `inherit` clause, whatever evidence is given (proved in a probe). Tried: a universe compares with a second copy of itself, a sheet with a seed only compares into the universe, and the universe does not compare into that sheet.
- **No closed introduction by the comma clause exists.** So closure under totals is never exercised. Their README says so.
- **Two witness inputs are read in two ways.** `ExtensionWitness.v` makes a multimap of them, so the Gray tensor. `ExtensionUniform.v` and `ExtensionSplit.v` take the pullback over the grade object, so the product. See §2 of [universe-split-and-table-reading-2026-12-27.md](universe-split-and-table-reading-2026-12-27.md). Not repaired, since nothing of ours uses the mixed form.

**Size of what would have to be trusted.** Lines of definitions, without lemmas, proofs and comments, beyond the kernel: about 670 for §2 and about 1,170 for §3. The second figure leaves out the indexed and mixed forms. Both include about 100 lines that read the external slots of a formation.

## 4. The change to signatures

Both branches change `Core/Structures.v`: a recogniser for one signature, the pullback over a fixed base (`fixed_base_pullback`), and entries after the projection of a based signature (`first_suffix`). With them Im(a) of sheet §8 is an ordinary first structure, which is S138.

**Judged by standard 14: not adopted.** The recogniser is a special case of what the sheet says already. In §6 a source may be ∀Δ′ with carriers in its open places, "the condition is about the types of the entries", and the terms in Δ′ are any terms. In M ×_H M the carrier M occurs only as a target of a last Δ′. What stops it in Rocq is a restriction of the encoding: a parameter of Δ′ counts as open only if it is in no parameter's type, and M is in the type of p : M → H. The better form drops that restriction. "Move the formalization to Rocq" is building it under S138.

One change is needed in any form: S(h) is (nat) over a prefix with *every* entry that S mentions, and not only the carriers.

## 5. Two checks asked for by the readers

**The split construction, in sets: proved** (`rocq/Design/SplitFirstSets.v`, no axioms). For any numbers of sorts and operations, and any types of positions, (M, A(M)) has a morphism to every simultaneous algebra. It is unique on witnesses, M is closed under its operations, and it is the least part closed at every probe. The signatures have operations only, so cells between witnesses and higher structure are not covered. That (M, A(M)) is itself an algebra is not proved: its operations respect pointwise equality of arguments only with function extensionality.

**Replacing later constants by variables: false for the formal syntax.** Indices of structures are closed data. A constant h can stand inside one, as in the last signature (W; W → h), and an ambient variable cannot. The checker accepts this example and reads h as its external slot. The paper proof now renames constants to constants instead. The formal statement it needs is: *an injective renaming of declared constants, compatible with their types, preserves every ordinary judgment.*

**Proved on main's kernel** (`rocq/Core/RenameKernel.v`, no axioms; completed 2026-12-28). The source and target are the kernel with any rows for declared constants. The map of names has to preserve their equality test and send the row of a constant to the renamed row of its image. Then contexts, types, terms and substitutions are preserved, and indices are renamed along. All rows of the table in `Core/Kernel.v` are covered: coherence with the planar test, multimaps, first and last structures, descent, shapes, products and cone lists. This is the lemma that the paper proof needs, also for signatures that contain constants. Rules with tables of their own, such as (img) and (fill), are not covered, and a rule that joins the table needs its own renaming lemma. For those the paper argument stands, unformalized. Renaming back gives the original (`relabel_comp`, `relabel_id` in `Relabel.v`). The proofs generalize those on `rocq/directed-universes`, which cover only the inclusion of the kernel without declared names.

## 6. What can be reused

Of the files that `rocq/directed-universes` adds, 140 mention no universe, no relative image and no declared structure (about 15,000 lines). I copied them onto main as it is after the repair of S140. **All 140 compile there**, so none depends on the defect or on their changes to signatures. 137 needed no change. In `BinaryProductGroupoid.v` and `MonicGroupoid.v` one name has to be qualified, because main now defines another `ucell`. `MixedSquareMark.v` needs one lemma that the branch adds to `SameArrow.v` (`arrow_inverse_at`).

| Topic | Files | Named results |
|---|---|---|
| Commas and pullbacks: composition, fusion, comparison of cones, a comma over a groupoid as a pullback | 53 | 234 |
| Tensors, multimaps and residuals: functoriality, projections, deletion of an input | 32 | 91 |
| Evaluation of sections and dependent products | 23 | 37 |
| Paths, transport and loops | 16 | 34 |
| Groupoids: retracts, products and pullbacks of groupoids have groupoid data | 9 | 44 |
| Monic maps: composition, cancellation, sections | 7 | 32 |

Nothing from this table is merged. A lemma goes to main when a result we want uses it, with an independent review.

## 7. Open items

| Item | Owner |
|---|---|
| The reusable proofs of §6 | Closed 2026-12-28: no wanted result uses one now. If one does later, the proofs are at the commits above |
| Sources with carriers in map parameters, and Im | S138, "Move the formalization to Rocq" |
| Whether a universe rule should exist, and which | S139, "Design a universe of ω-categories" |
