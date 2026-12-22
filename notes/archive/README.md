# Archive of notes we don't use

These notes are kept as a record. Nothing in the spec, in a proof we rely on, in the checkers, in the Rocq port or in an open ledger row needs them. Each line says what replaced the note or why it is not used. The live notes, and the rule for archiving, are in [`../README.md`](../README.md).

The text of an archived note is not maintained: it describes the design at the time of writing, and it may name files by their old paths. The folder layout is the same as in `notes/`.

## Notes

- [dcoh-non-ord.md](dcoh-non-ord.md): Lax functors into non-`ord` targets of uniform L. In the two-tier kernel every object is `ord`, and spec §9.8's support criterion is exact.
- [design-ambiguity-map.md](design-ambiguity-map.md): Snapshot of open design questions on 2026-12-14. Replaced by `open-issues.md`.
- [design-preference-audit.md](design-preference-audit.md): Audit of the 2026-12-14 spec against Anthony's stated preferences; its rows S38–S45 are done. The preferences themselves are in `stated-preferences.md`.
- [port-comparison.md](port-comparison.md): Agda, Rocq and Lean compared on one slice. Rocq was chosen; the port's scope is in `port-scope.md`.
- [simplification-blockers.md](simplification-blockers.md): Snapshot of 2026-12-15. The blockers were settled or have ledger rows; §3 is corrected by `no-go-reexamined.md`.
- [uniform-l-alternative.md](uniform-l-alternative.md): The spec text of uniform L, the studied alternative kernel, as it stood on 2026-12-16. Why it is not the kernel: `kernel-uniform-vs-two-tier.md`.
- [uniform-l-ord-closure.md](uniform-l-ord-closure.md): `ord` under object formers, about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.
- [uniform-checker.md](uniform-checker.md): The Agda checker for uniform L (`src/CaTTExp/Uniform/`), about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.
- [ord-recovers-two-tier.md](ord-recovers-two-tier.md): The `ord` mark that recovers two-tier L from uniform L. The kernel is now two-tier directly; the one statement still needed is Proposition 1 of `kernel-uniform-vs-two-tier.md`.
- [split-marks-review.md](split-marks-review.md): Whether `lsplit` and `rsplit` belong in the kernel. Split marks are marks of uniform L and are not in the two-tier kernel.
- [split-kernel-form.md](split-kernel-form.md): The kernel form of the `split` mark. Split marks are marks of uniform L and are not in the two-tier kernel.
- [joining-completion.md](joining-completion.md): Joining completions for interchange inside objects (`src/CaTTExp/Join/`), about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.
- [surface-mockups.md](surface-mockups.md): Mockups that compared candidate surface syntaxes. The questions are settled in `surface-decisions.md`.
- [gray-enrichment-agda.md](gray-enrichment-agda.md): Agda plan for trivialized algebras of V (ledger E15, closed), about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.
- [gray-tensor-agda.md](gray-tensor-agda.md): Agda plan for the Gray tensor of strict ω-categories (ledger E16, closed). Built in `src/CaTTExp/Strict/GrayTensor/`; its only consumer was the uniform-L item E15.
- [steiner-nu-freeness.md](steiner-nu-freeness.md): Plan for Steiner's freeness theorem in Agda (ledger A5, closed). The result is in `src/CaTTExp/Strict/`.

## Sections taken out of live notes

Each file here has the same name as a live note, and holds the sections of it that we don't use, with their old numbers. The live note keeps the rest.

- [closed-structure.md](closed-structure.md): coherence for biclosed monoidal categories and units (Parts A, B), Mimram's criteria (C), dualities of uniform L (D.4), and the steps towards a pasting-type criterion (F.1 to F.6). Chapter 8 uses the rules of F.7.4.
- [design-decisions.md](design-decisions.md): the decisions that only concern uniform L: its side-condition theory (§1), its coherence values (§5), how it decides `inv` (§6), and its split marks (§11, §12).
- [invertibility-markings.md](invertibility-markings.md): two attempts at uniform L (§1.5, §7).
- [object-marks.md](object-marks.md): the marks `iord`, `ord` and `split` of uniform L (§8.2 to §8.4, §9, §10).
- [pseudo-vs-gray.md](pseudo-vs-gray.md): how early disagreements between notes were settled (R1 to R10), the old work plan (§7.1), and answered questions (§8).
- [uniform-marks.md](uniform-marks.md): the mark system for uniform L (§0 to §5, §7, §8, §9.1 to §9.4).
- [vestigial-review.md](vestigial-review.md): the inventory of the uniform kernel (§2), candidates that are now closed or in the ledger (§4, §6), and the parts about uniform L (§7.3 to §7.5, §8.3, §8.4).

## Researcher answers and problem statements

What each question asked and what the answer showed is in `conjectures/README.md`, in the same table format as the live one.

- Partial round. Replaced by r8 (canonical Gray terms for every finite family) and r10 (computable comparisons).
  - `conjectures/answered/canonical-gray-terms-r2-2026-11-19.md`
  - `conjectures/answered/canonical-gray-terms-r5-2026-11-19.md`
  - `conjectures/answered/canonical-gray-terms-r6-2026-11-20.md`
  - `conjectures/answered/canonical-gray-terms-r7-2026-11-20.md`
- Mimram's Dir and Rev criteria. Chapter 8 uses the Gray biclosed rules instead (`closed-structure.md` F.7.4).
  - `conjectures/answered/cartesian-closed-higher-coherence-2026-11-18.md`
  - `conjectures/answered/dir-relative-coherence-2026-11-18.md`
  - `conjectures/answered/dir-relative-coherence-r2-2026-11-18.md`
- Partial rounds on the comparison of CaTT models with (∞,ω)-categories. Settled by `catt-models-unit-condition-r4` and `-r5`.
  - `conjectures/answered/catt-models-in-infinity-omega-2026-11-18.md`
  - `conjectures/answered/catt-models-in-infinity-omega-r2-2026-11-18.md`
  - `conjectures/answered/catt-models-in-infinity-omega-r3-2026-11-18.md`
  - `conjectures/answered/catt-models-in-infinity-omega-r4-2026-11-18.md`
  - `conjectures/answered/catt-models-in-infinity-omega-r5-2026-11-18.md`
  - `conjectures/answered/catt-models-in-infinity-omega-r6-2026-11-18.md`
- Partial round. Settled by r4 and r5.
  - `conjectures/answered/catt-models-unit-condition-r2-2026-11-19.md`
  - `conjectures/answered/catt-models-unit-condition-r3-2026-11-19.md`
- `conjectures/answered/catt-models-unit-condition-r6-2026-11-20.md`: Refinements of r5 (presentability, properness). No rule or proof uses them.
- Low-dimensional cases of relative coherence. Covered in every dimension by `relative-coherence-all-dimensions-r9`.
  - `conjectures/answered/cone-over-coherences-r2-2026-11-18.md`
  - `conjectures/answered/cone-over-coherences-r3-2026-11-18.md`
  - `conjectures/answered/cone-over-coherences-r5-2026-11-18.md`
  - `conjectures/answered/gray-contexts-r3-2026-11-18.md`
  - `conjectures/answered/gray-contexts-r4-2026-11-18.md`
  - `conjectures/answered/gray-contexts-r7-2026-11-18.md`
  - `conjectures/answered/gray-contexts-r8-2026-11-18.md`
  - `conjectures/answered/gray-contexts-round2-2026-11-18.md`
  - `conjectures/answered/naturality-arbitrary-depth-2026-11-18.md`
  - `conjectures/answered/naturality-arbitrary-depth-r3-2026-11-18.md`
  - `conjectures/answered/naturality-arbitrary-depth-r4-2026-11-18.md`
  - `conjectures/answered/naturality-arbitrary-depth-r7-2026-11-18.md`
  - `conjectures/answered/naturality-arbitrary-depth-r8-2026-11-18.md`
- Crans's presentation of the Gray tensor (ledger E16, closed). No consumer.
  - `conjectures/answered/crans-presentation-gray-analysis-2026-12-22.md`
  - `conjectures/answered/crans-presentation-gray-check-2026-12-22.py`
  - `conjectures/answered/crans-presentation-gray-prompt-2026-12-22.md`
- Uniform L: directed interchange inside objects is not in the two-tier kernel.
  - `conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md`
  - `conjectures/answered/directed-interchange-closed-form-above-four-2026-11-23.md`
  - `conjectures/answered/directed-interchange-every-level-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r3-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r5-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r6-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r7-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-r8-2026-11-18.md`
  - `conjectures/answered/directed-interchange-every-level-round2-2026-11-18.md`
  - `conjectures/answered/forced-inhabitation-2026-11-27.md`
  - `conjectures/answered/forced-lift-generation-2026-11-25.md`
  - `conjectures/answered/free-model-invertibility-2026-11-27.md`
  - `conjectures/answered/free-model-invertibility-r3-2026-12-14.md`
  - `conjectures/answered/free-model-invertibility-r4-2026-12-14.md`
  - `conjectures/answered/free-model-invertibility-r5-2026-12-14.md`
  - `conjectures/answered/invertibility-in-directed-interchange-r2-2026-11-25.md`
  - `conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md`
  - `conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md`
  - `conjectures/answered/lax-interchange-every-dimension-r2-2026-11-19.md`
  - `conjectures/answered/lax-interchange-every-dimension-r3-2026-11-19.md`
  - `conjectures/answered/lax-interchange-every-dimension-r4-2026-11-19.md`
  - `conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md`
  - `conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md`
  - `conjectures/answered/lax-interchange-every-dimension-r7-2026-11-20.md`
  - `conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`
  - `conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md`
  - `conjectures/answered/uniform-primitive-generation-2026-11-27.md`
  - `conjectures/strict-lax-interchange-at-every-level.md`
- Fibration tests over particular bases. Finite presentations over every finite base come from `fibration-presentations-characterization-r4` (Proposition W).
  - `conjectures/answered/finite-fibration-test-higher-base-r2-2026-11-18.md`
  - `conjectures/answered/finite-fibration-test-higher-base-r3-2026-11-18.md`
  - `conjectures/answered/finite-fibration-test-higher-base-r4-2026-11-18.md`
  - `conjectures/answered/finite-fibration-test-higher-base-r5-2026-11-18.md`
  - `conjectures/answered/finite-fibration-test-higher-base-r6-2026-11-18.md`
- Round on the directed criterion for pasting types. Replaced by `gray-biclosed-coherence-r3`, the source of chapter 8's rules.
  - `conjectures/answered/gray-biclosed-coherence-r2-2026-11-19.md`
  - `conjectures/answered/gray-closed-scheduling-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r2-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r3-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r4-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r5-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r6-2026-11-18.md`
  - `conjectures/answered/gray-closed-scheduling-r7-2026-11-18.md`
  - `conjectures/answered/gray-pasting-types-2026-11-18.md`
- Partial round. Replaced by r5, with r4 as its input.
  - `conjectures/answered/gray-catt-invertible-mixed-cells-2026-12-14.md`
  - `conjectures/answered/gray-catt-invertible-mixed-cells-r2-2026-12-14.md`
  - `conjectures/answered/gray-catt-invertible-mixed-cells-r3-2026-12-14.md`
- Which polygraphs are homotopical. No rule tests this any more (`design-decisions.md` §2).
  - `conjectures/answered/higher-bubble-obstruction-2026-11-19.md`
  - `conjectures/answered/higher-bubbles-relative-coherence-2026-11-19.md`
  - `conjectures/answered/homotopy-polygraphs-r3-2026-11-20.md`
  - `conjectures/answered/homotopy-polygraphs-r4-2026-11-20.md`
  - `conjectures/answered/homotopy-polygraphs-r6-2026-11-20.md`
  - `conjectures/answered/homotopy-polygraphs-r7-2026-11-20.md`
  - `conjectures/answered/homotopy-polygraphs-r8-2026-11-20.md`
- Readings of the `split` mark, which belongs to uniform L and is not in the kernel.
  - `conjectures/answered/inner-split-family-2026-12-14.md`
  - `conjectures/answered/local-marks-lax-limits-2026-12-14.md`
  - `conjectures/answered/observed-split-limits-2026-12-14.md`
  - `conjectures/answered/split-objects-lax-limits-2026-12-14.md`
  - `conjectures/answered/split-ord-lax-limits-all-shapes-2026-12-14.md`
- Answered degenerately, because the prompt's descent clause was unsound. Replaced by the r5 prompt in `../outbox/`; why the clause fails: `../../reviews/desc-lax-index-cell-check-2026-12-22.md`.
  - `conjectures/answered/invertibility-cores-definability-r4-analysis-2026-12-22.md`
  - `conjectures/answered/invertibility-cores-definability-r4-check-2026-12-22.py`
  - `conjectures/answered/invertibility-cores-definability-r4-prompt-2026-12-22.md`
- Partial round. Replaced by r9 (relative coherence in every dimension, with a search-free construction).
  - `conjectures/answered/relative-coherence-all-dimensions-r2-2026-11-19.md`
  - `conjectures/answered/relative-coherence-all-dimensions-r3-2026-11-19.md`
  - `conjectures/answered/relative-coherence-all-dimensions-r4-2026-11-19.md`
  - `conjectures/answered/relative-coherence-all-dimensions-r5-2026-11-19.md`
  - `conjectures/answered/relative-coherence-all-dimensions-r8-2026-11-20.md`
- `conjectures/answered/steiner-nu-freeness-2026-11-18.md`: Route for Steiner's freeness theorem (ledger A5, closed). The result is in Agda.
- `conjectures/canonical-gray-terms.md`: Problem statement, answered by `answered/canonical-gray-terms-r8` and `-r10`.
- `conjectures/cartesian-closed-higher-coherence.md`: Problem statement, answered; chapter 8 does not use the Dir and Rev criteria.
- `conjectures/cone-over-coherences.md`: Problem statement, answered: cones exist over every context by relative coherence (`specified-cones.md` §9).
- `conjectures/fibration-test-nonsuspension.md`: Working note on fibration tests over particular bases. Replaced by Proposition W (`design-decisions.md` §2.5).
- `conjectures/finite-fibration-test.md`: Problem statement. Replaced by Proposition W (`design-decisions.md` §2.5).
- `conjectures/lax-functor-refinement.md`: Problem statement; false as stated. The answer, which the rule uses, is `answered/lax-functor-refinement-2026-11-18.md`.
- `conjectures/planar-pasting-types.md`: Problem statement for pasting types PL1 and PL-ω. Chapter 8 uses the Gray biclosed rules instead (`closed-structure.md` F.7.4).
- `conjectures/support-pasting-prompt-withdrawn.md`: Prompt withdrawn before sending; the lemma was proved in house (`support-pasting.md`).

## Prompts never sent

- `conjectures/retired/README.md`: The reason each prompt was retired.
- `conjectures/retired/canonical-gray-terms-r11.md`: Never sent. Its first two questions went into relative-coherence r10; the third is not used, because functoriality up to comparison is enough.
- `conjectures/retired/catt-models-in-infinity-omega-r7.md`: Never sent. Replaced by the general prompt answered as `catt-models-unit-condition`.
- `conjectures/retired/catt-models-unit-condition-r7.md`: Never sent. The semantics the design needs is settled by r4 and r5; the rest changes no rule.
- `conjectures/retired/cone-over-coherences-r6.md`: Never sent. Replaced by the general prompt answered as `relative-coherence-all-dimensions`.
- `conjectures/retired/directed-interchange-every-level-r9.md`: Never sent. Uniform L; replaced by `lax-interchange-construction-or-impossibility`.
- `conjectures/retired/fibration-presentations-characterization-r5.md`: Never sent. Optimizations no rule needs; Proposition W (`design-decisions.md` §2.5) is enough.
- `conjectures/retired/full-subobjects-as-lax-limits.md`: Never sent. Proved in house (`full-subobjects.md` §1).
- `conjectures/retired/generic-cell-characterization-of-truncation.md`: Never sent. Q1 and Q2 proved in house (`grpd-locality.md` §9.3′); Q3 changes no rule.
- `conjectures/retired/gray-catt-relative-coherence.md`: Never sent. Answered by relative-coherence r9 Response 1 (`lax-sc-completeness.md` §3.3).
- `conjectures/retired/gray-closed-scheduling-r8.md`: Never sent. Replaced by the general prompt answered as `gray-biclosed-coherence`.
- `conjectures/retired/gray-cylinder-naturality.md`: Never sent. No rule or proof uses the answer (ledger C3).
- `conjectures/retired/homotopy-polygraphs-r9.md`: Never sent. No rule tests homotopicality any more (`design-decisions.md` §2).
- `conjectures/retired/icatt-rec-admissibility.md`: Never sent. Answered in house (`icatt-rec-admissibility.md`).
- `conjectures/retired/invertibility-cores-definability-r4-correction.md`: Never sent. Replaced by the round-5 prompt in `conjectures/outbox/`.
- `conjectures/retired/large-limits-of-model-forgetful-functors.md`: Never sent. No rule needs a side condition wider than the current one (ledger S52(a)).
- `conjectures/retired/nerve-day-gray.md`: Never sent. No rule or proof uses the answer (ledger C5b′).
- `conjectures/retired/reversible-cylinder-extension.md`: Never sent. Follows from published results (`reviews/reversible-cylinder-extension-2026-12-22.md`).
- `conjectures/retired/sd-cocartesian.md`: Never sent. Proved in house (`relative-coherence.md` §7.15).
- `conjectures/retired/semistrict-surface-gray-kernel-r3.md`: Never sent. About a reading of unequal-height exchange that the project does not use.
- `conjectures/retired/semistrict-surface-whisker-distribution.md`: Never sent. Answered in house (`reviews/whisker-distribution-wide-2026-12-22.md`).
- `conjectures/retired/surface-equality-uniform-kernel.md`: Never sent. The surface inserts coherences and has no definitional strictness (`surface-conservativity.md` §5.5).
- Never sent. Uniform L; moot over the two-tier kernel.
  - `conjectures/retired/uniform-inhabitation-loop-free-contexts.md`
  - `conjectures/retired/weak-models-directed-interchange-every-level.md`

## Reviews

- `reviews/closed-structure-F5-2026-11-18.md`: Check of `closed-structure.md` F.5, which is archived.
- Test of the round-4 cores prompt. Its fixes are in the round-5 prompt.
  - `reviews/invertibility-cores-r4-correction-check-2026-12-22.md`
  - `reviews/invertibility-cores-r4-correction-full-test-2026-12-22.md`
  - `reviews/invertibility-cores-r4-correction-second-test-2026-12-22.md`
  - `reviews/invertibility-cores-r4-prompt-2026-12-22.md`
- `reviews/ledger-audit-check-2026-12-22.md`: Check of the 2026-12-22 ledger audit. Its corrections are in `open-issues.md`.
- `reviews/marked-gluing-prompt-collapse-test-2026-12-22.md`: Test of a prompt that has been answered; its fixes are recorded with the answer.
- `reviews/relative-groupoid-datum-prompt-check-2026-12-22.md`: Test of a prompt that has been answered; the answer is checked in `relative-groupoid-datum-response-2026-12-22.md`.
- `reviews/semistrict-surface-heads-r5-second-collapse-test-2026-12-22.md`: Test of the round-5 heads prompt, which has been answered.
