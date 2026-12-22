# Marked-gluing response: corrections and readings (2026-12-22)

These are project notes on the response files `homotopy-canonicity-marked-gluing-{analysis,presentation,relative,descent}-2026-12-22.md`, to the prompt `homotopy-canonicity-marked-gluing-prompt-2026-12-22.md` and its correction file `homotopy-canonicity-marked-gluing-correction-2026-12-22.md`.

**Checks.**
- Parts I–II passed with no gap (`../../reviews/marked-gluing-parts-1-2-check-2026-12-22.md`, PR 1579). They are relative to unit-condition r4/r5. Two simplifications are recorded there: a single ℤ-graded algebra in place of the string assembly in I §3, and the semantic half of I §5 is formal.
- The analysis and Part III passed with no gap at argument level for formers 1–8 under the corrected rules (`../../reviews/marked-gluing-response-analysis-check-2026-12-22.md`, PR 1583).

**Readings under which the response holds** (from the second check):
- (R1) Part III holds only if the family's cell over a marked index cell of dimension ≥ 2 is the distinguished one. The response never says this for families of fibrations. In the kernel this is the Desc^μ repair (K_α inv at d = 2, and inv comparisons at every marked entry in higher dimensions), **settled 2026-12-22 in spec §9.2 (PR 1605)**.
- (R4′) In former 5, the family's cell over **any** index cell of dimension ≥ 2, marked or not, is pseudo-natural in the fibre (its naturality cells at vertical cells of E_x are inv). The correction file allows any cell there, and that rule is unsound: it proves ∅ ≃ ⊤ (`../../reviews/desc-lax-index-cell-check-2026-12-22.md`). Part III's proof uses the right data, by straightening to a cartesian-enriched classifier, so the response holds for the theory with (R4′) and not for the prompt as worded. Kernel rule: owner "Settle the kernel mark judgment".
- (R2) The structure maps in former 4 include precomposition with maps of fixed objects.
- (R3) Compatibility with lifts is meant in every dimension. This is recorded in the correction file.

**Other points.**
- Full: the displayed objects are transported along D-paths, not only the test, and the base test is part of the Full object (review §1.2).
- The single-carrier encoding (analysis §5) holds but is not needed, because the kernel has several sorts.
- The β_σ match (§6) is the replacement proof of `kernel-soundness.md` §36.2 in normalised coordinates.
- Restricting to prescribed ends needs the corrected target condition.
- Spec §3.7 is corrected: (INV-clock) needs coinductive completeness. The response's relative localisation handles it.

**Second reading of the Reedy rectification (§5.3) and ν's coherence (§6): done** (`../../reviews/marked-gluing-rectification-and-nu-coherence-2026-12-22.md`, PR 1595). Both hold. The rectification needs a repair: strictness only on end faces, with a chosen path to the constant diagram, compatible with faces (Lemma C there), because at a coherence head the pulled-back lift lies over a different term. ν is coherent for composites of any length by a section argument. That argument had a gap (a simplicial identity fails for the chosen faces); it is repaired in `../../reviews/marked-gluing-nu-coherence-second-reading-2026-12-22.md` §2, without Harpaz's theorem. The same review confirms the rectification, and Campion's Theorem 3.14 for Part II.

**Not covered, for the kernel** (`kernel-soundness.md` §37.2, §38). The owner is "Prove the whole kernel sound" unless stated otherwise:
- nested sources (PAR);
- based sorts;
- Sub as a target;
- marks other than inv;
- the slot-head (HR) clause (owner S40, extension planned as slot-coherence §2.5);
- the Desc^μ repair (owner "Settle the kernel mark judgment").
