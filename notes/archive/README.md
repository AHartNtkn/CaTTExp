# Archive of notes we don't use

These notes are kept as a record. Nothing in the spec, in a proof we rely on, in the checkers, in the Rocq port or in an open ledger row needs them. Each line says what replaced the note or why it is not used. The live notes, and the rule for archiving, are in [`../README.md`](../README.md).

The text of an archived note is not maintained: it describes the design at the time of writing, and it may name files by their old paths. The folder layout is the same as in `notes/`.

## Notes

- [dcoh-non-ord.md](dcoh-non-ord.md): Lax functors into non-`ord` targets of uniform L. In the two-tier kernel every object is `ord`, and spec §9.8's support criterion is exact.
- [design-ambiguity-map.md](design-ambiguity-map.md): Snapshot of open design questions on 2026-12-14. Replaced by `open-issues.md`.
- [design-preference-audit.md](design-preference-audit.md): Audit of the 2026-12-14 spec against Anthony's stated preferences; its rows S38–S45 are done. The preferences themselves are in `stated-preferences.md`.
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
