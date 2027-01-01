# CaTTExp in Rocq

`Kernel/` is the kernel of [spec/kernel-summary.md](../spec/kernel-summary.md) §§1–10, called the sheet below, and the only kernel here. It was written from the sheet on 2026-12-28 and replaces three earlier ones. A comparison with the sheet, rule by rule, is in [rocq-kernel-against-sheet.md](../notes/rocq-kernel-against-sheet.md). What remains to be proved is listed in [complete-rocq-formalization.md](../notes/conjectures/outbox/complete-rocq-formalization.md).

The [formalization index](Formalization.md) maps the numbered definitions and theorems to declarations and records open obligations.

## Build

The project pins Rocq 9.3.1 and its standard library 9.2.0 in `cattexp.opam`. In a container without Rocq, `sh rocq/setup.sh` installs them, and `. rocq/env.sh` puts them on `PATH`.

```sh
cd rocq
make -j4         # the default build
make -j4 tests   # Rocq regressions and the extracted checker suite
make -j4 tests-verified  # the full shared test corpus inside Rocq
make -j4 audit   # theorem types, assumptions and independent library checking
make -j4 timing  # clean stage builds, file and command timings, fast tests
Tests/run.sh slow
Tests/run.sh verified group 0
Tests/run.sh verified slow group 4
```

`Statements.v` records Thm 1 (renaming and weakening), Thm 2 (finite substitution laws), Thm 3 (substitution for the seven listed judgments), presupposition for typed terms, displayed judgment parts and literal occurrences (Thm 4), Thm 5 (uniqueness of types), the result types of all term rules and the six items of Thm 6 for the current kernel, Thm 7 (contraction in a formed context), diagram extension and substitution on every row of recursive values (Thm 8), term values in compact survivor coordinates (Thm 9), named coherence cases and refusal of the reverse interchanger (Thm 10), the raw kernel SC decision and its geometric interpretation for formed operation-free types (Thm 11), checking, type inference and the standalone judgment decisions (Thm 12), Thm 13 (elimination of opaque definitions and conservativity), the combined metatheory of the current kernel (`Thm14_current`), and the groupoid clause of Thm 25 at After for both variances. The [display traversal](Formalization.md#presupposition-for-displayed-parts) distinguishes typed premises from standalone shape checks. The [binary product comparison](Formalization.md#binary-product-equations) addresses G.2.10. The audit checks each proof against its stated type and requires it to have no global assumptions. It runs `rocq check` on the compiled library and audit module and requires all kernel checks to remain enabled. Parts A, B and E and the audit module must have no axioms. Parts C and D may use only the standard-library axioms listed in H.2.

The default build runs the following targets in order. You can also run any one with `make -j4`. Its dependencies are built as needed.

| Target | Modules |
| --- | --- |
| `parts-ab` | Kernel, Checker, Facts, FreeStructure and Statements |
| `parts-cd` | Soundness and future Canonicity modules |
| `part-e` | Derived results, starting with fibrations over groupoids |

`_RocqProject` lists every library file. `build_stages.py` checks that earlier stages do not depend on later ones. The fast tests depend on Parts A and B. The audit covers the full library.

The extracted fast suite includes the complete Def 19 terminal-family tensor
fixture. Its test constructs the exact carrier judgment under two checked
opaque definitions. Rocq proves the test's result agrees with the ordinary
checker on that judgment, including fallback. The runner delays the large fixture values
until it selects the appended group. To run it on its own, use
`Tests/run.sh group 34` or `Tests/run.sh verified group 34`. Both default suites include this case. The Rocq runner checks its premises in separate VM reductions and combines the results into a proof of the public group verdict.

Run `make timing` on four cores without competing builds. It verifies the pinned versions, builds in a fresh directory with four jobs, and runs the fast tests. Parts A and B have a five-minute guideline. An aggregate overrun is advisory. Parts C and D together, Part E, and the fast tests each have a 120-second limit. Each library file has 10 seconds and each command has 2 seconds. The check fails for missing timing data or a command reported at the limit where measurement precision cannot rule out an overrun. The independent proof audit and extended suite are separate.

`make tests` checks the result types of both components of `(img)` and `(fill)`. The same four checks are group 0 in `Tests/run.sh slow`. The default suite also checks the image object and the application of each of the eight operation symbols to the variables of its arity.

The extracted runner for the ordinary and slow groups in `Tests/TestCorpus.v` agrees with the public Theorem 12 procedures. It reuses checked premises when testing formation of the ambient context and inferred type. `make tests` runs the ordinary groups using OCaml extracted from Rocq. With `make -j4 tests`, Make schedules test proofs by their Rocq dependencies. The extracted checker runs up to four ordinary groups concurrently and prints their results in corpus order. Slow groups run sequentially. `make tests-verified` checks both sets inside Rocq. It computes the fast branch and proves that each definitive verdict agrees with the public checker. A separate test forces the ranked fallback by setting the fast depth to zero. Slow groups 0 and 3 use separate VM reductions for their actual cases. Slow group 1 checks eight parts of its shared test list, evaluating the prepared premises of its contractions and the original stage checks on its other cases. Slow groups 4–7 evaluate the prepared premises for each original contraction, then prove the stage verdicts of all its fixture cases. These checks prove the same public group mismatch statements in the individual and full-suite commands. The full run inside Rocq and the Part H timing limits remain open.

**Before merging a pull request that touches `rocq/`**, run `./premerge.sh` with the branch checked out and committed. It merges current `main` into the branch, runs `check_project.py`, builds, and pushes the branch only if the build passes. If a file of `Kernel/` or `Checker/` has changed, run `Tests/run.sh` too.

## The kernel

There is one syntax, with de Bruijn indices, and one table of rules. A context, an argument list and a signature are lists with the last entry first.

| File | What it defines | Sheet |
|---|---|---|
| `Syntax.v` | types, terms, telescopes, signatures and their entries, terms of ⋆; renaming and substitution | §1 |
| `Equal.v` | syntactic equality as a program | |
| `Named.v` | the terms that the rules name: identities, \|c\|, composites and whiskerings in every gap, cells at the free arrow, mv | §§2, 4–6 |
| `Coherence.v` | pasting contexts and planar trees, contraction, the free structure, and the side condition SC as a statement | §§2, 4, 5 |
| `Limits.v` | signatures written with names, pullbacks, commas, Inv, χ, Fib(X) for each variance and side | §7 |
| `Morphisms.v` | sources with their records, S(h), the components of a morphism, 1_σ | §6 |
| `Cones.v`, `SelfPull.v` | the identity morphism at El: the base change of a family along the identity is the family | §6 |
| `Structures.v` | transport of a family along a cell, the context of a signature, the type of each component | §§6, 8 |
| `Core.v` | ⊤, residuals, tensor, A × B, N ↓ X, Core(Y) | §§6, 8 |
| `Places.v` | "Δ is first", "Δ is last", covariant expressions, the two forms of terms of ⋆, the condition on C at (mor) | §§6, 8 |
| `Operations.v` | the types of (prod), (img) and (fill), with Img, Q, Cube, S, Lifts, Im | §§6, 8, 10 |
| `Rules.v` | the judgments, the side conditions, the table, derivability, opaque definitions | §§1–10 |
| `Notions.v` | defined notions that no rule mentions: instances, `grpd_k`, `trunc n`, pseudo cells, \|W\|, maps of fibrations | §§6–9 |

`rule_tm Σ Γ t` in `Rules.v` computes the premises and type of the term t. The equivalence `rule_tm_iff` relates this computation to `term_row_holds`. A term has one rule and at most one type (`Facts/UniqueTypes.v`). `derivable` is the least relation closed under the table. Side conditions have their own premises. The (eqv) row checks the displayed directed input type. `Facts/InverseFormation.v` proves formation for both (eqv) and (eqv°). The comparison uses `Facts/ObjectArrowTyping.v` for objects and `Facts/HigherArrowTyping.v` for multimaps and higher cells.

`Checker/` implements the tests’ side-condition checks and runs the table with bounded fuel. No file of `Kernel/` uses it. `Facts/RunSound.v` proves that successful Rocq checks yield derivations in this kernel. For a checked registry, `Facts/KernelDecidable.v` supplies a total Boolean decision procedure for every kernel judgment and an inference function returning the unique type when one exists. The two functions compute their own bounds. See the [formalization index](Formalization.md) for the scope of the proof.

`Tests/` runs the checker as an OCaml program. The tests cover every former, all kinds of entries of signatures, the components of the identity morphism and of the lift for each of a list of signatures, and side conditions that must fail. `Tests/replay.ml` calls the public Theorem 12 checker directly for items exported by the native checker. See “The second check” in [checker/README.md](../checker/README.md). Each test compares a checker verdict with its expected outcome. The proof of Theorem 6 covers every permitted signature independently of these tests.

## Other files

- `FreeStructure/DirectedComplex.v` and `FreeStructure/Nu.v` construct directed complexes, ordered tensors and ν. `GlobeComplex.v` and `PlanarPieces.v` use the kernel’s globes and planar trees. The geometric SC decision compares recursive values in these pieces. See [the typed comparison](Formalization.md#typed-comparison-with-pieces).
- `Facts/` contains the substitution laws, the relation between relative arguments and substitutions, support of coherence values after contraction, and uniqueness of types.
- `Derived/` contains the χ inverse comparisons at identity lifts and the explicit fibration fields for maps into groupoids.
- `Soundness/Shapes.v` defines the indexing category for Part C.1. A map keeps coordinates of each kind in order and can insert fixed ends. It factors uniquely as a projection followed by an end face. The semantic model and interpretation remain open.
- `Soundness/ShapeSections.v` proves the degree induction for strict sections in Part C.5 (S1). Given degeneracy roots, matching lifts and a prescription whose domain is decidable on nondegenerate data, the section commutes with every shape map and preserves the prescribed values. See [strict sections on diagram shapes](Formalization.md#strict-sections-on-diagram-shapes).
- `Soundness/ShapeMatchingPaths.v` derives the matching lifts used by that induction from pointwise contractibility witnesses and relative matching path lifts. It also gives the relative extension with those inputs.
- `Soundness/ShapeRelativeMatching.v` derives a matching path lift for a fixed datum from a chosen start-horn lift for the ambient relative matching map. It constructs the endpoints as a pair over the same datum.

## Earlier code

### Proofs on the marked syntax

Commit `acfa399eb` preserves the 45 files of the former `FreeStructure/Syntax.v` development. They formed a separate library on marked terms. No current kernel, checker, statement or test imports it. The current `FreeStructure/` modules cover directed complexes, tensors, globes, planar pieces and their orders and cells. See the [formalization index](Formalization.md) for the current proof status.

| Historical reference at `acfa399eb` | Scope |
| --- | --- |
| `rocq/FreeStructure/PasteRigid.v`, `PasteOrder.v` | Rigidity and reconstruction of globular pastings on the earlier syntax. These arguments may guide the ordering proof in Theorem 7. |
| `rocq/FreeStructure/StrictSoundness.v`, `StrictInterpret.v`, `GrayDual.v` | Values and duality for the earlier pure calculus. Theorems 8–10 and 15–16 require the current kernel. |
| `rocq/Facts/CounitUnique.v` | Uniqueness of the counit for two adjoints with fixed unit in a strict 2-category. |
| `rocq/Facts/SplitFirstSets.v` | The split construction for operations in sets. It does not cover higher cells. |

The last two files are the independent results named in [G.3](../notes/conjectures/outbox/complete-rocq-formalization.md#g3-other-files-in-the-current-tree). To read a historical proof, use `git show acfa399eb:rocq/FreeStructure/PasteRigid.v` with the corresponding path.

### Previous kernels

The last commit with the earlier kernels is `ead440351`. Notes written before 2026-12-28 refer to files at that commit, such as `rocq/Core/Typing.v` or `rocq/Design/OverSort.v`. Among them are proofs that a new proof can follow:

- substitution, well-formed types and uniqueness for any table of rules (`Core/Typing.v`, `Core/Subst.v`);
- a checker that is correct and total for any table with a decreasing rank (`Core/CheckerComplete.v`, `Core/RuleDecidable.v`);
- contraction does not depend on the order (`Core/ContractOrder.v`, `Core/ContractComplete.v`);
- unfolding of opaque definitions (`Core/Definitions.v`);
- rows well typed by induction on the signature, for a fragment (`Core/RowsTyped.v`, `Core/MorphismTyped.v`);
- the scripts that replayed verdicts of the native checker (`cross_check.py`, `cross_des.py`).

`git show ead440351:rocq/Core/Typing.v` shows a file.
