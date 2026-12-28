# CaTTExp in Rocq

`Kernel/` is the kernel of [spec/kernel-summary.md](../spec/kernel-summary.md) §§1–10, called the sheet below, and the only kernel here. It was written from the sheet on 2026-12-28 and replaces three earlier ones. A comparison with the sheet, rule by rule, is in [rocq-kernel-against-sheet.md](../notes/rocq-kernel-against-sheet.md). What remains to be proved is listed in [complete-rocq-formalization.md](../notes/conjectures/outbox/complete-rocq-formalization.md).

The [formalization index](Formalization.md) maps the numbered definitions and theorems to declarations and records open obligations.

## Build

The project pins Rocq 9.3.1 and its standard library 9.2.0 in `cattexp.opam`. In a container without Rocq, `sh rocq/setup.sh` installs them, and `. rocq/env.sh` puts them on `PATH`.

```sh
cd rocq
make -j4         # the default build
make -j4 tests   # the existing checker test suite
make -j4 audit   # theorem types, assumptions and independent library checking
make -j4 timing  # clean library build with file and command timings
Tests/run.sh slow
```

`Statements.v` records Thm 2 (finite substitution laws) and Thm 5 (uniqueness of types). The audit checks each proof against its stated type and requires it to have no global assumptions. It runs `rocq check` on the compiled library and audit module, and requires the context summary to report no axioms or disabled kernel checks.

`make timing` builds the library in a temporary directory and reports each file’s wall time and slowest command. It fails if the current library exceeds 120 seconds, a file exceeds 10 seconds, a command exceeds 2 seconds, or timing data is missing. Run it on four cores without competing builds. The test suite and independent proof audit are separate.

The separate slow suite passed all 343 cases in four groups at `ee50f8cbd`. It took 13 minutes 22 seconds on the shared four-core machine, with other verification jobs running concurrently. The program shares equal parts of terms (`Tests/share.ml`, `Tests/sharing.sh`), and it checks a term in the shortest context that it needs. For the second it takes for granted that a judgment also holds in a longer context (`Tests/run.ml`, *Weakening*).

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

`rule_tm Σ Γ t` in `Rules.v` gives the premises and the type of the term t. So a term has one rule and at most one type (`Facts/UniqueTypes.v`). `derivable` is the least relation closed under the table. Side conditions have their own premises. The (eqv) row checks the displayed directed input type. `Facts/InverseFormation.v` derives formation of the equality type from these premises. The comparison (eqv°) still needs the typing of the arrow associated to that equality.

`Checker/` implements the tests’ side-condition checks and runs the table with bounded fuel. No file of `Kernel/` uses it. `Facts/RunSound.v` proves that successful Rocq checks yield derivations in this kernel. Completeness and a total decision procedure remain open. See the [formalization index](Formalization.md) for the scope of the proof.

`Tests/` runs the checker as an OCaml program. The tests cover every former, all kinds of entries of signatures, the components of the identity morphism and of the lift for each of a list of signatures, and side conditions that must fail. `Tests/replay.ml` runs the table on items that the native checker exports, see [checker/README.md](../checker/README.md), "The second check". Each test compares a checker verdict with its expected outcome. Theorem 6 requires a separate proof of rule typing for every permitted signature.

## Other files

- `FreeStructure/DirectedComplex.v` and `FreeStructure/Nu.v` construct directed complexes, ordered tensors and ν. `GlobeComplex.v` and `PlanarPieces.v` use the kernel’s globes and planar trees. Connecting these constructions to the coherence condition remains open. Earlier files use a separate syntax with marks (`FreeStructure/Syntax.v`). Part I requires transferring the useful results and retiring that syntax.
- `Facts/` contains the substitution laws, the relation between relative arguments and substitutions, support of coherence values after contraction, and uniqueness of types. It also contains earlier results on adjunctions and signatures in sets.
- `Soundness/Shapes.v` defines the indexing category for Part C.1. A map keeps coordinates of each kind in order and can insert fixed ends. It factors uniquely as a projection followed by an end face. The semantic model and interpretation remain open.

## Earlier code

The last commit with the earlier kernels is `ead440351`. Notes written before 2026-12-28 refer to files at that commit, such as `rocq/Core/Typing.v` or `rocq/Design/OverSort.v`. Among them are proofs that a new proof can follow:

- substitution, well-formed types and uniqueness for any table of rules (`Core/Typing.v`, `Core/Subst.v`);
- a checker that is correct and total for any table with a decreasing rank (`Core/CheckerComplete.v`, `Core/RuleDecidable.v`);
- contraction does not depend on the order (`Core/ContractOrder.v`, `Core/ContractComplete.v`);
- unfolding of opaque definitions (`Core/Definitions.v`);
- rows well typed by induction on the signature, for a fragment (`Core/RowsTyped.v`, `Core/MorphismTyped.v`);
- the scripts that replayed verdicts of the native checker (`cross_check.py`, `cross_des.py`).

`git show ead440351:rocq/Core/Typing.v` shows a file.
