# CaTTExp in Rocq

The plan and status of the formalization are in [port-scope.md](../notes/port-scope.md). `Design/` holds the
prototype of the kernel with formers ([rocq-kernel-design.md](../notes/rocq-kernel-design.md)); it only computes,
and nothing may depend on it. The project pins
Rocq 9.3.1 and its standard library 9.2.0 in `cattexp.opam`:

```sh
cd rocq
opam install --deps-only .
rocq makefile -f _RocqProject -o Makefile.rocq
make -f Makefile.rocq
```

`TypingWith.v` defines syntax-directed judgments relative to a signature and
a Boolean coherence side condition. `CheckWith.v` proves soundness and
completeness for the raw checker. `Pure.v` specializes it to the empty
signature and the variable form of the Gray rule. `GrayMarks.v` computes the
cell mark verdicts for terms without formers. `GrayMarksSubst.v` proves
that both verdicts are preserved by substitutions respecting annotations.

The metatheory includes weakening, substitution, type uniqueness,
presupposition, identity substitutions, and suspension. Generic suspension takes
preservation of the side condition as a premise. `CattSuspension.v`
discharges that premise for Finster–Mimram CaTT. The generic substitution
theorem takes closed constant types, presupposition also takes well-formed
constant types, and generic checker completeness takes reflexive constant
equality and complete constant-validity decisions. These are theorem premises.
`Print Assumptions` reports no global axioms for the main proofs.

## Parity export

`checker/cross-check-rocq.sh` runs everything in this section on the current
vignettes: it exports the claims, translates them and checks them in Rocq. The
single steps follow.

Produce `checker/agda/KcheckCross.agda` with the `kcheck --agda` command in
`checker/cross-check.sh`. From the repository root, translate the exported
claims and check them in Rocq:

```sh
python3 rocq/cross_check.py checker/agda/KcheckCross.agda > rocq/KcheckCross.v
(cd rocq && rocq compile -Q . CaTTExp KcheckCross.v)
```

The verification run checked 834 side conditions, 834 typing verdicts, and
554 cell mark verdicts. Both Agda and Rocq accepted the pure export,
which includes 815 accepted and 19 rejected heads. The direct and symbolic
implementations both agree with that export. Their compiled OCaml versions
also agreed with all 2,222 comparisons.

`cross_des.py` reads the integrated `KernelCross.agda` export and replays
claims whose complete dependencies are in CaTT and DES. Rocq and the
compiled OCaml checker both agreed on 64 accepted terms, 614
invertibility verdicts, and 17 rejections.

```sh
python3 rocq/cross_des.py checker/agda/KernelCross.agda > rocq/DesCross.v
(cd rocq && rocq compile -Q . CaTTExp DesCross.v)
```

For compiled parity, pass `--extract` to `cross_check.py` and compile the
resulting Rocq module. The flag is also available with `cross_des.py`.
Extraction emits `cross_runner.ml` and its interface.
A driver can use `List.for_all Fun.id Cross_runner.parity_verdicts` to check
the exported verdicts. The native OCaml build of the full export used
`ulimit -s unlimited` and `OCAMLRUNPARAM=l=134217728`.

## Compiled certificate checker

`DagSchedule.v` validates typing claims in dependency order. Coherence
applications can compare their instantiated types directly on table
references. `DagMarks.v` validates cell mark claims against the same table.
`DagQueryEq.v` compares independently numbered root queries using a
checked alignment. Each procedure has a Rocq soundness theorem.

Build and run with OCaml from the `rocq/` directory:

```sh
rocq compile -Q . CaTTExp ExtractReference.v
ocamlopt -o cattexp-reference reference_checker.mli reference_checker.ml reference_main.ml
python3 dag_query.py --scheduled \
  --query-table ../src/CaTTExp/Generated/DagSmallQTable.agda \
  ../src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.txt
./cattexp-reference --catt DagReferenceCheck.txt
```

Use `--catt` for Finster–Mimram CaTT certificates, including DagSmall, DagMid
and Horiz3 query 2. This mode caches head free-variable sets. The default
uses the direct directed Gray rule and caches term supports by table ID.
`--symbolic` uses the verified cache for small supports and keeps larger
products factored. All three modes use a short reference comparison before
starting the memoized comparison for a larger instantiation.
Convert native mark claims with `dag_query.py --marks` and pass the result
with `cattexp-reference --marks MARKS FILE`.

To check a certificate in Rocq against a separately encoded query, emit
packed primitive strings. The generated module contains a Boolean check
and a theorem asserting the existence of a derivation at the independent
query's type:

```sh
python3 dag_query.py --rocq --packed --scheduled \
  --query-table ../src/CaTTExp/Generated/DagSmallQTable.agda \
  ../src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.v
rocq compile -Q . CaTTExp DagReferenceCheck.v
```

`--theory gray` selects the two-tier rule for an Agda export. Include
`--with-marks` when its data includes mark claims. `--native` selects Rocq's
native evaluator on installations built with native evaluation. In an
opam switch, install `coq-native` to enable that evaluator.

`kcheck --dagjson` exports can go directly to the Rocq checker. JSON
defaults to Gray and includes any exported mark claims. `--problem`
selects the zero-based item from the export:

```sh
python3 dag_query.py --rocq --packed --problem 20 examples.json > Examples.v
rocq compile -Q . CaTTExp Examples.v
```

The program exits with 0 for acceptance, 1 for a rejected certificate, or 2
for malformed input. The Python adapter and OCaml reader are trusted to
transport the intended data. The executable also relies on Rocq extraction,
the OCaml compiler, and the runtime. Rocq certifies the decoded input.
The producer's claimed typing, mark values, ordering, and query alignment
are all checked.
Packed Rocq proofs also trust Rocq's primitive strings, primitive integers,
primitive arrays, and the selected evaluation backend. The decoder uses a
shared array for the binary reference values. The theorem concerns the decoded
certificate and the independent query, and the decoder's success alone
proves no typing judgment.

The full Horiz3 theorem audit lists `PrimString`'s `string`, `length` and
`get`, `PrimArray`'s `array`, `make`, `get`, `set` and `length`, and
`PrimInt63`'s `int`, `add`, `sub`, `mul`, `lsr`, `land`, `eqb`, `ltb` and
`leb`. The checker soundness theorem over decoded inputs is closed under
the global context.

The compiled checker accepted DagSmall and the 18,794-item DagMid against
their separate query tables and accepted all 66 typed mark exports from
the numbered vignettes. Both certificates also passed inside Rocq with
the same optimized CaTT checker.
It rejected mutations to the root type, a typing claim, the query alignment,
and a mark verdict.

The repository's two deliberately bad cone claims can also be replayed.
The adapter reads the wrong node-type claim and the wrong oracle-answer
claim from the committed data and supplies their correctly typed controls:

```sh
python3 verify_negatives.py --exe ./cattexp-reference
python3 verify_negatives.py --rocq > ConeNegatives.v
rocq compile -Q . CaTTExp ConeNegatives.v
```

## Theorems and remaining scope

`GraySupport.v` defines the direct variable-form Gray rule.
`GraySymbolicRule.v` proves that the symbolic rule gives the same verdict,
and `GrayFast.v` proves soundness and completeness of the symbolic typing
checker. Factored supports avoid materializing products of tuple sets.
Use `cross_check.py --symbolic` to evaluate this checker on the parity
export. The direct implementation ran faster on that export.

`Syntax.v` has a named operation constructor with a closed arity, its
annotations, a result type, and a substitution. `CoreOperations.v` checks
coherences, DES and sealed heads in one marked typing judgment. The
substitution judgment checks the required marks on the arguments.
`CoreOperationBase.v` identifies the empty-signature, unmarked case with
the original core. `CoreOperationMarks.v` and `CoreOperationSubstitution.v`
prove weakening, substitution, and preservation of marks under typed
substitution.

`KernelOperations.v` supplies the DES and sealed interfaces. Registration
checks the body with the earlier signatures and checks its expanded body
over the unfolded interface. It records the Gray support view at admission.
Applications use the closed interface.
`KernelOperationExamples.v` checks and unfolds a nested seal whose body
inverts the application of another seal. Rocq verifies the unfolded type
and the same mark verdict. `KernelConservative.v` proves whole-derivation
conservativity given the substitution, mark and registered-operation
interpretation laws. `KernelShapeUnfold.v` proves that the shapes verified
at registration preserve the Gray side condition under unfolding.

`DesInterfaces.v` verifies the result types of all four DES operations
over marked disk arities using the all-dimensional identity and composition
proofs. The integrated parity replay uses the unified checker for the
stable fragment.

The extracted checker accepts operation applications and checked seal
declarations in its operation certificate mode:

```sh
./cattexp-reference --operations fixtures/nested-operations.txt
```

The file starts with the ordinary query line, an optional pair of expected
mark flags on the next line, and the number of ambient annotations followed
by their rows. An empty line in place of the mark flags asks for typing
alone. Item rows start at ID zero. `5 KIND NAME ARGS...` applies a head.
Kinds 0 through 3 are left inverse, right inverse, left cancellation, and
right cancellation. `NAME` is one less than the dimension of their input cell.
Kind 4 names a sealed definition by ID. A row `6 NAME HEAD BODY INV PS
ANNOTATIONS...` registers a seal from an earlier interface and body. Each
annotation is a triple of level, mark kind and grade. Application arguments
are listed by decreasing level, as for coherence rows.

`StrictCell.v` defines cells and transport along chain maps.
`StrictTypedMap.v` proves this transport for cellular substitutions.
`StrictClosureReconstruct.v` proves that closed support determines a
cell in a pasting context. `StrictHomAttachment.v` constructs the total
cell by verifying the per-hom rows under each pasting extension and
combining them with the tensor boundary law.
`StrictSoundness.strict_soundness` proves that every pure derivation over
a pasting context denotes a cell of the strict model for the variable-form
Gray side condition.

`Print Assumptions` reports no global axioms for the core and symbolic
checkers, mark substitution, the CaTT certificate and typed mark
checkers, marked sealed expansion, DES checking and interface well-formedness,
closed-support reconstruction, total-cell construction, and
strict-model soundness. The executable trust is
described above.

## Horiz3 query 2

Rocq 9.3.1 built the packed typing theorem for all 779,079 certificate
entries against the independent query in 3 minutes 49 seconds at 2.7 GiB
peak resident memory. The extracted CaTT checker accepted the same
certificate in 77 seconds at 1.7 GiB. The verification used the data
at commit `20a8f4e564891df897d131c721c165a2c179eb1a`.
[`data/horiz3-certificate`](https://github.com/AHartNtkn/CaTTExp/tree/data/horiz3-certificate)

From `rocq/`, fetch and check the existing certificate:

```sh
git fetch origin refs/heads/data/horiz3-certificate
mkdir -p .verification/horiz3
for table in DagHoriz3Q2Data DagHoriz3Q2QTable; do
  git show "FETCH_HEAD:$table.agda.xz" | xz -d > ".verification/horiz3/$table.agda"
done
python3 dag_query.py --scheduled \
  --query-table .verification/horiz3/DagHoriz3Q2QTable.agda \
  .verification/horiz3/DagHoriz3Q2Data.agda > .verification/horiz3.txt
./cattexp-reference --catt .verification/horiz3.txt
```

To build the packed Rocq theorem from the same two files, use:

```sh
python3 dag_query.py --rocq --packed --native --scheduled \
  --query-table .verification/horiz3/DagHoriz3Q2QTable.agda \
  .verification/horiz3/DagHoriz3Q2Data.agda > .verification/Horiz3.v
rocq compile -Q . CaTTExp .verification/Horiz3.v
```

The original producer is available through `regenerate_horiz3.py` for
regenerating the answer from the committed query.
