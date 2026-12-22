# CaTTExp in Rocq

The port follows [the port scope](../notes/port-scope.md). Build the checked
modules with Rocq 9.0 and its standard library:

```sh
cd rocq
rocq makefile -f _RocqProject -o Makefile.rocq
make -f Makefile.rocq
```

`TypingWith.v` defines syntax-directed judgments relative to a signature and
a Boolean coherence side condition. `CheckWith.v` proves soundness and
completeness for the raw checker. `Pure.v` specializes it to the empty
signature and the variable form of the Gray rule. `GrayMarks.v` computes the
cell mark verdicts for terms without formers.

The metatheory includes weakening, substitution, type uniqueness,
presupposition, identity substitutions, and suspension. Suspension takes
preservation of the side condition as a premise. The generic substitution
theorem takes closed constant types, presupposition also takes well-formed
constant types, and generic checker completeness takes reflexive constant
equality and complete constant-validity decisions. These are theorem premises.
Rocq 9.0.1 reports no global axioms for the main proofs.

## Parity export

Produce `checker/agda/KcheckCross.agda` with the `kcheck --agda` command in
`checker/cross-check.sh`. From the repository root, translate the exported
claims and check them in Rocq:

```sh
python3 rocq/cross_check.py checker/agda/KcheckCross.agda > rocq/KcheckCross.v
(cd rocq && rocq compile -Q . CaTTExp KcheckCross.v)
```

The verification run checked 834 side conditions, 834 typing verdicts, and
554 cell mark verdicts. This is the pure export, with both accepted and
rejected heads. The integrated export also includes deferred formers.

## Reference table runner

`DagTable.v` reads a table in increasing ID order, resolves each reference
against the earlier entries, and checks the root query with the certified raw
checker. It shares the decoded entries in memory. Typing still recurses over
their denotations. The tool checks the root query and item references. The
Agda claim tables for typing, free variables, and marks are outside this
reference checker's input.

Build the extracted reference program with OCaml:

```sh
cd rocq
rocq compile -Q . CaTTExp ExtractReference.v
ocamlopt -o cattexp-reference reference_checker.mli reference_checker.ml reference_main.ml
python3 dag_query.py ../src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.txt
./cattexp-reference --catt DagReferenceCheck.txt
```

The text file starts with the zero-based context and term IDs, followed by
the root type's source/target pairs from the bottom up. Each subsequent line
is one item using the tags documented in Agda's `Dag.Run.parseI`. The
program exits with 0 for acceptance, 1 for a rejected query, or 2 for malformed
input. The default is the directed Gray rule. Use `--catt` for certificates
generated for Finster–Mimram CaTT, including DagSmall and Horiz3 query 2.
The Python adapter and OCaml file reader are trusted to transport the
intended query and table. Executable verdicts also rely on Rocq extraction,
the OCaml compiler, and its runtime. The Rocq theorem is about the decoded
table and query.

The `--rocq` adapter mode emits corresponding in-Rocq checks for a
positive-dimensional root and a wrong-type query. Run it from `rocq/`:

```sh
python3 dag_query.py --rocq ../src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.v
rocq compile -Q . CaTTExp DagReferenceCheck.v
```

## Remaining scope

The direct closure computation in `GraySupport.v` is the reference for a
fast variable-rule algorithm. Its equivalence proof and mark stability are
still open in this port. The shared checker needs claim validation and
comparison on table references. Named operation heads, sealed definitions,
strict-model soundness, independent review, and the full certificate
acceptance suite are also pending. Regenerate Horiz3 query 2 with
`tools/rc_query2.py` from the committed fixture, then emit the certificate
with `tools/dag_horiz3_q2.py`. The documented cold generation took
about 79 minutes.
