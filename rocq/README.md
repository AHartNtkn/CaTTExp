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
cell mark verdicts for terms without formers. `GrayMarksSubst.v` proves
that both verdicts are preserved by substitutions respecting annotations.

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
554 cell mark verdicts. Both Agda and Rocq accepted the pure export,
which includes accepted and rejected heads. The integrated export also includes deferred formers.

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
and Horiz3 query 2. This mode uses a verified memo of free-variable sets
for head checks. The default uses the directed Gray rule. Exported native
mark claims can be converted with `dag_query.py --marks` and passed with
`cattexp-reference --marks MARKS FILE`.

The same DagSmall scheduled and external query check can run inside Rocq:

```sh
python3 dag_query.py --rocq --scheduled \
  --query-table ../src/CaTTExp/Generated/DagSmallQTable.agda \
  ../src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.v
rocq compile -Q . CaTTExp DagReferenceCheck.v
```

The program exits with 0 for acceptance, 1 for a rejected certificate, or 2
for malformed input. The Python adapter and OCaml reader are trusted to
transport the intended data. The executable also relies on Rocq extraction,
the OCaml compiler, and the runtime. Rocq certifies the decoded input.
The producer's claimed typing, mark values, ordering, and query alignment
are all checked.

The compiled checker accepted DagSmall and the 18,794-item DagMid against
their separate query tables, and accepted the 13 typed mark exports from
`08-marks.ktt`. It rejected mutations to the root type, a typing claim,
the query alignment, and a mark verdict.

## Remaining scope

`GraySupport.v` defines the direct variable-form Gray rule.
`GraySymbolicRule.v` proves that the symbolic rule gives the same verdict.
Its factored supports avoid enumerating the tensor product before comparing
the supports. Use `cross_check.py --symbolic` to evaluate that implementation
on the parity export.
`SealedHead.v` checks applications against sealed interfaces and proves
that expansion preserves typing and marks. A language of named primitive
heads and inverse operations remains to be integrated. `StrictCell.v`
ports the cell construction and its transport along a chain map.
`StrictComplex.v` gives the tensor boundary and proves its Leibniz law.
The interpretation of derivable terms in the strict model still needs proof.

Horiz3 query 2 can be regenerated from the committed fixture with
`tools/rc_query2.py`, then emitted with `tools/dag_horiz3_q2.py`. The
documented cold generation took about 79 minutes. Acceptance of the full
certificate remains to be verified.
