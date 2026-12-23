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

**Before merging a pull request that touches `rocq/`**, run `./premerge.sh` right before the merge, with the
branch checked out and committed. Two pull requests that each build alone can break `main` together. The script
merges current `main` into the branch, rebuilds the files that depend on a change on either side, starts again if
`main` moved in the meantime, and pushes the branch only if the build passes. Then merge the pull request at once, if
its review has passed. Whoever merges runs it, an author or a reviewer. If the merge
changes `Kernel/`, `./slow-checks.sh` has to pass too. A build with `make vos` is not enough, because it skips proofs.

In a container without Rocq, `sh rocq/setup.sh` installs it, and `. rocq/env.sh`
puts it on `PATH`.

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

`Duality.v` defines the total duality D = D_{2,3,…} of `notes/kernel-duality.md` on raw syntax: dual_ty, dual_tm, dual_ctx, dual_sub and dual_data. D reverses cells of dimension ≥ 2 and keeps variables and the order of entries. Formers map their kind by a parameter dk; for DESC this is v = + ↔ v = −. A coherence is dualized through a coherence duality (cd, ct, cq): the dual pasting context, the dual type, and the reordering of the arguments. The proved laws are:
- `dual_subst` (`dual_subst_ty`, `dual_subst_tm`, `dual_compose`): D commutes with substitution;
- `dual_invol`: D is involutive on terms whose coherences are over pasting contexts and have as many arguments as their contexts have entries, given that (cd, ct, cq) and dk are involutive at pasting contexts, and that cd preserves pasting (`cd_pasting`);
- `dual_wf_ctx`, `dual_wf_ty`, `dual_wf_tm`, `dual_wf_sub`: D preserves the typing of TypingWith.v for any signature and side condition, given `dk_ty`, `dk_valid` for constants and `coh_dual` for coherences. `coh_dual` is the whole coherence case and asks five things of a valid coherence: cd D is a pasting context, the dual type is well formed in it, the side condition holds of it, the reordered dual arguments are a well-formed substitution, and its type is the dual of the original type.

TypingWith.v has typing rules for variables, coherences and constants only. So `dual_wf_*` says nothing about the formers BREP, FULL, SUB or DESC: for them only the raw map (through dk and dual_data) and its substitution law are proved. Typing for formers under D is open.

`ct D X` acts on the already dualized coherence type X and moves it along the variable correspondence to `cd D`; its laws are `ct_invol` and `ct_dual` (it commutes with D).

`PasteTree.v` and `PasteDual.v` instantiate (cd, ct, cq) for Finster–Mimram pasting contexts:
- `PasteTree.v`: Batanin trees as binary forests; `ctx_of_pasting` (the context of a forest is a pasting context); `pasting_tree` (every pasting context is the context of a forest: the pasting rules run as a balanced word of pse/psd moves); `parse` and `parse_ctx_of`, `pasting_parse` (the forest is computed back from the dimensions of the context).
- `PasteDual.v`: forests labelled by the variables; `ldual_root`, the dual, which reverses each chain of cells of dimension ≥ 2 (on unlabelled forests it is the reversal of the children of every node of depth ≥ 1, `erase_ldual_root`); `ldual_root_invol`; `dual_perm`: the dual context is the original context with D applied to each entry, up to the order of entries and with the same variables. The instance is `pcd` (the dual pasting context), `pcq` (entry j of `pcd G` comes from entry `pcq G j` of G) and `pct` (substitution along the inverse correspondence). All the premises of `dual_invol` are proved (`pasting_dual_invol`). `pasting_coh_dual` proves `coh_dual` from one premise, `side_dual`: at well-formed coherences (pasting D, `wf_ctx D`, `wf_ty D (arr A t u)`), the side condition holds of the dual coherence. So `pasting_dual_wf_tm` and `pasting_dual_wf_ty` say that D preserves typing for any side condition that is symmetric at well-formed coherences. The premises are needed: for raw types `side_dual` fails for the Gray side condition, because reordering a coherence with too few arguments loses entries (the 7-of-9-argument example in `GrayDualExamples.v`). They assume that constant types are closed and well formed (as in `DerivedWithBase.v`).

`GrayDual.v` proves `side_dual` for the Gray side condition (Theorem D2): `gray_side_dual`. D keeps the objects and the order of the hom factors and reverses the cells of hom dimension ≥ 1. So:
- the cells of the dual context are the renamed cells of the original, with source and target exchanged (`cells_pcd`, `homs_pcd`);
- pieces and chains below the top swap sign (`piece_dual`, `chain_dual`);
- maximal chains, lower chains and face closure do not depend on the sign (`maximal_chain_dual`, `lower_chains_dual`, `close_faces_dual`);
- the supports of dual terms are the renamed supports (`supports_dual`);
- `coherence_case`, `variable_full` and `ends_ok` are invariant, with the two ends exchanged.

Hence `gray_dual_wf_tm` and `gray_dual_wf_ty`: D preserves Gray typing, meaning typing of variables, coherences and constants (TypingWith has no rule for formers, so this is not yet duality for the full kernel; that is ledger item (R-form)), for any signature whose constants have closed, well-formed types with well-formed coherences and a dual constant (`dk_ty`, `dk_valid`). `pure_gray_dual` is the case with no constants, where no premises are left. `Print Assumptions` reports no axioms. `GrayDualExamples.v` (from the honesty review) runs `infer_pure` on whiskered composites, the interchanger, the vertical associator and their duals, and refutes the raw `side_dual`.

`Kernel/Dual.v` and `Kernel/DualCoh.v` take D to the kernel judgment of `Kernel/Typing.v` (formers included):
- D acts on rules entrywise (`dual_rule`: premise contexts, types, terms and substitutions dualized; marks, counts and verdicts kept) and on worlds through their values (`dual_world`).
- `dual_ok_tm` (transfer): if a table `kit'` has the dual rule at the dual kind and index wherever a head of `kit` has its premises (`head_dual`), D sends every derivation over `kit`, in a world whose values have their coherences' arguments (`good`), to a derivation over `kit'`. The other premises: indices and results of heads have their coherences' arguments whenever what the premises judge has them (`index_args`, local, one fact per former; the global fact `ok_tm_args` is proved from it), the marks the kernel finds are invariant (`judge_dual`, `object_dual`), and the coherence case (`coh_dual_case`).
- `dual_kit`: the dual table of any table (dual rules at the dual heads, hooks and evidence read through D). `dual_kit_head` proves `head_dual` for it.
- `kernel_coh_dual` proves `coh_dual_case` for the pasting instance when no head has a shape (every table without (DES)): the side condition then reads only pure syntax, the kernel judgment on pure syntax is Gray typing (`ok_wf_*`, `wf_ok_*`), and GrayDual.v applies to the coherence on its own variables; the arguments are moved by the kernel lookup lemma.
- `kernel_dual_tm`: the instance, for any table without shaped heads, and `kernel_dual_top` at the starting worlds. `Kernel/Names.v`'s table has (DES) and so shaped heads; `Kernel/DualTable.v` below is for it. Left as premises: `index_args`, and the invariance of the marks (`judge_dual`, `object_dual`), which `Kernel/DualMarks.v` proves. The dual of a rule is not always a rule of the same table (the dual of FULL's ε_h : ι ∘ ⟨h⟩ ⇒ h runs h ⇒ ι ∘ ⟨h⟩), so the conclusion is over `dual_kit kit`; which heads of BREP, FULL and SUB are their own duals, and the derivation of the others in the kernel, are open (ledger (R-form)). The signature premises (closed, well-formed, coherent constant types, `dk_ty`, `dk_valid`) hold for `Kernel/Names.v`'s signature, whose constants are all ⋆ and never valid; that is a fact about the signature only, not the table.
- `Kernel/DualIndex.v`: `index_args` for the rules of FULL, SUB, BREP at a sort and at a cone target, (CYL-ind) and (SLOT-coh) (`full_index`, `sub_index`, `brep_index`, `phi_index`, `ind_index`, `slot_index`; `index_args_of` lifts a fact about a table's rules to its heads). Every index piece is judged by a premise, directly as an item or context, or inside a premise term that contains the index (ι, ε and the comparisons), and lifts' boundaries by `cell_premises`; the result is judged by the last premise that `plain_rule` adds.
- `Kernel/DualMarks.v`: the invariance of the marks for the pasting instance and `dual_kit kit`. `object_dual_args`: object grades are invariant for every term with its coherences' arguments in every `good` world, untyped; so are the object rule, hooks and evidence (`object_verdict_dual`, `hooked_dual`, `evidence_dual`, through the involution). `judge_tm` (with `judge_sub`, `judge_premises`): the kernel's verdict is invariant for typed terms, by recursion on the derivation (variables directly; formers through `dual_kit_head`, the lifted items' judgments and the premise worlds), given one clause for coherences, `coherence_invariant`. `coherence_of_cases` proves that clause from the invariance of the two cases of the side condition, and `pure_cases` proves that for tables without shapes: the coherence case and the operation case of the Gray side condition are each invariant (`gray_cases_dual`, not only their disjunction as in GrayDual.v), and the factors over the top chain of `pcd D` are those over `D`'s, renamed by `pcq (pcd D)` (`factors_rel`; cell dimensions through `cells_pcd`, argument marks through the reordering, objects fixed). `marks_dual` and `object_dual` are then `judge_dual` and `object_dual` of Kernel/Dual.v, and `kernel_dual` (`kernel_dual_at_top` at the starting worlds) is the transfer theorem with only the signature premises and `index_args` left. `Print Assumptions` reports no axioms. Hooks and evidence are invariant because `dual_kit` reads them through D by definition; that the kernel's own hooks and evidence are self-dual is not claimed (ledger (R-form) (iii)). `index_args` is proved for every rule in the table (`DualIndex.v`, `DualTable.v`), and not yet for (G-abs) (`Kernel/GAbs*.v`), which is not in the table.
- `Kernel/DualShapes.v`: the coherence case and the invariance of both cases of the side condition for tables whose heads have shapes (`shaped_coh_dual`, `shaped_cases_dual`). The side condition reads the shape of a coherence's type, which need not be typed. What is used is that shapes commute with D and with substitution, the latter for formers with as many arguments as their rule asks for (`fits_tm`), which typing gives.
- `Kernel/DualTable.v`: the kernel's own table, without definitions, (DES) included. `table_index` is `index_args` for every head. `table_marks_dual` and `table_dual` (`table_dual_top` at the starting worlds): D keeps the marks and takes derivations over the table to derivations over its dual table. The one hypothesis is that the action on names is an involution. `Print Assumptions table_dual` reports no axioms.

`Kernel/Ind.v` has (CYL-ind), induction on invertible cylinders (spec 03 §3.9), at one entry of the parameter telescope: `ind` and its computation cell, for an entry of any dimension, with or without the marks inv and ps on the entry. It is a former of `Kernel/Names.v`, so substitution, conservativity of definitions and the decision of typing cover it. A is a type of cells only; the uses at mark judgments, (S-conj) among them, are not covered, and an entry marked by a user scheme is refused. That the rule at one entry gives the rule for every telescope without entries marked by a user scheme is argued on paper (`notes/cylinder-induction.md` §1.1). `Kernel/IndExamples.v` derives from it, without (DES), the inverse of an inv cell with both cancellation cells, the inv cell f⁻ ⇒ g⁻ for an inv cell f ⇒ g between inv 1-cells, and the action of W ⊗ Dᵏ.

`CylinderMoves.v` checks the argument that the rule at one entry gives the rule for every telescope (`notes/cylinder-induction.md` §1.1, Lemma 0 and Proposition 0). It takes the rule and its computation cell as an interface over arbitrary Rocq types and does not use Rocq's equality. It also derives the rule at a type with two entries and the rule for goals with variables that depend on the entry (`notes/ind-without-marks.md` §§1.2–1.3). It is not a derivation in the syntax of `Kernel/`, and marks are not in it. No axioms.

`Descent/TelescopeFibre.v` proves the main step of Lemma T in `notes/archive/truncation-descent-derivation.md`: the fibre of a telescope is the telescope of the fibres. Unlike the rest of the project it uses axioms, all listed in its header: function extensionality, and the coequaliser of an endomap as a higher inductive type with descent. It is synthetic and does not refer to the kernel.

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

The run of 2026-12-22 checked 1,303 side conditions, 1,303 typing verdicts and
996 cell mark verdicts.

`cross_des.py` reads the integrated `KernelCross.agda` export and replays
claims whose complete dependencies are in CaTT and DES. The same run agreed on
82 accepted terms, 1,080 invertibility verdicts and 20 rejections.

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

`cattexp-reference --shared FILE` checks a kernel certificate of `kcheck --rocq-ops DIR --rocq-shared`: the operations rows, then a line `schedule` and one action per line (`0 b n c` a context, `1 h` a head, `2 kind value` a former's premises, `3 b n c t s₀ t₀ …` a claim; zero-based ids), with `check_shared` (`Kernel/Shared.v`). The format is described in the project folder's `rocq-handoff/kernel-certificates.md`. With `SHARED_TRACE` set, it also prints how many actions were accepted.

## Theorems and remaining scope

`GraySupport.v` defines the direct variable-form Gray rule.
`GraySymbolicRule.v` proves that the symbolic rule gives the same verdict,
and `GrayFast.v` proves soundness and completeness of the symbolic typing
checker. Factored supports avoid materializing products of tuple sets.
Use `cross_check.py --symbolic` to evaluate this checker on the parity
export. The direct implementation ran faster on that export.

### The kernel with formers

Every former is a closed head `former k I σ`: a name, a closed index, and a
substitution for its arity. `Kernel/` has one typing judgment and one checker
for all of them. A former is a value of `rule_of k I`, a record with its
premises, arity, required marks, result type and declared marks (`Rules.v`).

| File | Content |
|---|---|
| `Rules.v` | the record, scoping, and what a coherence may mention |
| `Worlds.v` | the instance at which marks are read, moving between instances, and the record of a kernel: rules, hook and evidence |
| `Marks.v` | the mark judgment, read in a world, and its growth with the world and the kernel |
| `Typing.v` | the judgment `ok_tm`, and the checker with soundness, completeness and refutation |
| `Substitution.v` | derivations in a larger kernel or a stronger world, substitution, weakening |
| `Presupposition.v` | a typed term has a well-formed type |
| `Definitions.v`, `Registry.v` | opaque definitions. Unfolding them keeps types and at least the marks, for every table that `define` builds |
| `Names.v` | the names the kernel has now, (DES), multimaps, (SLOT-coh), BREP and opaque definitions, and the theorems above for them; a pure CaTT derivation, and a verdict of CaTT's checker, is one of the kernel along the inclusion of the empty set of names (`pure_kernel_typed`, `pure_kernel_infer`, with `Embed.v`) |
| `Library.v` | a long list of opaque definitions checked without unfolding any body: the checker reads only interfaces, and an accepted list is registered (`library_registered`). `instance_typed` replaces a definition by its body at one occurrence |
| `Transparent.v`, `TransparentExamples.v` | a table of definitions read as abbreviations: an argument's type has to agree with the expected one only after unfolding (`conv`). `check_upto_sound` says that an accepted term, with every definition unfolded, is typed in the kernel without definitions and has at least the declared marks, so this adds no equality to the theory. A table grows by `entry_sound`, and a table accepted by `Library.v` is one (`opaque_sound`). Formers with premises are not covered, and a coherence's own data may not mention a definition |
| `Shared.v`, `SharedExamples.v` | the shared checker for kernel certificates: each row is checked once, in an untrusted order, against claims recorded per world (`check_shared_sound`). A former's premises are checked once at its generic world, where only the parameters' declared marks hold, and hold at every use by monotonicity (`premises_from_generic`); premises that need the arguments' marks are checked at the use. The arity marks of a former, the root's verdict and opaque bodies are still read on the unfolded term |
| `Base.v` | with no formers the kernel is the pure theory of `Pure.v` |
| `Examples.v` | nested definitions, inverses, and rejections |
| `Multimap.v`, `MultimapExamples.v` | chapter 8 (R8): the list former ⟪S₁ … Sₙ⟫ for n ≥ 2, so a singleton is never formed, and planar substitution, as heads with no premises. A multimap (L ▸ Z) is a term of type ⟪L⟫ → Z. The substituted list Φ is nonempty until ⊤ exists. Marks of multimaps are not encoded yet |
| `SlotCoh.v`, `SlotCohExamples.v` | chapter 8's (SLOT-coh), bare form: a head over a planar context Π (objects and nodes ⟪L⟫ → Z) at a cell type s ⇒ t between multimaps built from nodes, planar substitution and L's composites of chains. The side condition compares the faces' planar trees (preorder token lists) and asks that every node occur in both faces and every object in a type. Premises check Π and the type, which are pieces of the index, so its rank is 0. Each substituted tree must have as many leaves as its typed list has entries. Examples: interchange of disjoint slots, and planar substitution against L's composite, accepted; distinct nodes, a list object read as several leaves, a type of maps between objects (the X₁ → X₀ reversal), and an unused node refused. Not yet: cells in Π, higher dimensions, other heads inside faces, (SLOT-coh⊗) |
| `GlobeTensor.v`, `GlobeTensorExamples.v` | the Gray tensor with a globe, W ⊗ Dᵏ (spec 09 §9.0 item 1), with no head of its own: BREP's initial algebra ∀_{G_k}[W] on the declaration whose model is a k-cell between maps W → X. Derived terms: `tensor`, `proj` (W ⊗ Dᵏ → W), `face` (source and target W ⊗ Dᵏ⁻¹ → W ⊗ Dᵏ), `boundary` (W ⊗ ∂Dᵏ) with `boundary_incl`, and `read` (a k-cell with its boundary as a map W ⊗ Dᵏ → C). `tensor`, `proj`, `face`, `boundary` and `boundary_incl` are inferred over (W : ⋆) at k = 1, 2, 3, then typed at every object of every context by substitution (`globe_typed`, k = 1, 2, in the kernel without definitions); every constructor of the generic model has its entry's type (k = 1, 2, 3). `read` has one example, a 2-cell, and a cell with the wrong boundary is refused. That the object represents W ⊗ Dᵏ, and that the faces are restrictions of `boundary_incl`, is argued, not checked. Not yet: a typing theorem for all k at once |
| `GlobeTensorGeneral.v` | W ⊗ Dᵏ for every k at once, in the kernel (any definitions that leave BREP's ∀ and leg alone): `tensor_typed_every` (W ⊗ Dᵏ : ⋆ for every object W of every context), `boundary_typed_every` (W ⊗ ∂Dᵏ, k ≥ 1), `read_typed_every` (any model of the globe, i.e. a k-cell with its boundary between maps W → C, read as a map W ⊗ Dᵏ → C), `proj_typed_every` (W ⊗ Dᵏ → W, through the disk of iterated identities, `idsub_ok`). The declaration is the disk context Dᵏ⁺¹, so positivity and well-formedness are proved by induction on k. Not yet for every k: `face` and `boundary_incl`, which need the generic model's constructors (BrepDerived.cell_ctor_any) typed at every level |
| `Gap.v`, `GapMarkExamples.v` | chapter 8's gap mark mix(P|Q) (spec 08 §8.1) as the mark `mix lo gap hi` (Syntax.v): on a multimap ⟪x₀ … x_{n−1}⟫ → Z, P = inputs lo..gap−1, Q = inputs gap..hi−1. In the judgment it comes only from the context's marks, like scheme marks, with the substitution, weakening, duality and unfolding cases. `Gap.v` is a draft, not part of the judgment: the closure clause (planar substitution into a slot), over a view of the multimap names. It has no source clause: the spec derives it, and the earlier "some input grpd_1" form is refuted (regression test `source_refused`: a variable with no declared mark gets none, whatever its inputs). Not yet: those clauses in the judgment (they need a hook for multimap names and their substitution lemma), the target clause (linv_p), cells and evidence |
| `HookExamples.v` | a small test kernel with a hook, a former with a premise, and both theorems for it |
| `Fuel.v` | fuel computed from the term: if each former has a rank that bounds its premises (`ranked`), `fuel_for G t` bounds the premise nesting of every derivation, so that fuel decides typing (`fuel_decides`) |
| `Brep.v` | spec 09 §9.3, BREP at Φ = X_i (R2): names and records for ∀, the leg, Λ, β, the generic model's operations and their β (also at an entry X_j → T into a fixed object T, such as a structure map: `b_op_fix`, `b_op_fix_beta`), Λ on cells (a lift) and its comparison, at level 1 and at every level (an L-cell between maps W → ∀, with its whiskering coherence `whisk` built from variables; defined at every level, exercised by the kernel examples up to level 4 (Λ) and 3 (β), and that `whisk` is a valid coherence at every level is not proved, which matters for completeness only); instantiation, the generic model, and positivity for unbased sorts, operations and cells into a sort from a sort or a sort-free object, with `inv` on cells and on operations out of a sort; based sorts (a sort X followed by its structure map p : X → B, B a parameter), operations into a based sort with their companion c;p ≅ S(!);d♭ marked `inv` (the base part d♭ is read off the companion, and the context premise checks it), operations into a fixed object (a parameter) with such a companion (accepted by positivity; their generic-model operation is built for a sort source, `b_op_fix`), and `inv` on an operation from a based sort into a based sort or a fixed object, whose formation rule then requires an `inv` base part; 2-cells r : a ⇒ b between two such operations into a based sort or a fixed object, out of a sort-free source or a based sort, with their companion r° written as the square (r ▹ T(!)) ∗ b° ≅ a° ∗ (S(!) ◃ β♭) (spec §9.3's r° : r ▹ T(!) ≅ β with β := a° ∗ (S(!) ◃ β♭) ∗ b°⁻¹, without the inverse), and `inv` on such a cell when β♭ is `inv` (a formation premise read by the mark judgment, with no evidence route and no shortcut for `grpd_k` or `trunc n` bases; the spec's form, not the refusal of every such cell). β♭ ranges over terms in the parameters only. The generic model's constructor at these cells into a based sort, from a sort-free or a based source, is BrepDerived's `cell_ctor` (typed, and inv, in examples); at cells into a fixed object and at r° it is not built. Fixed objects and bases are parameter variables; that loses nothing, by instantiation. Every rule ends with the premise that its result is well formed, so `result_typed` holds by construction; that this premise follows from the others is not proved, which matters for completeness only. Not yet: the generic model's constructor at a cell entry whose boundaries are not entries (cells between entries, of every level, are derived in `BrepDerived.v`), cells into a based sort or a fixed object of level above 1, or between boundaries that are not operations, the constructor at a companion r° and at a 2-cell into a fixed object, the generic model's operation at an entry into a fixed object from a source that is not a sort, `acc` sources, multimap entries, `ps`/`grpd` marks |
| `BrepNatural.v`, `BrepResults.v`, `BrepFuel.v` | BREP's two obligations and its ranks |
| `BrepDerived.v` | derived, untrusted terms: the generic model's constructor at a 2-cell entry between two operation entries (whiskered by the leg at a sort source), Λ on cells of β_u ; r ; β_v⁻¹; and at a cell entry x of any level between entries, by one recursion, Λ on cells of β_{s x} ; G x ; β_{t x}⁻¹, where G is the conjugation coherence, suspended and made functorial in its middle cell (x whiskered by the leg at a sort source). Defined at every level; typed in the kernel at levels 1 to 4 |
| `FunPasting.v` | Functorialisation (`fun_at`) at a locally maximal variable sends pasting contexts to pasting contexts (`fun_pasting`, by induction on Finster–Mimram's derivation: the step that made the variable is followed by one more `pse` and a `psd`), the next variable is again locally maximal (`LM_next`), so `fun_iter` keeps pasting (`fun_iter_pasting`); suspension keeps local maximality two places up. Hence the contexts of `Q k j` and `Lw j`, the coherences used by `cell_ctor_any`, are pasting contexts at every k and j (`Q_pasting`, `Lw_pasting`). Not yet: their fullness (the boundary conditions), which is the next step towards typing `cell_ctor_any` at every level |
| `HRUnitPaste.v` | The three-head paste of `notes/hr-without-a-rule.md` §2 (S96), checked: the (HR) boundary of the unit law ρ_f over the cylinder of (x, y, f) is filled by N (naturality of the unitor, substituted at the square s_f), B₁ and B₂ (heads over chains), composed by reassociations and whiskerings in the hom; no head is taken over the cylinder (`hr_filled`). Each head types over its base context (`N_typed`, `B1_typed`, `B2_typed`). The (HR) type is not one coherence over the cylinder (`hr_not_one_head`), and the paste without B₁ is refused (`hr_needs_B1`). At one-input maps all heads are plain CaTT coherences; the multimap case (heads of (SLOT-coh) with `nest` and `unit` at several inputs) is not checked here |
| `BrepExamples.v` | ℕ, S79's composite, derived η, lifts, generic operations, a loop on a point, Λ on cells at levels 1 and 2 with their β, and refutations, in a kernel of DES and BREP; ℕ, zero, the tensor μ(X, m : ⟪U,V⟫ → X) with its Λ, and the loop, path and sort-source cell constructors, and cell constructors at levels 2 to 4 (levels 2 and 3 also at a sort source, with their `inv` marks), again in `Names.v`'s kernel |
| `ObjectGrades.v`, `ObjectGradesExamples.v` | the kernel's object hook for `grpd_k` (R7): one recursion over object terms, whose BREP case gives initial algebras the grades of their source parameters (at least 1, as in (O-init-g)/(T-init) in Brep.v's positive fragment); stability under substitution and unfolding, given the same for the extra (FULL) cases; examples (ℕ over A, nested, ℤ-like with an `inv` successor, and an `inv` zero that is refused). No axioms |
| `ObjectHook.v` | the kernel's one hook: object grades with FULL's object case as `extra`, and FULL's and SUB's cell verdicts joined; `kernel_stable` (hook_stable) and the two halves of hook_natural, for any kernel whose names include BREP, FULL and SUB. No axioms |
| `ObjectHookExamples.v` | a kit with a named ⊤, BREP, FULL and SUB using that hook: hook_stable and hook_natural for it, a term marked by both FULL (ps) and SUB (inv), and a FULL grade reaching BREP's recursion. The theorems give stability and naturality, not soundness of the marks: an instance must choose as_full, as_sub and is_top correctly |

To add a former, add its name and its record, and prove two things about it:
that its rule commutes with unfolding definitions (`natural`), and that its
result is a well-formed type when its premises hold, in every kernel that
contains it (`result_typed`). `Names.v` does both for (DES), using
`DesInterfaces.v`. Nothing else has to be proved again. If the result is well
formed under the arity's own marks, `result_typed_top` gives the second proof.

A kernel is a value of `formers`: the rules, an optional hook that gives marks
to terms because of a former inside them, and evidence, a function that gives
inv and ps marks which a derivation supplies for terms of a context. With
`no_evidence` the kernel uses only the marks it finds itself. The hook reads
the instance of a term at the occurrence, so in a premise it sees the arguments
in place of the parameters. It owes `hook_stable` and `hook_natural`: its marks
survive substitution and unfolding. Evidence may change under these operations:
the theorems go from one kernel to a larger one, and ask that a mark given by
the first one's evidence holds for the resulting term in the second.
`HookExamples.v` proves the obligations of the hook for a small kernel, which
has no evidence. Its example with evidence only runs the checker. The
obligations about evidence are proved only for kernels without evidence
(`plain_good`); no kernel with evidence has been shown to satisfy
`evidence_good` yet. The present kernel has no hook and no evidence.

The general theorems are about a world w. `top ms (len G)` is the world of a
context G whose variables have the marks ms, and the definitions in `Names.v`
use it.

The checker takes fuel, which bounds how deeply premises are nested.
`kernel_typed_decided` proves that `kernel_fuel G t`, computed from the
context and the term by `Fuel.v`, decides typing. A new former with premises
gives its name a rank and proves that its premises are bounded by the rank plus
the bound of its index.

The extracted checker accepts formers and opaque definitions in its operation
certificate mode:

```sh
./cattexp-reference --operations fixtures/nested-operations.txt
```

The file starts with the ordinary query line, an optional pair of expected
mark flags on the next line, and the number of ambient annotations followed
by their rows. An empty line in place of the mark flags asks for typing
alone. Item rows start at ID zero. `5 KIND NAME ARGS...` applies a head.
Kinds 0 through 3 are left inverse, right inverse, left cancellation, and
right cancellation. `NAME` is one less than the dimension of their input cell.
Kind 4 names an opaque definition by ID. A row `6 NAME HEAD BODY INV PS
ANNOTATIONS...` makes a definition from an earlier interface and body. Each
annotation is a triple of level, mark kind and grade. Application arguments
are listed by decreasing level, as for coherence rows.

### The kernel without marks, with formers

`Core/` is the kernel that replaces `Kernel/` (`notes/port-scope.md`, "Kernel without marks"). It has the type t ≡ u and no judgment on marks. No axioms.

| File | Content |
|---|---|
| `Syntax.v` | types ⋆, t → u, t ≡ u and declared types (`tformer`, for multimap types); terms are variables, coherences and formers with closed indexes; the laws of substitution |
| `Typing.v` | the judgment for any table. A row is premises (closed judgments about the index), an arity and a result. Its own arity and result are premises too, so a row that is not typed makes no term. The checker, with soundness; completeness is not proved |
| `Subst.v` | substitution for every table, with no condition on its rows, and that the type of a typed term is a type |
| `SurfaceTheory.v` | T_≈ of `notes/surface-faithfulness.md` §1 over any table: the rules of `Typing.v` and conversion along ≈. The clauses are a parameter: any relation between terms in context, closed under substitution (`instances`). So is the condition on two indexes of a former that are related argument by argument. Substitution preserves typing in T_≈ (`sf_tm_subst`), the type of a typed term is a type, a context may be changed along a step, and ≈ is stable under substitution on both sides. The clauses themselves, and conservativity over T, are not in this file. Still to be settled: clause (ii) uses ≈ in its conditions, and `instances` allows substitutions that are not typed in T_≈ |
| `Cells.v`, `CellsTyped.v`, `CellsNatural.v` | the shapes that the rules for ≡ are stated with: the generic cell of a type and its poles, composites and units, the context of a varying cell, the context of inverse data. They are typed, over any table whose side conditions accept composites and units, and a map of tables commutes with them |
| `Side.v` | the pasting check and the Gray side condition, read through the pure syntax of `Syntax.v`, and that composites and units pass them in every dimension. No side condition or mark judgment that reads marks is among its dependencies: the shapes of composition and identity are in `DesArity.v`, not `DesHeads.v`. The old `Syntax.v` is there, and defines `mark`, but at `Empty_set` there is no former whose index holds marks |
| `Pure.v` | a typed coherence is pure all the way down |
| `Maps.v` | maps between tables: every former goes to a term over its arity, a coherence to a term, and arrows may change direction from a given dimension on. If each image has the announced type, derivations go to derivations |
| `Definitions.v`, `Registry.v` | opaque definitions, and lists of them that are checked one after another. Unfolding all of them is a map of tables, so they are conservative (`registry_conservative`). The table has to satisfy `natural`: its rules do not see definitions |
| `DualCoh.v` | the duality D (every cell of dimension ≥ 2 reversed) on coherences, for any table with the Gray side condition, from `GrayDual.v`. It is the coherence half of D as a map of tables. The images of the coherence rule for ≡ are the next row |
| `ContractDuality.v` | D sends every typed term of the table with the coherence rule for ≡ to a typed term (`kernel_dual_ok`), with nothing assumed. For a table with more formers it asks for their images, and that the image of a declared type is a declared type (`dual_ok_tm`; `dual_ok_ctx`, `dual_ok_ty` and `dual_ok_sub` for contexts, types and substitutions). Both t → u and t ≡ u are reversed between cells of dimension ≥ 1. `ContractDual.v` defines the images: refl to refl and \|c\| to \|D c\| literally (`dual_refl`, `dual_arrow`), any other coherence to the coherence over the same Δ with what is left in the order of the dual pasting context, and inverse data to inverse data with the two inverses exchanged. The parts of the proof: `GrayDualRaw.v` and `ContractDualSide.v` (the side condition holds for the dual), `ContractDualRow.v` (the first form), `ContractDualCells.v` with `DualShapes.v` (composites and units), `ContractDualImages.v` (the second form, (coh-β) and (eqv)). In (coh-β) and \|eqv\| ≡ t the image is the comparison cell turned round by induction, so D(D t) is not literally t there. That D is an involution up to ≡ is not proved |
| `ContractOrder.v` | The labels and the listing of what is left choose nothing: two accepted indexes of the first form over the same Δ and A have the same Γ₀, the same κ and the same A[κ] (`contraction_unique`). `PasteRigid.v` has the fact about pasting contexts it uses: a renaming between two of them that keeps the ends of arrows is the identity (`pasting_rigid`) |
| `ContractPaths.v` | \|c\| ≡ coh t → u for the cell c = coh t ≡ u of every pure coherence in the coherence case (`path_ok`), and \|refl_x\| ≡ 1_x between objects (`path_object`) |
| `ContractDualityExamples.v` | D computed on the examples of `ContractExamples.v`, and typed again by the checker; what is refused in the old order or the old direction |
| `Cones.v`, `Fillers.v`, `FillersExamples.v` | the context of cones over a pure diagram, and the premise (FIL) of spec §5.4.2 for composite boundaries: `table_ok` (purity, and exactly the heads that occur, each once) with `table_premises` (each entry typed over its own cone), and that unfolding definitions keeps them (`premises_kept`). The diagram has no labels yet. No theorem says that a cone context is typed; a rule has it as a premise, and the examples check it |
| `Shared.v` | a checker for certificates in which each context, type, term and head is written once and checked once in each context where it is used. An accepted certificate gives a derivation, for any table (`accept_sound`), and with definitions a checked list as in `Registry.v` (`check_certificate_sound`). Comparing two types still walks the unfolded terms |
| `SharedProduce.v`, `SharedExamples.v` | a producer of certificates, not trusted and with no theorem, and accepted and refused certificates. No program outside Rocq writes this format yet; `kcheck` writes that of `Kernel/Shared.v` |
| `Dag.v` | certificates for (coh): a certificate accepted by the pure-CaTT checker of `DagGray.v` is a derivation in every table with the side conditions of `Side.v` (`check_scheduled_gray_core`). No mark table is read. It certifies pure terms over pure contexts; a coherence with another former in its substitution follows from the generic instance by `Subst.v` |
| `Contract.v` | the coherence rule over contexts with cells of type ≡ (`notes/invertible-cells-by-coherence.md`): its two forms with (coh-β), and (eqv), as rows. These are the only rules for ≡. The index lists the contracted cells and what is left, in any order; the row computes Γ₀ and κ and compares, and that κ is a substitution is a premise. The Gray side condition is read on the contracted type |
| `ContractInduction.v` | induction on ≡ as one instance: over any context, for a : B and any type of cells A with any formers in it (`ind_ok`). At refl it is joined to the pattern at d, the composite of the one cell d, not yet to d itself (`ind_at_base`). It asks two closed facts about the shapes of A and B |
| `ContractInverse.v` | t ≡ u for every pure coherence in the coherence case (`pure_eqv_ok`), the arrow \|c\| : a → b of c : a ≡ b (`arrow_ok`), the cell eqv(t; …) : a ≡ b from a left and a right inverse (`eqv_of_ok`), and \|eqv(t; …)\| ≡ t (`eqv_arrow_ok`), for every type of cells in every context. The two about \|c\| ask for refl at the generic cell of the shape. `ContractEvery.v` supplies it |
| `ContractNatural.v`, `ContractTable.v`, `RegistryExamples.v` | the coherence rule does not see definitions: contraction commutes with every map of tables that keeps directions (`contraction_map`), and a row computed from unfolded data is the unfolded row (`coh_natural`). So `natural` holds for the table with these rows and any names for definitions, and lists of definitions are conservative over it; a checked list, with refused ones |
| `ContractExamples.v` | the examples and refusals of the note, both forms, interchange with one invertible factor in both directions, and the two closed facts for all shapes up to dimension 6. `induction` and `arrow_of_cell` use them, so they are for types of dimension ≤ 6 over tables whose other formers are heads without premises (`table_with`). For every dimension and every table with the rows: `InductionEvery.v` |
| `ContractShapes.v` | the two closed facts for every type of cells, in every dimension (`refl_every`, `pattern_every`): the general shape has m levels of → and then k levels of ≡, and its context contracts to the disk of dimension m. Also the composite of one cell is joined to the cell (`unit_every`) |
| `InductionEvery.v` | spec Proposition 3.3.1 with no bound: induction at any type of cells over any context, for every table with the rows of the rule (`J_ok`), and its comparison cell ind[a, refl] ≡ d (`J_comp_ok`) |
| `ContractLater.v` | induction on c : a ≡ y with any later variables that depend on y and c, as one instance of the rule (`later_ok`) |
| `ArrowLaws.v` | operations on cells of type ≡ and their arrows that commute with every substitution, and the unit laws f ; \|refl\| ≡ f, \|refl\| ; f ≡ f and \|refl\| ≡ 1 in every dimension. Their Gray side condition is in `DesUnitLaws.v` |
| `SameArrow.v` | Lemma E: for c, c′ : a ≡ b, a cell \|c\| ≡ \|c′\| gives c ≡ c′ (`same_arrow`), over any type of cells that arrows live over. It uses (eqv). The cell c ≡ c′ is not shown to lie over the given cell (Lemma E⁺) |
| `ContractEvery.v` | all of this for the kernel's own table, for any type of names of definitions, with no hypothesis left: refl, induction with its comparison cell, \|c\|, (eqv) and \|eqv(t)\| ≡ t, Lemma E. Induction and Lemma E also in the table with a list of definitions none of which has the name of a rule |
| `DagExamples.v` | a certificate for 1_f carried into a derivation |
| `Multimap.v`, `MultimapExamples.v` | chapter 8, first part (port N9): the list former ⟪S₁ … Sₙ⟫, planar substitution at a slot, and (SLOT-coh) over planar contexts of objects and nodes at a cell type of dimension 2, as rows; planar substitution and (SLOT-coh) in any context (`psub_ok`, `slot_ok`), with checked and refused instances (interchange, fullness, distinct nodes, list objects as one input, agreement with L's composite). Not yet: labelled cells, directed cells on the spine, higher dimensions, gaps, \|c\| at a gap, mix |
| `PlanarCoh.v`, `PlanarCohExamples.v` | the planar case of the one coherence rule (spec ch. 8, §8.1): heads of §8.1 checked before contraction, ≡ between objects refused (P4), ≡-entries between multimaps contracted by `contract` at the labels the term displays, then `slot_side` on Γ₀ and A[κ]; the type may be ⇒ or ≡ (equal forests). `planar_ok`: an accepted instance is well typed in every table with these rows. Not yet: the general form and (coh-β), directed cells, dimension 3, gaps |
| `PlanarRule.v`, `PlanarRuleExamples.v` | the planar case as an instance of the one coherence rule of `Contract.v` (spec ch. 8 §8.1): a table with the rule and the multimap heads, no separate (SLOT-coh) row; the rule's head check lets the list former and planar substitution through, and its acceptance test is globular_accept or `slot_side` on (Γ₀, A₀). Contraction, the second form, (coh-β) and refl come from `Contract.v`. Examples: a node equal to a composite, interchange, ≡ between objects now accepted, the ordinary composite, (coh-β) at a planar pattern. Not yet: planar substitution as a coherence, the input word with cells in gaps, dimension above 2 |
| `PlanarTree.v`, `PlanarTreeExamples.v` | composition of multimaps as a coherence (spec ch. 8 §8.1): `total` reads a linear tree with one root off a context of objects and nodes; the operation case at (X⃗ ▸ Z) asks for its leaves and root; `value` reads coherences of the operation case (and planar substitution) as planar trees by replacing vertices; the coherence case asks for equal trees with every node and object used. Examples: composites and the identity as coherences, two inputs, associativity, a unit law and interchange of disjoint slots with every composite a coherence, refusals with controls; cells at one vertex (`cell_case`: whiskering a cell or a vertical chain of cells by the tree), with refusals (backwards, lost node, half the chain, unused cell). Not yet: cells at several vertices (input word, gaps), the coherence case between cells, dimension above 2 |
| `Structures.v`, `StructuresExamples.v` | the first-or-last rule as stated in `notes/reviews/sheet-section-6-draft-check-2026-12-23.md` §4, stage 1, one family for both directions with the direction in the name: (form) U_i, (gen) υ_d, (lift) [σ] with its cell at each operation, (unit) [υ] ≡ 1, (nat) nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ] for any map c : S → T over any signature of the fragment and any morphism h, and (nat-β) nat_c(1_σ) ≡ the coherence cell. Naturality at cells is derived from (shape) (§2 there), so it has no row. Signatures: carriers and one-source operations S → T with S and T a carrier or an object over Γ (the covariant grammar cut down to X \| K); first asks for carrier targets (a target over Γ needs the displayed base, not encoded), last for carrier sources. Of the program for h_u only the base cases arise (h_d at an entry, the identity over Γ). Examples: P ⊗ ℕ (first), A × B (last), (nat) at s and at s ; s over (X, z, s) and at p over (X, p : X → A), which has no first structure, (nat-β) at s, and refusals: a target over Γ for first, a constant source for last, a source outside the grammar, the second name of (nat), the sides of a lift cell swapped. No theorems by `by_row` yet; examples only. Not yet: cell entries, multimap entries (several sources, one linear for last), other covariant and linear expressions (limits, cotensors, μΣ′, S ⊗ K, K × S, N ×_P S, \|S\|), the base of a first signature, formers and opaque definitions inside a signature, (unit) at the lift cells, the pasting and (nat) clauses for h_u, ⊤, operations with no source, stability under substitution in Γ, the derived results (nat_d(h) ≡ h_d, Lemma U) |
| `Structures.v`, `StructuresExamples.v` | the first-or-last rule of `spec/kernel-summary.md` §6, one family for both directions with the direction in the name: (form) U_i, (gen) υ_e, (lift) [σ] with its cell at each operation and cell entry, (unit) [υ] ≡ 1, (nat) nat_c(h) at any map c : S → T and any cell c : u → v or u ≡ v between maps, over any signature of the fragment and along any morphism h, with the type c[σ] ; T(h) ≡ S(h) ; c[τ] or mv(c[σ] ▹ T(h); h_u, h_v) ≡ S(h) ◃ c[τ], and (nat-β) nat_c(1_σ) ≡ the unit cell. Signatures: carriers, one-source operations S → T and cells between maps, with S and T a carrier or an object over Γ (the covariant grammar cut down to X \| K), and cell ends that are operation entries or over Γ; first asks for carrier targets (a target over Γ needs the displayed base, not encoded), last for carrier sources. The type of a morphism: h_d at an entry, refl over Γ, ▹, ◃ and mv as coherences of `Contract.v`. Examples: P ⊗ ℕ (first), A × B (last), P ⊗ ⟦D¹⟧ (first, a directed cell entry, with its lift cell, (nat) in a context checked by hand, and (nat-β)), the path object (last, a cell entry of type ≡, with its lift cell, (nat) and (nat-β)), (nat) at s and at s ; s over (X, z, s) and at p over (X, p : X → A), which has no first structure, (nat-β) at s, and refusals: a target over Γ for first, a constant source for last, a source outside the grammar, a cell entry with a composite end, the second name of (nat), the sides of a lift cell swapped. No theorems by `by_row` yet; examples only. Not yet: cell ends other than operation entries and terms over Γ (the clause at composites and coherences, one coherence per position, and nat_u(h) in the program), cells of dimension ≥ 3, multimap entries, μΔ′ and ∀Δ′ expressions (limits, cotensors) and the linear N ×_P X, the base of a first signature, the grpd_k datum on a carrier of a last signature, formers and opaque definitions inside a signature, (unit) with f ≠ 1 and at the lift cells, structures in multimaps and (shape), operations with no source, stability under substitution in Γ, the derived results (nat_d(h) ≡ h_d, composites, uniqueness) |

**Adding a former.** One file per family, `Core/<Family>.v`:

1. An inductive type of names, with a boolean equality and its soundness. What varies without bound goes in the index (`Data`: contexts with labels, types, terms, substitutions), numbers go in the name.
2. A function from names and indexes to `option (row K)`, over any `K` with an injection of the names into it, as `coh_rows` (`Contract.v`). It matches the exact shape of the index and returns `None` otherwise. Every part of the index that the rule needs to be typed is a premise. The arity and result of a row are checked anyway.
3. What a rule asks of an argument, that it is invertible for example, is an entry of the arity (c : a ≡ b, d : \|c\| ≡ t), never a premise. Labels are only read by the function that computes the arity.
4. For a declared type, the same with `type_row` and `tformer`.
5. Theorems that the rule holds in any context, by `by_row` (`CellsTyped.v`), and examples with refused terms.

Substitution, uniqueness of types and the checker then hold with nothing to prove. The table of the whole kernel will take the names of all families as one sum type.

Missing against the sheet: multimap motives, and closed constants in the context and type of a coherence (§2).

The Gray condition as programmed (`GraySupport.v`) has no coherence case between objects. It is stricter there than the sheet, where 1_x over the context x is in the coherence case. 1_x is accepted there in the operation case.

### Naturality cylinders (port part R4, in progress)

`Naturality/` computes the naturality cylinders that the cone rule at X_i
needs, as functions on closed data (Agda: `CaTTExp.Naturality`). Nothing about
them is proved yet: the typing theorems are the next step. The `*Test.v` files are
evaluated checks (`vm_compute`), which the build reruns.

| File | Content |
|---|---|
| `Glue.v` | discs, composites of two discs glued along a k-cell (`comp`), the whiskers `rw`, `lw` and their types |
| `Cylinder.v` | selections, cylinder data, the source actions, `cyl` (t↑), the ends `a_end`, `b_end`, `cyl_ty`, the cylinder context `cyl_ctx Kf Q Y` and the generic datum `gen Y` |
| `DimOne.v` | the filler family `k1` for coherences of dimension 1: the ladder over a chain, with `fill` between 1-cells of equal path. Its typing is checked by evaluation on the lengths below, not proved |
| `GlueTest.v` | composites under the CaTT and Gray side conditions; Q↑Y well formed on discs |
| `DimOneTest.v` | by evaluation only: `k1` accepted with type exactly `cyl_ty` on chains of length ≤ 3 (CaTT) and ≤ 2 (Gray) for every up-closed selection, and t↑ typed for composites in a chain |
| `Lid.v` | in the kernel with (DES): the lid of a 1-cell along an inv cylinder with its filler, in both directions (`mark-schemes.md` §9.6, Lemma F at m = 1; port part R10) |
| `Triangle.v` | a tool that builds 3-cells by rewriting vertical composites, and with it the triangle cell τ : u ; λ′ ≅ ρ ; u |
| `LidTwo.v` | Lemma F at m = 2: the lid of a 2-cell and its inv filler, with typing and mark theorems over the generic context. Checking it takes about a minute |
| `TopFiller.v` | the filler family `top_filler` for the action of a term on one cell, in every dimension: one coherence when Q↑Y is a pasting context, and written out for whiskers and vertical composites. Checked by evaluation, not proved |
| `TopFillerTest.v` | by evaluation only: its fillers accepted with type exactly `cyl_ty` for composites of discs up to dimension 4 (also with the boundary selected from a lower dimension up), and for an interchanger, which needs a mark |
| `Named.v` | cells made with opaque definitions, the action of a long composite of 3-cells on a cell as one term, and suspension of kernel terms |
| `LidThree.v` | Lemma F for 3-cells: the definitions, as a table in which each entry uses earlier ones. The quick entries are checked here |
| `LidThreeCheck*.v`, `LidThreeTyped.v` | not in the build; `./slow-checks.sh` runs them after a build and takes some minutes. The other entries, and the theorems: the lid of a 3-cell over an inv cylinder on the boundary of the 3-disc, and its inv filler |


`StrictCell.v` defines cells and transport along chain maps.
`StrictTypedMap.v` proves this transport for cellular substitutions.
`StrictClosureReconstruct.v` proves that closed support determines a
cell in a pasting context. `StrictHomAttachment.v` constructs the total
cell by verifying the per-hom rows under each pasting extension and
combining them with the tensor boundary law.
`StrictSoundness.strict_soundness` proves that every pure derivation over
a pasting context denotes a cell of the strict model for the variable-form
Gray side condition.

What these theorems do not say:

- `strict_soundness` covers the pure theory only, in a context that is itself a
  pasting context. It says nothing about formers.
- That the side condition is the one of the Agda development is checked by
  replaying verdicts, not proved.
- `trunc n` is not a mark of the kernel, because the spec defines it by its
  filler. In the replays an ambient `trunc n` is written as the groupoid mark it
  entails. The mark `linv_p` of the spec has no clause.
- `Base.v` identifies the pure theory with the kernel without formers. That a
  pure derivation is also one of the kernel in `Names.v` is not stated, because
  the two use different types of names.

`Print Assumptions` reports no global axioms for the core and symbolic
checkers, mark substitution, the CaTT certificate and typed mark
checkers, the kernel with formers (soundness, completeness, substitution,
presupposition, unfolding of definitions),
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

`Surface/` checks parts of `notes/surface-faithfulness.md`, over the kernel of `Kernel/Typing.v` with any table of formers. Nothing in `Kernel/` depends on it. No axioms.
- `Words.v`: composites, whiskers and identities as raw coherences in every dimension, their dimensions and their behaviour under substitution, and the equations (A), (U) and (D₀). That the composites are typed is proved in `CompositesTyped.v`, and checked for 13 small cases in `WordExamples.v`.
- `Composites.v`: two disks glued along a k-cell are a pasting context, the faces of the generic composite are parallel, and the substitution given by two cells that meet is typed. The judgment is a parameter, and the side condition is a hypothesis.
- `CompositeSide.v`: the Gray side condition for every generic composite, in every dimension (`composite_side`). It computes the support of each face: it is a boundary of the glued disks. So a composite is always an operation, and from dimension 2 on its two faces do not have the same value.
- `CompositesTyped.v`: `comp_wf` and `comp_ok`. The composite of two typed cells along a k-cell is typed when the k-target of the first is literally the k-source of the second, one of the two has dimension k + 1, and both have dimension > k. This holds over every signature whose constants have closed, typed types, and in the kernel with every table of formers: a composite has no former in its context and type, and there the kernel's side condition is the Gray one (`bare_side`). Each cell is asked to be typed with its whole boundary; over a signature this follows from the cell being typed (`wf_cell`).
- `Equivalence.v`: ≈ and T_≈ of §1. A step rewrites by (i), (i′) or (ii) in every argument at once, and is stable under substitution. T is contained in T_≈, and conversion holds along ≈. "The same value in V_∞" is a parameter, and so is `comparable`, the condition on two indices of a former (literal index contexts and filler tables, and the condition of (BREP-cone)). That substitution preserves typing in T_≈ is not proved here; for the kernel of `Core/` it is in `Core/SurfaceTheory.v`.
- `NormalForm.v`: the normal form (NF′) of words over atoms, computed by structural recursion. `nf_equal`: words that are equal by (A), (U) and (D₀) have the same normal form, in every dimension. A block needs a whisker on both sides. Clause (ii) is in `TrivialCoherences.v`. `WordTerms.v` connects the words here to the raw terms of `Words.v`.
- `NormalFormSound.v`: the converse, for typed words over a typed globular signature. `equal_iff_nf`: two typed words are equal by (A), (U) and (D₀), through typed words, exactly when they have the same normal form. A composite counts as typed when the faces it is glued along have the same normal form. Typed words fit (`typed_fits`), have typed faces and satisfy the globular equations. `WordExamples.v` gives a signature that meets the hypotheses.
- `WordTerms.v`: the words of `NormalForm.v` as the raw terms of `Words.v`. The face of a raw composite is the composite of the faces, literally (`raw_face`). A word is a typed term exactly when its composites meet literally, over a signature (`words_wf`) and in the older kernel with marks, `Kernel/Typing.v`, with every table of formers (`words_ok`). Here a word is one whose composites have factors of dimension ≥ 1 (`composites`). This leaves nothing out: every word of `Words.v` is the reading of such a one (`word_raw`). Different words are different terms (`raw_injective`). Over a context whose types are words, words that are equal by (A), (U) and (D₀) through typed words have the same normal form (`equal_words`, `equal_words_ok`). In these two theorems every atom is a variable, so no constant, former or other coherence occurs in the types or the words. `words_wf` and `words_ok` allow other atoms. The words are composites of arrows only: cells of type ≡ and mixed whiskers, which clause (i) of the note also covers, are not there. The converse is not claimed for literal typing. `WordExamples.v` has a context with a composite face that satisfies the hypotheses.
- `TrivialCoherences.v`: clause (ii) for words over atoms. Some atoms are marked trivial, with equal faces, and a new law replaces each by the identity on its source. `equal_iff_clean`: two typed words are equal by (A), (U), (D₀) and this law exactly when their normal forms agree after every trivial atom has been replaced. Atoms are compared literally, where the note compares their arguments up to ≈.
- `Index.v`: Lemma N of §1.1, from the existence of typed lifts as a hypothesis (`lift_typed`). For pure contexts this is (P). For others it also contains the note's step on boundaries that are not pure. The normal form of an index is an index with the same boundary values (`nf_ok`), and equal boundary values give the same normal form (`nf_unique`).
- `Collapse.v`: the collapse lemma of §3.1, from (P) as a hypothesis, for one contracting cell (`collapse_cell`) and for the data of one finite shape at a time (`collapse_shape`), so for each finite stage of an invertible cylinder, but not for the kernel's `inv`. It proves that a substitution of T is a pure one followed by one that puts the atoms back. The list of atoms exists (`list_exists`), by recursion on the substitution. It covers every table in which the type of a typed term is a type (`presupposed`), with no bound on dimensions and no condition on shapes. Tables with (DES) are covered when they meet that condition, as the kernel's do by `Kernel/Presupposition.v`. The rules for ≡ (refl, ind, path) are not in this kernel, so nothing here is about them.
