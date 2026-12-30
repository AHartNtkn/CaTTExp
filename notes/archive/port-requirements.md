# What a port of the CaTT formalization should include

**Archived 2026-12-22.** The port was merged and meets these requirements, apart from the independent review of its statements. The live plan is `port-scope.md`.

*Thread "Compare Agda, Rocq and Lean ports" (PORT), 2026-12-22. Ledger row S80. There is also a [Claude Doc](https://claude.ai/artifact/3ExCd5ASz9KGLphAfHvGoD). The trial in [archive/port-comparison.md](port-comparison.md) recommends Rocq; this note covers the contents of a port, and the [state of the Rocq port and the work it still needs](#status-of-the-rocq-port-and-work-still-needed).*

Port the stable part of the kernel and its verified checker: about 28,000 of the roughly 380,000 lines of Agda. Another 21,000 lines, the binding formers and the closed structure, should wait because their rules are still changing. The rest stays in Agda as the research record.

|  | What | Agda lines today |
| --- | --- | --- |
| Port now (under way in Rocq) | Core theory, side condition, marks, certified checkers, operation symbols, soundness in the strict model | about 28,000 |
| Port when the rules settle | Limits and initial models (BREP), full and wide sub-objects (FULL, SUB), descent, chapter 8 | about 21,000 in the integrated kernel, plus separate developments |
| Leave in Agda | Superseded designs, counterexamples, generators and their output, semantic studies | about 330,000 |

The recommended target is Rocq, after a trial in Rocq and Lean ([comparison](port-comparison.md)). The contents would be the same for any assistant. Line counts come from following the imports of the modules named below. In the trial, the ported text was less than half as long.

## Background

The system is a small type theory whose types are the cells of weak ω-categories. It extends CaTT ([Finster and Mimram, 2017](https://arxiv.org/abs/1706.02866)). It has contexts, types, terms and substitutions, and one main rule: a *coherence* fills any type over a *pasting context* that passes a decidable *side condition*. Terms are equal only when they are syntactically identical, so there is no conversion checking.

Our version changes three things:

- **Side condition.** Interchange of cells across objects is directed, so the test is computed with integer chains instead of sets of variables.
- **Marks.** A variable can be declared invertible, and a judgment works out which terms inherit that.
- **Formers.** Limits, initial models, sub-objects, descent and a tensor product are added on top.

The formalization proves facts about these rules, and it contains a checker that is proved correct. The [specification](../../spec) says what the rules are, starting with the [one-page kernel summary](../../spec/kernel-summary.md). Port from the specification, and use the Agda to see how each proof goes.

## Port now

The parts are in dependency order. The trial has plain-CaTT versions of most of parts 1, 3 and 4 in [archive/port-trial](../../archive/port-trial), to use or rewrite. Parts 1 to 4 give a usable verified checker for terms without formers. Parts 5 and 6 can proceed alongside part 4. Module names are relative to [archive/agda/src/CaTTExp](../../archive/agda/src/CaTTExp), and each line count excludes modules already counted above it.

| Part | What must be defined and proved | Start from | Lines |
| --- | --- | --- | --- |
| 1. Core theory | Syntax, pasting contexts and typing, with the side condition as a parameter. Substitution, weakening, suspension, uniqueness of types and presupposition. A checker proved sound and complete. | `Syntax`, `TypingWith`, `Subst`, `Weakening`, `Suspension`, `DerivedWithBase`, `CheckWith`, `Completeness` | 2,400 |
| 2. Side condition and marks | The directed side condition in its *variable form*, a fast algorithm proved equal to it, the mark judgment on terms without formers, and its stability under substitution. | `Gray/SupportG`, `Gray/CcV`, `Gray/Fast`, `Gray/MarksG`, `Gray/MarksGSubst` | 2,700 |
| 3. Shared-term checker | A checker that reads terms as tables with sharing, for any side condition and with marks. Proof that everything it accepts is derivable. The time must depend on the size of the table, not of the expanded terms. | `Dag/SoundWith`, `Dag/MarksCert`, `Dag/QEq` | 3,200 |
| 4. Runnable program | The checker from part 3 compiled to an executable that reads certificates from files. | `checker/dag_export.py` for the file contents | new |
| 5. Operation symbols | Named operations with closed arity and type, including inverses of invertible cells. Opaque definitions (constants whose type and marks are checked once and whose body no rule can see), with the proof that unfolding them is conservative. They belong to the same syntax and judgments as part 1, so they nest and combine. | `Binder/Heads`, `Binder/Des`, `Opaque/Conservative` | 4,500 |
| 6. Strict-model soundness | Every derivable term denotes a cell of the strict model, for the variable form of the side condition. This is the main evidence that the rule is right. | `Gray/CohCaseVarSound`, `Strict/G/Soundness` | 15,800 |

Part 6 is the largest and the least urgent. The checker’s correctness does not depend on it, and the Agda proof stays valid as long as the ported rule is the same rule.

Two things need care:

- **Use the variable form of the side condition.** Agda has two versions. `graySide` in `Gray/Support` is an older, stricter one, and the specification’s rule is the one in `Gray/SupportG` with `Gray/CcV`.
- **The fast algorithm must handle shared terms.** In Agda, `Gray/Fast` is proved only for the older version (ledger S77(t)). The Rocq port has a symbolic algorithm proved equal to the variable form, but its running time doubles with each level of sharing (item 4 under the status of the Rocq port).

Operation symbols are a special case of the general binder layer in Agda. In a port they can be defined directly, as one term constructor over a signature of operations, which avoids committing to a binder design now.

## Status of the Rocq port and work still needed

*Review of the branch `port/rocq` on 2026-12-22 (read at `5da50441`, plus the four commits up to `c5f804be`), covering coverage, design and speed. It takes the proofs as given.*

The port already has code for all six parts above. Its core and its shared-term checker are a good base. Three things need work before it can carry future use:

- Operation symbols and marks need to be part of the one term syntax and typing judgment (items 1 and 2).
- Large certificates need a compact way into Rocq (item 3).
- The side condition needs to be checked on shared terms without expanding them (item 4).

Items 3, 4 and 5 are independent of the rest and can start now. Do items 1 and 2 together, before adding more operations, and then item 6.

### What already works well

- The core is parametrised by its signature and side condition, so new side conditions plug in without redoing the metatheory.
- The compiled checker accepts the 779,079-entry Horiz3 query 2 certificate, which the port's README still lists as unverified. In plain CaTT mode it took 51 s and 5.7 GB. The certificate does not need regenerating: it is on the branch [`data/horiz3-certificate`](https://github.com/AHartNtkn/CaTTExp/tree/data/horiz3-certificate), with checksums and unpacking steps.
- Wide contexts are fast under the two-tier side condition. The 128-ary associator takes 0.1 s compiled and 0.8 s with `vm_compute` inside Rocq. Suspended six times, it takes 0.6 s compiled. Heavily shared terms are the problem case (item 4).
- The proof that the symbolic side condition equals the direct one at the variable form is something the Agda development still lists as open.

### 1. Put operation symbols into the core syntax and typing judgment

**Now.** `Tm` has variables, coherences and closed constants. DES operations are encoded as a coherence over the empty context (`apply_des`), with their own typing (`des_tm`) and mark judgment (`judge_des`). Opaque definitions are a third checker, `SealedHead`, which types one opaque definition applied to operation-free arguments.

**Why it matters.** The three do not combine. An opaque definition cannot appear inside another term, cannot use an earlier opaque definition, and cannot be mixed with an inverse, although spec §1.6 allows opaque bodies to use DES and earlier opaque definitions. Every later former (BREP, FULL, SUB) would need yet another copy of the checker.

**Asked for.** Add one term constructor for an operation: a name, a closed arity context (with marks), a result type, and a substitution. Use one typing judgment and one mark judgment, parametrised by a signature of operations. DES and opaque definitions become two instances. `Opaque/Conservative` in the Agda development shows the target for opaque definitions, including unfolding a whole derivation rather than only its root.

**Done when:** an opaque definition whose body uses an inverse and an earlier opaque definition checks when nested inside a larger term, and unfolds to a core derivation with the same type and marks.

### 2. Carry marks in the typing judgment

**Now.** Core typing has no marks. They are a separate list, consulted afterwards. Only the DES typing passes marks through.

**Why it matters.** Operations with marked arguments, and all the binding formers, have mark conditions as premises of typing. Adding those later would change every core theorem.

**Asked for.** Make mark premises on substitutions part of the single judgment from item 1, with the unmarked theory as the case with no marks. Prove weakening, substitution, and stability of marks under substitution for the combined judgment. These theorems exist for the core, but there are no general versions for DES typing that the review could find.

### 3. Give large certificates a compact way into Rocq

**Now.** Certificates reach Rocq as `.v` files of list literals. On the 18,794-entry DagMid certificate, compiling takes 48 to 57 s and 1.4 GB, but `vm_compute` accounts for only 2.9 s and `Qed` for another 2.9 s. Nearly all the rest is Rocq reading the literals. That cost grew linearly in tests, so Horiz3 query 2 would need roughly half an hour and tens of GB. (That is an extrapolation, not a run.)

**Why it matters.** Large certificates as theorems inside Rocq are the main reason for the port. The earlier trial (`archive/port-trial/`) checked this same certificate inside Rocq in 106 s, or 31 s with native compilation, using 1.6 GB.

**Asked for.** Encode the certificate as packed primitive strings or primitive arrays with a decoder that runs inside the checker, as the trial did. `PrimString`, `PArray` and `Uint63` keep the source small. The decoder needs no correctness proof if the theorem is about the decoded table and the query is stated separately. Please state in the README that primitive types then join the trusted base. Replacing `PositiveMap` with arrays should also reduce the compiled checker's 5.7 GB.

**Done when:** Horiz3 query 2 is a Rocq theorem, built in a few minutes with a few GB, with the independent query comparison included.

### 4. Check the side condition on shared terms without expanding them

**Now.** The checking time doubles with each level of sharing. The test is a coherence whose source is `d_k`, where `d_0 = id2(f)` and `d_(k+1) = vcomp(d_k, d_k)`, and whose target is `id2(f)`. The certificate has about 40 typing claims at every size below:

| Levels `k` | Two-tier, direct | Two-tier, `--symbolic` | `--catt` |
|---|---|---|---|
| 16 | 0.3 s | 0.3 s | under 0.1 s |
| 20 | 5.0 s | 6.6 s | 0.3 s |
| 22 | 20 s | not run | 1.2 s |
| 26 | not run | not run | 15.6 s |

The native `kcheck` takes 0.2 ms at 20 levels.

**Why it matters.** Sharing is the reason for the certificate format, and iterated constructions produce this shape.

**Asked for.** `check_scheduled_with` already accepts a verified hint, and the plain CaTT mode supplies one (`catt_hint`) from cached free variables. Please add the same for `gray_side`: compute its supports once per table entry, with a soundness proof. The port's symbolic form is a natural starting point, but its comparison must also avoid expanding shared parts. The plain mode still doubles despite its hint, so some other step walks the expanded term. The review did not find which one.

**Done when:** the test above at 40 levels checks in well under a second in both theories.

### 5. Generate in-Rocq checks for the two-tier theory

`dag_query.py --rocq` always emits `check_scheduled_catt`, the plain CaTT checker. The two-tier theory uses `gray_side`. The checker itself is generic: with that call replaced by hand with `check_scheduled pure gray_side`, the 128-ary associator passed inside Rocq. Please add a mode for it, including marks and the independent query.

### 6. Let the shared-term table hold operations

The table has entries for variables, coherences, and empty, extended and head substitutions, and none for operations. So no certificate can contain an inverse or an opaque definition. Once item 1 is settled, add one operation entry and extend the extracted checker to match. It is cheaper to do this before the format gains more users.

### 7. Smaller points

- **Rocq version.** The README targets 9.0. The branch also builds on 9.3.1 with deprecation warnings only. Please pin one version. The trial used 9.3 with native compilation, so that is the suggested version.
- **Which side-condition checker to use.** For now, keep the direct one as the default. On the largest suspended associator the symbolic one took 2.4 s against 0.6 s, and the gap widened with dimension.
- **Input from `kcheck`.** Certificates currently pass through generated Agda source text. Reading the `kcheck --dagjson` export directly would remove the dependence on Agda.
- **`trunc` mark.** The spec (chapter 3) now treats `trunc` as a shortcut rather than a basic mark. The port follows the Agda, which still has it as basic. Avoid building more on it.

## Port when the rules settle

Each of these is in the specification, but an open question could change its rules or its syntax. The S-numbers are rows in the [open issues list](../open-issues.md).

| Part | What it is | Waiting on | Start from |
| --- | --- | --- | --- |
| BREP | The one rule behind limits, colimits, initial models and free objects | S79: whether binders carry closed data, as coherences do, or stay open to substitution. This decides the syntax and whether most of the binder lemmas are needed at all. S52: stability of source extensions. | `Binder/Brep`, `Binder/BrepInit` |
| FULL and SUB | Sub-objects cut out by a property of points or cells | S79, and S64: the remaining binder laws and whether SUB can be defined instead | `Binder/Full`, `Binder/Sub` |
| Object marks | Truncation levels and groupoid conditions on objects | S78: replacing them by ordinary data, which is adopted but not finished | `Locality/GrpdDatum`, `Binder/SubTail` |
| Descent (DESC) | Gluing families over a colimit | S79. Agda has only the discrete case in the integrated kernel. **Do not start yet:** the rule in spec §9.2 has a gap over marked index cells of dimension 2 and above, and it is being restated (2026-12-22). | `Binder/Desc0` |
| Closed structure (chapter 8) | Tensor, internal homs, and terms with several inputs | S40: how much of a separate judgment for several-input terms is needed | `Binder/BrepMM`, `Gray/Biclosed/` |
| Evidence for invertibility | Explicit proofs that a cell is invertible, including coinductive ones | S35: the general form of mark schemes | `Schemes/`, `Gray/MarkSchemes` |
| Integrated kernel | All of the above in one signature with one checker | The rows above, and S77 | `Kernel` |

Some of these rules changed on 2026-12-22, so take them from the current specification. None of the changes affects what the Rocq port already contains.

- **BREP/INIT signatures (§9.3):** the earlier rules were unsound and have been replaced.
- **Invertibility of lifts (chapter 3):** one rule, (LIFT-inv), replaces the separate clause for each former.
- **`ps` marks (chapter 3):** there are new forms of evidence.
- **Slots (chapter 8):** the (SLOT-coh) rules are new and still being refined.

S79 matters most. If closed binders are adopted, every former becomes an operation symbol, and part 5 already supplies its substitution laws. If they are not, the port also needs the general binder layer and a set of laws for each former.

The cone rule of BREP uses the algorithm that builds cylinders in its result type. That algorithm, in `Naturality/` and `GrayCtx/`, is therefore part of the trusted rules and comes with BREP.

## Leave in Agda

These remain in the repository, and the notes and specification keep citing them.

- **Everything only `Archive.agda` imports.** This is 554 modules and 155,000 lines of superseded prototypes, probes and examples.
- **Generated files.** About 95,000 lines are certificates and generated terms. Regenerate the ones worth keeping in the new format instead of translating them.
- **Superseded versions of the kernel.** This covers uniform L (`Uniform/`), the stricter side condition `graySide` and the mark judgments built on it, and the first limit rules in `Lim/`.
- **Counterexamples and semantic studies**, such as most of `Descent/`, `Locality/`, `HIT/` and `Coinductive/`. They explain why a rule has its form. No rule or checker depends on them.
- **Proofs about producers.** Generators and tactics write terms that the checker then checks, so a bug in one cannot cause an unsound result. This covers `RCProc/`, `GlobularTotal/`, `Surface/` and the Python tools.

## Requirements and acceptance

The design rules carry over unchanged:

- Equality of terms is syntactic identity. Do not add β, η or any other definitional equality to the object theory.
- The object theory has no universes. The proof assistant’s own universes are fine.
- Unproved assumptions are not allowed. List any axioms or compiler trust the assistant brings in, for each main theorem.
- Give the checker as a function with a soundness theorem, so it can run inside the proof assistant and as a compiled program.

The port is done when it passes these tests:

- [ ] Someone who did not write the port has compared every definition and theorem statement with the specification.
- [ ] It agrees with Agda on the coherences and marks exported by `checker/cross-check.sh`, including the rejected ones.
- [ ] It accepts the large certificate [Horiz3 query 2](https://github.com/AHartNtkn/CaTTExp/tree/data/horiz3-certificate) (779,079 table entries), which takes Agda 73.5 minutes. The trial’s Rocq version takes under 2 minutes. This must be a theorem inside Rocq, with the independent query comparison. The port’s compiled checker already accepts it.
- [ ] It rejects the deliberately wrong certificates in the repository.
- [ ] An opaque definition whose body uses an inverse and an earlier opaque definition checks when nested inside a larger term, and unfolds to a core derivation with the same type and marks.
- [ ] The 40-level sharing test (item 4) checks in well under a second, with either side condition.
- [ ] The compiled checker gives the same verdicts as the version run inside the proof assistant.

The binder checks join these tests later. The integrated kernel currently agrees with the Rust checker on 294 accepted terms, 3,288 invertibility verdicts and 98 rejected terms, and a finished port should reproduce all of them.

Until the port passes, Agda remains the reference, and rule changes are tried there first. After that, each part has one reference version only, so that two formalizations of the same rule cannot drift apart.
