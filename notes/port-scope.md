# What a port of the CaTT formalization should include

*Thread "Compare Agda, Rocq and Lean ports" (PORT), 2026-12-22. Ledger row S80. The same text is a [Claude Doc](https://claude.ai/artifact/3ExCd5ASz9KGLphAfHvGoD). The trial in [port-comparison.md](port-comparison.md) recommends Rocq; this note covers the contents of a port.*

Port the stable part of the kernel and its verified checker: about 28,000 of the roughly 380,000 lines of Agda. Another 21,000 lines, the binding formers and the closed structure, should wait because their rules are still changing. The rest stays in Agda as the research record.

|  | What | Agda lines today |
| --- | --- | --- |
| Port now | Core theory, side condition, marks, certified checkers, operation heads, soundness in the strict model | about 28,000 |
| Port when the rules settle | Limits and initial models (BREP), full and wide sub-objects (FULL, SUB), descent, chapter 8 | about 21,000 in the integrated kernel, plus separate developments |
| Leave in Agda | Superseded designs, counterexamples, generators and their output, semantic studies | about 330,000 |

The recommended target is Rocq, after a trial in Rocq and Lean ([comparison](port-comparison.md)). The contents would be the same for any assistant. Line counts come from following the imports of the modules named below. In the trial, the ported text was less than half as long.

## Background

The system is a small type theory whose types are the cells of weak ω-categories. It extends CaTT ([Finster and Mimram, 2017](https://arxiv.org/abs/1706.02866)). It has contexts, types, terms and substitutions, and one main rule: a *coherence* fills any type over a *pasting context* that passes a decidable *side condition*. Terms are equal only when they are syntactically identical, so there is no conversion checking.

Our version changes three things:

- **Side condition.** Interchange of cells across objects is directed, so the test is computed with integer chains instead of sets of variables.
- **Marks.** A variable can be declared invertible, and a judgment works out which terms inherit that.
- **Formers.** Limits, initial models, sub-objects, descent and a tensor product are added on top.

The formalization proves facts about these rules, and it contains a checker that is proved correct. The [specification](../spec) says what the rules are, starting with the [one-page kernel summary](../spec/kernel-summary.md). Port from the specification, and use the Agda to see how each proof goes.

## Port now

The parts are in dependency order. The trial has plain-CaTT versions of most of parts 1, 3 and 4 in [tools/port-trial](../tools/port-trial), to use or rewrite. Parts 1 to 4 give a usable verified checker for terms without formers. Parts 5 and 6 can proceed alongside part 4. Module names are relative to [src/CaTTExp](../src/CaTTExp), and each line count excludes modules already counted above it.

| Part | What must be defined and proved | Start from | Lines |
| --- | --- | --- | --- |
| 1. Core theory | Syntax, pasting contexts and typing, with the side condition as a parameter. Substitution, weakening, suspension, uniqueness of types and presupposition. A checker proved sound and complete. | `Syntax`, `TypingWith`, `Subst`, `Weakening`, `Suspension`, `DerivedWithBase`, `CheckWith`, `Completeness` | 2,400 |
| 2. Side condition and marks | The directed side condition in its *variable form*, a fast algorithm proved equal to it, the mark judgment on terms without formers, and its stability under substitution. | `Gray/SupportG`, `Gray/CcV`, `Gray/Fast`, `Gray/MarksG`, `Gray/MarksGSubst` | 2,700 |
| 3. Shared-term checker | A checker that reads terms as tables with sharing, for any side condition and with marks. Proof that everything it accepts is derivable. | `Dag/SoundWith`, `Dag/MarksCert`, `Dag/QEq` | 3,200 |
| 4. Runnable program | The checker from part 3 compiled to an executable that reads certificates from files. | `checker/dag_export.py` for the file contents | new |
| 5. Operation heads | Named operations with closed arity and type, including inverses of invertible cells. Sealed definitions, with the proof that unfolding them is conservative. | `Binder/Heads`, `Binder/Des`, `Opaque/Conservative` | 4,500 |
| 6. Strict-model soundness | Every derivable term denotes a cell of the strict model, for the variable form of the side condition. This is the main evidence that the rule is right. | `Gray/CohCaseVarSound`, `Strict/G/Soundness` | 15,800 |

Part 6 is the largest and the least urgent. The checker’s correctness does not depend on it, and the Agda proof stays valid as long as the ported rule is the same rule.

Two things need care:

- **Use the variable form of the side condition.** Agda has two versions. `graySide` in `Gray/Support` is an older, stricter one, and the specification’s rule is the one in `Gray/SupportG` with `Gray/CcV`.
- **The fast algorithm is proved only for the older version.** `Gray/Fast` agrees with `graySide`. The direct computation is exponential in the size of the context, so the port needs a fast version proved for the variable form. That proof does not exist yet (ledger S77(t)).

Operation heads are a special case of the general binder layer in Agda. In a port they can be defined directly, which avoids committing to a binder design now.

## Port when the rules settle

Each of these is in the specification, but an open question could change its rules or its syntax. The S-numbers are rows in the [open issues list](open-issues.md).

| Part | What it is | Waiting on | Start from |
| --- | --- | --- | --- |
| BREP | The one rule behind limits, colimits, initial models and free objects | S79: whether binders carry closed data, as coherences do, or stay open to substitution. This decides the syntax and whether most of the binder lemmas are needed at all. S52: stability of source extensions. | `Binder/Brep`, `Binder/BrepInit` |
| FULL and SUB | Sub-objects cut out by a property of points or cells | S79, and S64: the remaining binder laws and whether SUB can be defined instead | `Binder/Full`, `Binder/Sub` |
| Object marks | Truncation levels and groupoid conditions on objects | S78: replacing them by ordinary data, which is adopted but not finished | `Locality/GrpdDatum`, `Binder/SubTail` |
| Descent (DESC) | Gluing families over a colimit | S79. Agda has only the discrete case in the integrated kernel. | `Binder/Desc0` |
| Closed structure (chapter 8) | Tensor, internal homs, and terms with several inputs | S40: how much of a separate judgment for several-input terms is needed | `Binder/BrepMM`, `Gray/Biclosed/` |
| Evidence for invertibility | Explicit proofs that a cell is invertible, including coinductive ones | S35: the general form of mark schemes | `Schemes/`, `Gray/MarkSchemes` |
| Integrated kernel | All of the above in one signature with one checker | The rows above, and S77 | `Kernel` |

S79 matters most. If closed binders are adopted, every former becomes an operation head, and part 5 already supplies its substitution laws. If they are not, the port also needs the general binder layer and a set of laws for each former.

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
- [ ] It agrees with Agda on the coherence heads and marks exported by `checker/cross-check.sh`, including the rejected ones.
- [ ] It accepts the large certificate Horiz3 query 2 (779,079 table entries), which takes Agda 73.5 minutes. The trial’s Rocq version takes under 2 minutes.
- [ ] It rejects the deliberately wrong certificates in the repository.
- [ ] The compiled checker gives the same verdicts as the version run inside the proof assistant.

The binder checks join these tests later. The integrated kernel currently agrees with the Rust checker on 294 accepted terms, 3,288 invertibility verdicts and 98 rejected terms, and a finished port should reproduce all of them.

Until the port passes, Agda remains the reference, and rule changes are tried there first. After that, each part has one reference version only, so that two formalizations of the same rule cannot drift apart.
