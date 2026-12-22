# Moving the formalization to Rocq: plan and status

*Thread "Move the formalization to Rocq" (ROCQ), 2026-12-22. Ledger S80 and S86. This is the live page for the move. The requirements that the original port was written against, with the review that preceded its last changes, are in [archive/port-requirements.md](archive/port-requirements.md).*

New formalization is in Rocq, in `rocq/`. The Agda in `src/` is finished where a piece was nearly done and is otherwise frozen. It stays buildable until Rocq covers the integrated kernel, and is then archived as a whole.

## Status of the port

`port/rocq` was merged on 2026-12-22 (PR 1790). Its original developers do not maintain it; this project owns it. It contains the core theory, the side condition and marks, the shared-term checker and its compiled form, (DES) and opaque definitions in one marked judgment, and soundness in the strict model.

| Acceptance test | Result on 2026-12-22, Rocq 9.3.1 |
|---|---|
| Someone who did not write it compares every definition and statement with the spec | **Open.** Requested from "Audit the Agda formalization's honesty" |
| Agrees with the `kcheck --agda` export | Yes: 1,011 side conditions, 1,011 typing verdicts, 879 mark verdicts |
| CaTT and (DES) part of the integrated export | Yes: 69 checks, 691 `inv` verdicts, 18 rejections, out of 327 checks, 3,869 verdicts and 105 rejections in the whole export |
| Horiz3 query 2 as a theorem, with the independent query | Yes: 508 s in the bytecode machine beside other jobs, 2.7 GB |
| Rejects the deliberately wrong certificates | Yes, compiled and inside Rocq |
| Nested opaque definitions with inverses | Yes, compiled and as a theorem |
| 40 levels of sharing | Yes: 5 ms compiled in each mode, under 0.5 s as a Rocq module |
| The compiled checker agrees with the one inside Rocq | Yes: all 2,901 verdicts of the `kcheck --agda` export |
| No axioms | `Print Assumptions` is empty for 37 main theorems. The packed certificates also use Rocq's primitive integers, strings and arrays |

A full build takes 28 seconds on four cores. `rocq/README.md` has the commands, and `rocq/setup.sh` installs Rocq in a container that lacks it. A reviewer of Rocq work installs it and builds, and does not rely on the author's build.

## Plan

The design of the kernel with formers is [rocq-kernel-design.md](rocq-kernel-design.md): every former is a closed head described by one record, with one term syntax, one typing judgment and one checker. The steps depend on each other as listed.

| | Part | Owner | Needs | Status |
|---|---|---|---|---|
| R0 | Independent reading of the design | "Build comparison cells for closed binders" | | done 2026-12-22, and a second reading ([first](reviews/rocq-kernel-design-closed-binders-2026-12-22.md), [second](reviews/rocq-kernel-design-reading-2026-12-22.md)): adopt, with one kernel change (hook tests read through parameters, §4) and `has_ctx P` premises |
| R1 | Generic kernel: syntax, judgment, checker, metatheory; (DES) and opaque definitions as heads | ROCQ | R0 | done 2026-12-22: `rocq/Kernel/`, described in `rocq/README.md`. It has typing, marks, a sound and complete checker, substitution, well-formed types, and conservativity of opaque definitions with their marks. No axioms, and every native verdict that uses only coherences, marks and (DES) agrees |
| R1b | Marks that depend on more than the former itself: composites that end in a former, object marks computed from subterms, with types available (`rocq-kernel-design.md` §4) | ROCQ | R1 | done 2026-12-22: `Kernel/Worlds.v`, the `hook` of a kernel, and an example with every part of the interface in `Kernel/HookExamples.v` |
| R2 | BREP at Φ = X_i: form, leg, Λ, β, Λ on cells, derived η; positivity (§9.3) | "Encode BREP β on cells and telescopes" | R1 | in progress 2026-12-22: in the kernel (`Names.v` name `brep`), with both obligations and ranks, no axioms. `Kernel/Brep.v` has the records and positivity for unbased sorts, operations and (CELL) entries into a sort, with `inv` on cells and on operations out of a sort. `Kernel/Fuel.v` gives fuel computed from the term, which now decides typing for the whole kernel. The generic model's constructor at a cell entry between entries is derived at every level (`Kernel/BrepDerived.v`, typed in the kernel at levels 1 to 4). Next: constructors at cells whose boundaries are not entries; based sorts and base parts; `acc` sources; multimap entries (⊗ as the list former); `ps`/`grpd` marks. Λ on cells and its β are defined at every level (`b_lam_hi`, `b_beta_hi`), exercised up to level 4 (Λ) and 3 (β). ⊤ = lim_ε is R3's |
| R3 | BREP at a general Φ: cones with composite boundaries, u and w | "Encode BREP at general diagrams and its inverse laws" | R2 | |
| R4 | Cylinders, source actions and the filler K₁, with typing theorems; the cone rule at X_i | "Review the conservativity reduction proof" (NATF) | R2 | |
| R5 | FULL and SUB with their mark hooks | "Prove SUB's binder laws" | R1b; joining `Names.v` needs ⊤ (lim_ε, R3) | FULL and SUB done 2026-12-22 as closed heads, generic over the kernel (`Kernel/Full*.v`, `Kernel/Sub*.v`, the shared "ends in ι" matcher `Kernel/EndsIota.v`), no axioms. FULL: Full, ι, ⟨h⟩ with the premise c(w ; h) ms, ε, (FULL-lift) and E at every level between arbitrary parallel u, u′, η and its triangle derived (S83). SUB: Sub, ι, ⟨h⟩ with one premise per level and one for the tail, ε, (SUB-cons) and its comparison at every level, η and its triangle derived; no primitive η, ε⁻, η⁻ or inverse law (S83). Hooks: (FULL-mark) for cells and objects (grpd grades among ms, as ObjectGrades' `extra`), (SUB-mark) and (SUB-tail) for cells; SUB gives no object marks. Each part proves the obligations: hook stable and natural, rules natural, results typed, ranked. `FullExamples.v` and `SubExamples.v` build a kit of each with a named ⊤ and get both Registry theorems. The index displays the types the spec asks for (A beside c; W; the whole boundary of a lift). Not yet: joining the kernel in `Names.v` (needs ⊤ = lim_ε from R3; the files take [is_top] as a parameter); (SUB-lift) for a β that is not inv, with (SUB-uni)'s premises at W ⊗ D^{k+1}; the left-whisker clause of (SUB-mark) (fewer marks, never wrong ones); η and ⟨–⟩ on cells as derived terms beyond η at maps. All owned by "Prove SUB's binder laws". |
| R6 | Evidence, schemes; the DESC symbols | "Settle the kernel mark judgment" | R1b; the DESC symbols need R2 and R3 | syntax and substitution of derivation-level evidence done (`Kernel/Evidence.v`); the kernel takes evidence for inv and ps marks as a parameter, with substitution and unfolding (`Kernel/Worlds.v`, ROCQ, 2026-12-22); certificates over the judgment done for inv-intro and ps-conjugation rows, with growth, weakening and substitution (`Kernel/Certificates.v`, T1M, 2026-12-22); next, rows as closed judgments for unfolding and for contexts that need evidence, then rel, clock, templates and grpd rows; DESC symbols include (FIB-tr) and its clauses (E25) |
| R7 | Object marks as data; truncation by its witness | "Derive groupoid marks from the core" | R5; the hook exists (R1b) | started 2026-12-22: `Kernel/ObjectGrades.v`, the combined object hook (one recursion; BREP's initial algebras get grpd grades from their source parameters, in the positive fragment), with `grades_subst` and `grades_unfold` (objects_stable and objects_natural for the hook, given the same for the FULL cases that "Prove SUB's binder laws" adds as `extra` and `extra_node`, the latter seeing argument grades). Honesty review passed (`reviews/rocq-object-grades-honesty-2026-12-22.md`), its two fixes applied. No axioms. Next: the FULL cases plugged in, the assembled hook_stable/hook_natural, then the datum terms behind each grade, and `trunc` by its witness. Planned kernel change (ROCQ, when R7's first datum term exists; that waits for R5's SUB): evidence for object marks. A substitution into a `grpd_k` entry must accept an image that has only a datum, a pair of s : C → Sub(C; …; inv) and ε : ι ∘ s ⇒ 1 with ε inv (`grpd-datum.md` §6). The kernel's evidence now gives only inv and ps |
| R8 | Chapter 8: multimap types, planar substitution, (SLOT-coh), gap marks | "Settle chapter 8's multimap judgment" | R1 | started: list heads and planar substitution; (SLOT-coh), bare form, is PR 1964 ([honesty review](reviews/rocq-slotcoh-honesty-2026-12-22.md): the first version accepted a wrong coherence; the repaired one passes). The side condition of (SLOT-coh) in every form must require that the type is of cells between two parallel maps (dimension at least 2), never of maps between objects, because without that every map can be reversed ([review](reviews/semistrict-surface-heads-r7-prompt-attack-test-2026-12-22.md)). The reversal of a map must be a rejected example in the file that adds the rule. The first step passed its [honesty review](reviews/rocq-multimap-heads-honesty-2026-12-22.md). Still to decide: how the list object ⟪P, Q⟫ relates to the derived ⊗, since it can be bracketed and has no row; and (SLOT-coh) must relate `mm_psub 0 0 0` to the composite of L. Marks of multimaps are not encoded, and no longer wait for anything (R1b is done) |
| R9 | Shared-term checker on the new syntax, with the theorem that a pure derivation is one of the kernel (so the large CaTT certificates count for it); certificates from `kcheck`; the cross-check (`checker/cross-check-rocq.sh` already replays coherences, marks and (DES)) | "Build one integrated Agda kernel", with "Build a runnable kernel checker and dogfood proofs" for the export | R1, then each part | |
| R10 | Lemma F in dimension 3 and above (`mark-schemes.md` §9.6) | ROCQ | R4, R6 | dimensions 1 and 2 done 2026-12-22 as kernel terms over generic contexts: `Naturality/Lid.v` (1-cells, both directions, with fillers), `Triangle.v` (the triangle cell τ) and `LidTwo.v` (the lid of a 2-cell with its inv filler). Not done: the converse for 2-cells. For dimension 3 the action of the 2-cell filler's steps on a 3-cell is needed. `Naturality/TopFiller.v` gives a filler family for the action of a term on one cell, in every dimension. The checker accepts it, with the `inv` mark, on each of the 39 steps of `LidTwo.psi`, taken one at a time (`Naturality/PsiSteps.v`, which is not in the build because it takes over two minutes). The action of the whole composite has not been checked. The interchanger of ρ and G is natural in G only in one direction under the Gray side condition, so one of these uses that ρ is inv. Next for dimension 3: the lid in the hom (`LidTwo` suspended), and the formal recursion in `mark-schemes.md` §9.6 ("A uniform form of steps 2 and 3"). Evaluating the whole terms is too slow from here on, so they must be typed part by part with `kernel_substitution` |
| R11 | Choice of declarations in the elaborator, and whether closing commutes with substitution | "Build comparison cells for closed binders" | R0 | the conjecture as stated is false at FULL/SUB mark hooks with alternative premises (review §4, argued); restated with the hook fix; proof attempt in [conjectures/closed-binder-declaration-choice.md](conjectures/closed-binder-declaration-choice.md): canonical closing commutes with substitution (L1, L2 argued; L1 without sharing proved in Rocq, `rocq/Closing/Abstract.v`, honesty review passed); the marks part of L3 (marks factor through the parameters) proved in Rocq, `rocq/Closing/Reading.v`, for every table of formers with a stable hook: a term read in the world that sends its variables to s, with the marks of s, has exactly the marks of its instance (`judge_factors`, the converse of `judge_subst`), so a body has the marks of its pattern with the parameters marked as their ambient subterms (`body_factors`); (SUB-tail), once it is a hook proved stable, is covered (R7); left: the typing part of L3 (the pattern is typed at the instance, assumed in `body_factors`), sharing by unification and the parameters' generic types (rest of L1), and the records beyond BREP at Φ = X_i (L4) |

Notes from each thread on what it learned in Agda are in the project folder `rocq-handoff/`.

**Rule changes** go to the spec first and then to the Rocq part that owns the rule. A part that Rocq has does not get a second version in Agda.

## What happens to each part of the Agda

"Ported" means the Rocq version exists. "From the spec" means it will be written from the current chapters, with the Agda consulted only for how a proof goes. "Archived" means the Agda stands as the record and is not redone.

| Agda (under `CaTTExp`) | Lines | Decision |
|---|---|---|
| Top-level core modules (`Syntax`, `TypingWith`, `Subst`, `Weakening`, `Suspension`, `CheckWith`, `Completeness`, …) | part of 16,466 | Ported |
| `Gray` side condition and marks for coherences | part of 48,326 | Ported |
| `Dag` | 5,852 | Ported |
| `Opaque` | 1,090 | Ported, on the new syntax |
| `Strict`: soundness of the variable-form side condition | part of 42,651 | Ported |
| `Binder` (BREP, FULL, SUB, DES, DESC₀, multimap reading), `Kernel` | 73,937 and 1,300 | From the spec, R1 to R8. The per-former substitution laws are not redone, because closed heads do not need them |
| `Naturality`, `Free/Cylinder` | 8,383 | From the spec for what the cone rule runs (R4); the rest archived |
| `Schemes`, `Coinductive`, evidence in `Gray` | 3,301 and 2,983 | From the spec, R6; the semantic towers are worth restating because Rocq has coinductive records |
| `Gray/Biclosed` | part of 48,326 | The judgment from the spec (R8); its models archived |
| `Descent` | 13,441 | The four small combinatorial checks restated (R6); the rest archived |
| `Locality`, `Trunc`, `HIT`, `Fibration`, `Density`, `Parametricity` | 4,702 | Archived; the rules they concern come from the spec (R5, R7) |
| `Lim`, `Ops`, `Sketch`, `Join`, `GrayCtx`, `Uniform` | 45,562 | Archived: earlier designs and their analysis |
| `RCProc`, `GlobularTotal`, `GraphFillerTotal`, `Surface` | 37,958 | Archived: they concern producers of terms, which the kernel does not trust |
| The rest of `Gray`, `Strict` and the top-level modules | the remainder | Archived: models, counterexamples, fillers and examples |
| `Generated` | 94,930 | Archived. Certificates still wanted are exported again in the Rocq format |

A machine-checked defect or counterexample is restated in Rocq only when it is a short computation on the new syntax. The first one is done: the composite that decided S79 (`rocq/Design/HeadExamples.v`).

## Archiving

When R9 covers the integrated kernel, `src/` moves as a whole to `archive/agda/`, keeping its subfolders and library file, with a README naming the last commit that built. The notes that only describe the Agda encoding move to `notes/archive/` in the same pull request (the list is in [README.md](README.md)). Until then new text cites Agda by module name.
