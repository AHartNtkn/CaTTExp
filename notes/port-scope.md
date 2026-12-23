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
| R2 | BREP at Φ = X_i: form, leg, Λ, β, Λ on cells, derived η; positivity (§9.3) | "Encode BREP β on cells and telescopes" | R1 | in progress 2026-12-22: in the kernel (`Names.v` name `brep`), with both obligations and ranks, no axioms. `Kernel/Brep.v` has the records and positivity for unbased and based sorts, operations and (CELL) entries into a sort, companions with their base parts, `inv` on cells and on operations out of a sort, operations into a fixed object with a companion (accepted by positivity; the generic model's operation exists for a sort source, `b_op_fix`), the formation premise that an `inv` operation from a based sort into a based sort or a fixed object has an `inv` base part, and 2-cells between such operations into a based sort or fixed object, out of a sort-free source or a based sort (whose r° carries S(!) ◃ β♭), with their companions r°, `inv` when β♭ is `inv` (the spec's form, not Agda's stricter refusal; β♭ over the parameters only, read by the mark judgment without evidence; the generic model's constructor at these cells into a based sort, from a sort-free or a based source, is `cell_ctor`, typed in examples; into a fixed object and at r° it is not built yet). `Kernel/Fuel.v` gives fuel computed from the term, which now decides typing for the whole kernel. The generic model's constructor at a cell entry between entries is derived at every level (`Kernel/BrepDerived.v`, typed in the kernel at levels 1 to 4). Next: constructors at cells whose boundaries are not entries, at the companions r° of cells into based sorts, and at cells into a fixed object; cells into based sorts or fixed objects above level 1, or between non-operation boundaries; `acc` sources; multimap entries (⊗ as the list former); `ps`/`grpd` marks. Λ on cells and its β are defined at every level (`b_lam_hi`, `b_beta_hi`), exercised up to level 4 (Λ) and 3 (β). ⊤ = lim_ε is R3's |
| R3 | BREP at a general Φ: cones with composite boundaries, u and w | "Encode BREP at general diagrams and its inverse laws" | R2 | in progress 2026-12-22: `rocq/Kernel/Cones.v` (cones over any finite Θ, composite boundaries by index fillers, precomposition with a map), `BrepPhi.v` (∀, legs, Λ at a cone target; β and Λ on cells for Θ of dimension ≤ 1 and for pasting Θ whose cylinder fillers exist (corrections from the index), as cylinders of the cone; ⊤ as `top_tm`, `to_top_tm`), `BrepPhiNatural.v` and `BrepPhiTyped.v` (`natural`, `result_typed`; no axioms), `BrepPhiExamples.v` (⊤, products, the arrow limit, a 2-cell diagram, a sort target, a composite boundary with its filler, precomposition; refutations). β above dimension 1 for pasting Θ whose cylinder fillers need no opposites (`BrepPhiHigher.v`, corrections from the index). Λ on cells above dimension 1 (`BrepPhiHigherCells.v`). Next: β at D³ and up, Λ on cells' comparison, Φ(h), u and w; completeness of the cone premises (S86). In the kernel as `brep_phi` names (`Names.v`), with fuel ranks (`BrepPhiFuel.v`) |
| R4 | Cylinders, source actions and the filler K₁, with typing theorems; the cone rule at X_i | "Review the conservativity reduction proof" (NATF) | R2 | |
| R5 | FULL and SUB with their mark hooks | "Prove SUB's binder laws" | R1b; joining `Names.v` needs ⊤ (lim_ε, R3) | FULL and SUB done 2026-12-22 as closed heads, generic over the kernel (`Kernel/Full*.v`, `Kernel/Sub*.v`, the shared "ends in ι" matcher `Kernel/EndsIota.v`), no axioms. FULL: Full, ι, ⟨h⟩ with the premise c(w ; h) ms, ε, (FULL-lift) and E at every level between arbitrary parallel u, u′, η and its triangle derived (S83). SUB: Sub, ι, ⟨h⟩ with one premise per level and one for the tail, ε, (SUB-cons) and its comparison at every level, η and its triangle derived; no primitive η, ε⁻, η⁻ or inverse law (S83). Hooks: (FULL-mark) for cells and objects (grpd grades among ms, as ObjectGrades' `extra`), (SUB-mark) and (SUB-tail) for cells; SUB gives no object marks. Each part proves the obligations: hook stable and natural, rules natural, results typed, ranked. `FullExamples.v` and `SubExamples.v` build a kit of each with a named ⊤ and get both Registry theorems. The index displays the types the spec asks for (A beside c; W; the whole boundary of a lift). Not yet (the same list as S83): (1) joining the kernel in `Names.v`, which needs ⊤ = lim_ε from R3 (the files take [is_top], which must accept only closed terms, as a parameter); (2) (SUB-lift) for a β that is not inv, with (SUB-uni)'s premises at W ⊗ D^{k+1}; (3) the left-whisker clause of (SUB-mark) (fewer marks, never wrong ones); (4) ⟨α⟩ and η on cells and the uniqueness cell as derived terms (η is derived at maps); (5) (SUB-tail) at a gap shape input of a multimap cell, which waits on R8; (6) FULL marks other than inv, ps and grpd, such as property schemes, which the kernel's verdicts cannot hold yet. The object half of (FULL-mark) is proved stable but has no example, since no object term of the example kit mentions a point. Honesty review PASS WITH FIXES (`reviews/rocq-full-sub-honesty-2026-12-22.md`), fixes applied: profile entries only ∅ or inv, SUB's `registered_type`, examples at k = 2, η at marked profiles, two-level profiles and exact triangles. All owned by "Prove SUB's binder laws". |
| R5b | (G-abs), the former side (E28 (2)) | "Prove SUB's binder laws" | R1; joining `Names.v` needs ⊤ (on main) and a pullback head at a cospan over P with its universal property (R3) | done 2026-12-22: `Kernel/GAbs*.v`, `g-abs-rocq.md`. abs, β, lifts at every level with comparisons, η derived; natural, results and ranked proved; example kit with both Registry theorems, no axioms; honesty review PASS WITH FIXES, fixes applied. Map form, with sections derived at argument level (§2). Not yet: the Names.v join; sections as derived terms |
| R6 | Evidence, schemes; the DESC symbols | "Settle the kernel mark judgment" | R1b; the DESC symbols need R2 and R3 | syntax and substitution of derivation-level evidence done (`Kernel/Evidence.v`); the kernel takes evidence for inv and ps marks as a parameter, with substitution and unfolding (`Kernel/Worlds.v`, ROCQ, 2026-12-22); certificates over the judgment done for inv-intro and ps-conjugation rows, with growth, weakening and substitution (`Kernel/Certificates.v`, T1M, 2026-12-22); next, rows as closed judgments for unfolding and for contexts that need evidence, then rel, clock, templates and grpd rows; DESC symbols include (FIB-tr) and its clauses (E25). When DESC₀ (and (O-colim)) are encoded, a variable declared `inv` in Γ counts as marked, and the tests include the refused example of `reviews/proof-versus-spec-second-reading-2026-12-23.md` §4 (Γ = x, y : ⋆, f : x → y `inv`, μ empty, γ constant at ⊤: with f unmarked, descent data accept 0 : ⊤ → ⟦D¹⟧ and make it `inv`); 2026-12-23 the Rocq kernel has neither former, so nothing accepts the case yet. Certificate rows show the types of their cells (PR 2106), and with their subject, claim and generator meet the condition of spec ch. 1 §1.1 (PR 2119, ledger S66) for typing premises (reported by T1M after a check). To do for that condition: mark premises as named rows with their own claims, and the clause in instance and projection rows. The older tree-shaped `Ev` in `Kernel/Evidence.v` does not have this, and certificates replace it |
| R7 | Object marks as data; truncation by its witness | "Derive groupoid marks from the core" | R5; the hook exists (R1b) | started 2026-12-22: `Kernel/ObjectGrades.v`, the combined object hook (one recursion; BREP's initial algebras get grpd grades from their source parameters, in the positive fragment), with `grades_subst` and `grades_unfold` (objects_stable and objects_natural for the hook, given the same for the FULL cases that "Prove SUB's binder laws" adds as `extra` and `extra_node`, the latter seeing argument grades). Honesty review passed (`reviews/rocq-object-grades-honesty-2026-12-22.md`), its two fixes applied; the assembled hook (`Kernel/ObjectHook.v`: FULL's object case, FULL and SUB cells joined) with hook_stable and both halves of hook_natural, for any kernel with BREP, FULL and SUB names. Its instance in Names.v waits on R3 (⊤ = lim_ε). No axioms. Next: the FULL cases plugged in, the assembled hook_stable/hook_natural, then the datum terms behind each grade, and `trunc` by its witness. Planned kernel change (ROCQ, when R7's first datum term exists; that waits for R5's SUB): evidence for object marks. A substitution into a `grpd_k` entry must accept an image that has only a datum, a pair of s : C → Sub(C; …; inv) and ε : ι ∘ s ⇒ 1 with ε inv (`grpd-datum.md` §6). The kernel's evidence now gives only inv and ps |
| R8 | Chapter 8: multimap types, planar substitution, (SLOT-coh), gap marks | "Settle chapter 8's multimap judgment" | R1 | started: list heads and planar substitution; (SLOT-coh), bare form, is PR 1964 ([honesty review](reviews/rocq-slotcoh-honesty-2026-12-22.md): the first version accepted a wrong coherence; the repaired one passes). The side condition of (SLOT-coh) in every form must require that the type is of cells between two parallel maps (dimension at least 2), never of maps between objects, because without that every map can be reversed ([review](reviews/semistrict-surface-heads-r7-prompt-attack-test-2026-12-22.md)). The reversal of a map must be a rejected example in the file that adds the rule. The first step passed its [honesty review](reviews/rocq-multimap-heads-honesty-2026-12-22.md). Still to decide: how the list object ⟪P, Q⟫ relates to the derived ⊗, since it can be bracketed and has no row; and (SLOT-coh) must relate `mm_psub 0 0 0` to the composite of L. Marks of multimaps are not encoded, and no longer wait for anything (R1b is done). Planar composites of cells must list the faces of both cells in the arity or the index (spec ch. 1 §1.1, "Displayed boundaries", PR 2089) **Gap marks (2026-12-22):** `mix lo gap hi` is a kernel mark, from the context's marks only (`GapMarkExamples.v`); chapter 8's source and closure clauses are drafted in `Kernel/Gap.v` and not yet in the judgment. Next: those clauses with their substitution lemma, then the marked residual A\ᵐC and e^m for D3 |
| R9 | Shared-term checker on the new syntax, with the theorem that a pure derivation is one of the kernel (so the large CaTT certificates count for it); certificates from `kcheck`; the cross-check (`checker/cross-check-rocq.sh` already replays coherences, marks and (DES)) | "Build one integrated Agda kernel", with "Build a runnable kernel checker and dogfood proofs" for the export | R1, then each part | |
| R10 | Lemma F in dimension 3 and above (`mark-schemes.md` §9.6) | ROCQ | R4, R6 | dimensions 1, 2 and 3 done 2026-12-22 as terms over generic contexts. Dimensions 1 and 2: `Naturality/Lid.v` (1-cells, both directions, with fillers), `Triangle.v` (the triangle cell τ), `LidTwo.v` (the lid of a 2-cell with its inv filler). Dimension 3: `Naturality/LidThree.v`, by the uniform recursion of §9.6, with the theorems in `LidThreeTyped.v`: over the cylinder on the boundary of the 3-disc with all its cells inv, a 3-cell F has a lid, inv when F is, and an inv filler with the type of the cylinder's last entry. The terms are a list of opaque definitions, checked by `Kernel/Library.v` and registered, so `kernel_conservative` gives them without definitions. The dimension 3 theorems take minutes and run by `rocq/slow-checks.sh`, not in the build. The action of the composite ψ on a 3-cell is one of the definitions. Not done: the converse for 2-cells and 3-cells, and dimension 4 and above. From dimension 4 the recursion needs the action of definitions (each with its own naturality cell) and of the correction ω′ on a cell |
| R11 | Choice of declarations in the elaborator, and whether closing commutes with substitution | "Build comparison cells for closed binders" | R0 | the conjecture as stated is false at FULL/SUB mark hooks with alternative premises (review §4, argued); restated with the hook fix; proof attempt in [conjectures/closed-binder-declaration-choice.md](conjectures/closed-binder-declaration-choice.md): canonical closing commutes with substitution (L1, L2 argued; L1 without sharing proved in Rocq, `rocq/Closing/Abstract.v`, honesty review passed); the marks part of L3 (marks factor through the parameters) proved in Rocq, `rocq/Closing/Reading.v`, for every table of formers with a stable hook: a term read in the world that sends its variables to s, with the marks of s, has exactly the marks of its instance (`judge_factors`, the converse of `judge_subst`), so a body has the marks of its pattern with the parameters marked as their ambient subterms (`body_factors`); (SUB-tail), once it is a hook proved stable, is covered (R7); left: the typing part of L3 (the pattern is typed at the instance, assumed in `body_factors`), sharing by unification and the parameters' generic types (rest of L1), and the records beyond BREP at Φ = X_i (L4) |
| R12 | The Gray tensor with a globe, W ⊗ Dᵏ (spec 09 §9.0 item 1), for DESC's B_v = γ(x) ⊗ Dᵈ⁻¹ and SUB-lift at W ⊗ Dᵏ⁺¹ | "Settle chapter 8's multimap judgment" | R2 | 2026-12-22: no head of its own. It is an instance of BREP at a sort: ∀_{G_k}[W], where a model of G_k is a k-cell between maps W → X (`rocq/Kernel/GlobeTensor.v`). Projection, faces, boundary with its inclusion, and reading a cell as a map are all derived terms. Interface agreed with "Settle the kernel mark judgment" (Desc.v); the pullback B_v ×_{γ(x)} E_x is theirs, through BrepPhi. Typed at k = 1, 2 for every object (kernel without definitions), inferred at k = 3; that it represents W ⊗ Dᵏ is argued. [Honesty review](https://github.com/AHartNtkn/CaTTExp/pull/2193): pass. At k = 0 it is ∀(W → X), not W, so Desc.v's d = 1 case uses W itself. **Every k at once (2026-12-22, `rocq/Kernel/GlobeTensorGeneral.v`):** the object, the boundary, reading any k-cell as a map, and the projection are typed for every k and every W, with no axioms. Open, owner this thread: `face` and `boundary_incl` for every k, which need a typing theorem for BrepDerived's `cell_ctor_any` (the generic model's constructor at a cell entry) at every level; they are checked at k ≤ 3 |

Notes from each thread on what it learned in Agda are in the project folder `rocq-handoff/`.

**Rule changes** go to the spec first and then to the Rocq part that owns the rule. A part that Rocq has does not get a second version in Agda.

## Coverage of the spec's rules by the kernel's table (S94)

*2026-12-23, read against main at the commit that adds this section. The rules are those of [kernel-coverage.md](kernel-coverage.md) §1.*

The kernel's table is `primitive_kit` in `rocq/Kernel/Names.v`, with the judgment of `Kernel/Typing.v` and `Kernel/Marks.v`. Its `hook` is `None` and its `evidence` is `no_evidence`. The third column says what is true of the rule today:

- **table**: a term that uses the rule is accepted by the kernel's checker.
- **part**: some instances of the rule are in the table, as the row says.
- **file**: the rule is written in a file of its own, proved for any table that has it, and the kernel does not use it.
- **missing**: no Rocq code states the rule.
- **derived**: the spec derives the rule, so the table does not need it. The row says whether the derived term exists in Rocq.

Leaving out a rule only makes the kernel refuse terms. It never makes it accept a wrong one.

| Rule | Chapter | In Rocq | What is there, and what is left | Owner of what is left |
|---|---|---|---|---|
| Contexts, types, variables, substitutions, pasting contexts | 1 | table | the whole judgment | |
| (coh), full and two-tier side condition | 1, 2 | table | formers with a declared shape are read by that shape | |
| (coh) with destructors in its type | 2 | table | through the shapes of the (DES) heads | |
| Opaque definitions, (opq-mark) | 1 | table | `define_opaque`, conservative with its marks | |
| Contexts as bases | 4 | table | contexts are data of an index | |
| `inv`, `ps` on cells: (mark), (COH-inv), (OP-inv), (OP-ps), (INV-fac), (PS-fac), (INV⇒PS) | 3 | table | `Kernel/Marks.v` | |
| (DES), (DES-inv) | 3 | table | heads `primitive`, at judged marks only | |
| (LIFT-inv) | 3, 7 | table | for the lifts in the table (BREP) | |
| (OBJ-k), (INV-obj) | 3 | derived | the table still has a primitive object judgment (`object_rule`), which spec PR 2490 replaces by the evidence lemma use_k | the thread that wrote PR 2490 |
| `grpd_k` as the cotensor datum, `linv_p`, `trunc n` as telescopes | 3, 9 | missing | the datum of `grpd_1` is a typed context in `GrpdCotensorExamples.v`; k ≥ 2 needs Λ on cells above dimension 1 | "Derive groupoid marks from the core" |
| Grades of initial algebras and of FULL ((O-init-g), object case of FULL) | 9 | file | `ObjectGrades.v`, `ObjectHook.v`. Derived rules in the spec now | "Derive groupoid marks from the core" |
| Evidence `inv`, `can`, `rel`, `dinv`, `dλ`, `dρ` | 3 | file | `Evidence.v` (syntax and substitution), `Certificates.v` (rows for inv-intro and conjugation of `ps`). Left: rows for `rel` and the generator form of `can`, evidence inside terms at (DES), and a table whose `evidence` is a certificate | "Settle the kernel mark judgment" |
| Schemes: (S-mark) | 3 | table | declared scheme marks of variables, `SchemeMarkExamples.v` | |
| Schemes: (S-proj), (S-intro), (S-sub), (S-∀), (S-coh₁) | 3 | missing | `Schemes/` has their semantics (towers), not the rules | "Settle the kernel mark judgment" |
| (PROP), certificates, former templates | 3 | missing | as above | "Settle the kernel mark judgment" |
| (EQ-pt), (INV-pt), (S-conj) | 3 | derived | no term in Rocq | "Prove SUB's binder laws" for (EQ-pt) |
| (CYL-ind) with its computation cell | 3 | part | heads `ind`, at one entry with `inv` or `ps`, for A a type of cells. Left: mark judgments as targets, comparisons of evidence, entries marked by a user scheme or a gap mark | "Settle chapter 8's multimap judgment" |
| lim, cones | 6 | table | BREP at a cone target | |
| BREP at Φ = X: form, leg, cone, intro, β, higher, mark | 9 | table | heads `brep` | |
| BREP at general Φ: form, leg, cone, intro, β | 9 | part | heads `brep_phi`. The diagram, its fillers and boundary corrections contain no formers. β for pasting diagrams with fillers in the family of `TopFillerCore.v`. Λ on cells for diagrams of dimension at most 1 | "Encode BREP at general diagrams and its inverse laws" |
| η of BREP | 9 | derived | the Λ on cells at β, checked in `BrepExamples.v` at Φ = X | "Encode BREP at general diagrams and its inverse laws" |
| Positive contexts: (SORT), (OP), (CELL), entry marks, nested sources, list apices | 9 | part | unbased and based sorts, operations, (CELL) into a sort, `inv` on both. Left: marked sorts as data entries, gap marks on (OP), list apices | "Encode BREP β on cells and telescopes" |
| FULL: form, ι, (FULL-uni), ε, (FULL-lift), (FULL-mark) | 6 | file | `Full.v`, `FullMark.v`, `FullNatural.v`, `FullResults.v`, `FullFuel.v`. PR 2311 joins it, with its mark clause as the table's hook | "Prove SUB's binder laws" |
| (G-abs) | 6 | file | `GAbs.v` and its three companions. The fibre inclusion is a parameter. To join, it needs ⊤ (in the table) and the pullback along g (`BrepPhiPullback.v` has it) | "Prove SUB's binder laws" |
| SUB | none | file | no longer a rule. `Sub.v` and its companions are a record and are not in the table | "Prove SUB's binder laws" |
| The lifting rule (LIFT) | 7 | file | `Lift.v`, `LiftCone.v` prove that the lifts of BREP, FULL and SUB are one record. Nothing to join | |
| (LIFT₀), (LIFT_{k+1}), (FREE), (GEN), (ATTACH), INIT | 7, 9 | derived | instances of BREP; W ⊗ Dᵏ is one (`GlobeTensor.v`) | |
| Multimaps, planar substitution | 8 | part | heads `multimap`. Left: the empty list as a source, which needs ⊤ | "Settle chapter 8's multimap judgment" |
| The slot action | 8 | missing | | "Settle chapter 8's multimap judgment" |
| ⊗, I, \ and / | 8 | missing | instances of BREP, once list apices are positive entries | "Settle chapter 8's multimap judgment" |
| (SLOT-coh) | 8 | part | head `slot_coh`, at dimension 2, without cells in the context | "Settle chapter 8's multimap judgment" |
| (SLOT-coh⊗) | 8 | missing | | "Settle chapter 8's multimap judgment" |
| Gap marks: declared | 8 | table | marks `mix` of variables, `GapMarkExamples.v` | |
| Gap marks: closure under planar substitution | 8 | file | `Gap.v`, a draft. Its source clause must go before it is joined: it asks for one `grpd_1` input among both blocks, which is unsound (F1 of `reviews/proof-versus-spec-conditions-2026-12-23.md`), and the spec now derives the right clause | "Settle chapter 8's multimap judgment" |
| Gap marks: target evidence `tgt`, cells clause, (A1), (C1′), (a′), (MIX-intro) with (GLB) | 8 | missing | | "Settle chapter 8's multimap judgment" |
| (CF-1), (CF-hom), (CF-wh), `cocart`, `cart` | 9 | missing | `FibBlock.v` proves only that Fib(X) with a lift at every level is not a finite context, which the scheme `cocart` repairs | "Settle the kernel mark judgment" |
| (DESC₀), (DESC_{k+1}), (DESC-cc), (DESC-univ) | 9 | missing | needs the row above | "Settle the kernel mark judgment" |
| (FIB-tr), (tr-mark), (tr-lift), (tr-cc) | 9 | missing | | "Settle the kernel mark judgment" |
| (LOC-fib) | 9 | missing | | "Settle the kernel mark judgment" |
| Variance v = − | 9 | part | the duality D is defined, and `Kernel/DualTable.v` transports derivations of the table (S100). No head is checked through D yet | "Extend classifiers and fibration colimits" |
| (DESC-tr), (T-init), (T-hom-pt), (O-pd), (O-colim), (T-fill) and the other (T-…) lemmas, the cores | 6, 9 | derived | no term in Rocq | |

**What can be joined now.** FULL (PR 2311, in review), then (G-abs), which waits only for a definition of the fibre at a map into the groupoid. The evidence files wait for the rows that the table's `evidence` needs. Everything marked *missing* has to be written first.

## Dropping SUB (kernel K_A, ledger S90)

The spec drops SUB in PR 2294, on the plan of `groupoid-core.md` §1.30. The groupoid core becomes a limit term with derived rules. `grpd_k` becomes the cotensor datum, `linv_p` a datum over FULL, and (EQ-pt) is added. The port changes as follows. Each item has an owner and a dependency.

| | Change | Owner | Needs |
|---|---|---|---|
| D1 | *(EQ-pt) is derived since 2026-12-23 (`eq-pt-derivation.md`), so the evidence form is not a kernel rule; Rocq may keep it as a lemma stub until the term is built.* **(EQ-pt)** as an evidence form `e_eqpt (J W v) (ff) (j e) (ee)`, concluding `v inv`: ff is evidence that the lax-cotensor comparison c_v is `inv`, and j, e, ee live over Γ, w (spec 03 §3.3). The condition against self-reference is local: ff and ee are complete evidence, with no `inst` member inside. A global well-founded table would ban fixE. c_v is a parameter until pullbacks and the lax cotensor exist | "Prove SUB's binder laws" (has it) | R3 (pullbacks), R12 or R3 for [I, –] |
| D2 | **Remove the SUB heads** from `Names.v` and the registry. `Kernel/Sub*.v` stays as a record, not part of the kernel, as `Binder/Sub` is in Agda | "Prove SUB's binder laws" | — |
| D3 | **Core(Y)** as an opaque definition: the all-marked limit of Y → (Y ⊗ I)/I ← I\ᵐ(Y ⊗ I) (spec 06 §6.9). Its five rules (CORE-uni, -cons, -η, -tail, -grpd) as derived terms or lemmas, from `collage-rule.md` §8 with the repairs of PR 2280 | "Prove SUB's binder laws", with the pieces from "Settle chapter 8's multimap judgment" | R3; R8's marked residual I\ᵐ, (×-out) and marked evaluation; Y ⊗ I |
| D4 | **`grpd_k` as the cotensor datum** s_C : C_kC → C_{k−1}C with ε_C `inv`, for every k ≥ 1. (GRPD-intro) is a substitution at the universal cell, and the entailments go through it (`grpd-k-cotensor.md` §§1–3, 6, 9). Replaces the SUB-based datum in `Kernel/ObjectGrades.v` | "Derive groupoid marks from the core" (R7) | R3 for C_jC; D3 for k = 1's use rule above level 1 |
| D5 | **`linv_p` over V_d(C) := Full([⟦Dᵈ⟧, C]; θ. (λ ∘ θ) inv)**, with FULL-uni for the intro and the entailment from `grpd_1` | "Derive groupoid marks from the core" (R7) | R5 (FULL), lax cotensors |
| D6 | **Two primitive clauses, kept in a deletable form:** (OBJ-gap) at k ≥ 3, and the (GLB) form of (GRPD-intro). Derivations of both are under a second reading (PR 2319). If they pass, both go | "Settle the kernel mark judgment" (R6) | R8 for gaps |
| D7 | **INIT carrier entries.** `grpd_k` on a sort unfolds to the (OP) s_X : C_kX → C_{k−1}X and the (CELL) ε_X. `linv_p` unfolds to s_d into V_d(X) over V_d(B) (spec 09 §9.3). The Sub target-class entries go | "Encode BREP β on cells and telescopes" (R2) | D4, D5 |
| D8 | **R11 and R12 lose their SUB cases.** The closing conjecture is restated for FULL's hook only. W ⊗ Dᵏ⁺¹ is no longer needed for SUB-lift, but DESC still needs it | "Build comparison cells for closed binders" (R11); "Settle chapter 8's multimap judgment" (R12) | — |
| D9 | **The k-cores T_k are not ported.** No rule reads them. Their theorem is a note (`k-core-theorem.md`) | — | — |

## Kernel without marks (ledger S101)

Since 2026-12-23 the spec has a type t ≡ u of invertible cells and no judgment that a cell is invertible (chapter 3). The Rocq kernel and the native checker still have the judgment. This section lists what changes, by file. It was written from the files' headers and definitions, so a part's owner may find more.

**The change in one paragraph.** `Ty` gets a second arrow constructor. `refl`, `ind` with its computation cell, and `path` with its comparison become terms, and `Wit` a class of witnesses. A premise "t is `inv`" becomes two entries, c : a ≡ b and d : |c| ≡ t, checked by typing. So the judgment, the worlds, the hooks and the evidence go, and with them the obligations that every former has for marks. Labels stay as data in three places: the declaration Δ and the diagram Θ in a BREP index, and the planar context of (SLOT-coh). Each is read once, when the arity or a cone context is computed.

**Start from `rocq/Equiv/`** (PR 2667): syntax, rules, sound checker, substitution and the first derived terms, for the core without formers. It is a design test with its own syntax. The work below brings its rules into `rocq/Kernel/`.

### Rocq

| | Files | Change | Needs | Owner |
|---|---|---|---|---|
| N1 | `Syntax.v`, `Subst.v`, `Weakening.v`, `Suspension.v`, `Duality.v`, `Kernel/Embed.v` | `eqv` beside `arr` in `Ty`; the terms `refl`, `ind`, `ind_comp`, `path`, `path_co`; witnesses. D(t ≡ u) := (Dt ≡ Du), and D of `path` by the derived inverse (`kernel-without-marks-rules.md` §2). `mark` keeps `inv`, `ps_mark` and `mix` as labels; `grpd` and `scheme` leave | — | "Settle the kernel mark judgment" |
| N2 | `Kernel/Typing.v`, `Kernel/Rules.v` | Rules for N1, from `Equiv/Rules.v`: the motive is not ⋆, a and B do not mention b and c. `ok_sub` loses its mark list. In `rule`, `arity_marks`, `declared` and `is_lift` go. `required` and `lifted` go from the premises. A former declares which of its results have the witness `cmp` or `lift(i)`, as a fixed list | N1 | "Settle the kernel mark judgment" |
| N3 | `Kernel/Worlds.v`, `Kernel/Marks.v`, `Kernel/Evidence.v`, `Kernel/Certificates.v`, `Kernel/ObjectHook.v`, `Kernel/ObjectGrades.v`, `Kernel/EndsIota.v`, `Kernel/FullMark.v`, `Kernel/SubMark.v`, `Kernel/DualMarks.v`, `Closing/Reading.v` | Remove. `Kernel/Certificates.v` is the model for the guard of (fib), so keep it as a record until fibration types are in | N2 | "Move the formalization to Rocq" |
| N4 | `Kernel/Substitution.v`, `Kernel/Presupposition.v`, `Kernel/Fuel.v`, `Kernel/Definitions.v`, `Kernel/Registry.v`, `Kernel/Library.v`, `Kernel/Transparent.v`, `Kernel/Shared.v`, `Kernel/Dual.v`, `Kernel/DualCoh.v`, `Kernel/DualIndex.v` | Redo without worlds; most get shorter. An opaque definition shows arity and type only. `Equiv/Subst.v` has the substitution cases for the new terms | N2, N3 | "Move the formalization to Rocq" |
| N5 | `DesInterfaces.v`, `DesArity.v`, `DesHeads.v`, `DesComposition.v`, `DesIdentity.v`, `Kernel/Ind.v`, `Kernel/IndExamples.v`, `CylinderMoves.v`, `Design/InvertibleCells.v` | (DES) and (CYL-ind) stop being formers. Their content is derived from (ind) and (path), as in `Equiv/Derived.v`. The lemmas of the last two files are the proofs to turn into kernel terms: closure under composites, Gray cells and coherences, uniqueness of inverse data, pseudo cells | N2 | "Decide whether the kernel needs marks" |
| N6 | `GrayMarks.v`, `GrayMarksSubst.v`, `GraySupport.v` | The side condition no longer reads marks or the (DES) shape: a coherence's context has objects and arrows, and its type has variables and coherences only. The mark rules for Gray generators become derived terms (N5) | N1 | "Build one integrated Agda kernel" |
| N7 | `DagMarks.v`, `DagOperations.v` and the other `Dag*.v` that carry marks | The certificates for (coh) need no marks. Keep the pure-CaTT checker, drop the mark tables | N6 | "Build one integrated Agda kernel" |
| N8 | `Kernel/Brep*.v`, `Kernel/Cones.v`, `Kernel/BrepPhi*.v`, `Kernel/Lift.v`, `Kernel/LiftCone.v`, `Kernel/GlobeTensor*.v` | Labels stay in the index, and in the row records of `LiftCone.v`: without the labels of its cone a directed cone would pass for a pseudo limit (`reviews/grpd-items-under-equiv-check-2026-12-23.md`, F2). `op_arity` and `cone_ctx` add the two entries of Inv for each label (`ps` and `mix`: of Inv(□)), and the legs give them. Comparisons have the witness `cmp`, lifts `lift(i)`. The table of allowed labels with the condition on base parts goes in **together with** the labels: without it an `inv` label on an operation identifies objects | N2; □ needs N9 for gaps | "Encode BREP at general diagrams and its inverse laws" |
| N9 | `Kernel/Gap.v`, `Kernel/GapMarkExamples.v`, `Kernel/Multimap*.v`, `Kernel/SlotCoh*.v` | The gap judgment goes. mix(P\|Q) is Inv(□_t), with □_t the Gray cell of spec §8.1. ≡ at multimap types, \|c\| at every gap, the witness `data` in the last gap only (the other gaps are derived). (SLOT-coh) keeps labels on cell variables of its planar context, and an instance supplies an element of Inv for each. `const` for (A1), (C1′), (CONN) | N2, N8 | "Settle chapter 8's multimap judgment" |
| N10 | `Kernel/Full*.v` | FULL at a list of entries Inv(c(x)) and fibration types about c(x). ι, ⟨h; π⟩ with evidence in the substitution, and pr(q) in place of (FULL-mark). No condition on where x occurs | N2 | "Prove SUB's binder laws" |
| N11 | `Kernel/GAbs*.v`, `Kernel/GrpdCotensorExamples.v` | A `grpd_1` premise becomes the two entries of its datum | N8 | "Derive groupoid marks from the core" |
| N12 | new file for fibration types | Cocart, Cart, Dist, DistPres, CC with projections, (fib) with its guard for cell clauses too, then descent. Replaces R6 | N2, N8 | "Settle the kernel mark judgment" (fibration types), "Encode BREP β on cells and telescopes" (descent) |
| N13 | `Kernel/Names.v`, `Kernel/ObjectGradesExamples.v`, `Kernel/ObjectHookExamples.v`, `Kernel/HookExamples.v`, `Kernel/SchemeMarkExamples.v`, `Kernel/CertificateExamples.v`, `Kernel/Sub*.v`, `Kernel/Examples.v`, `Kernel/SharedExamples.v` | `Names.v`: the names of N5 and the hook and evidence fields go. The examples of removed parts go. The others are restated | all | "Move the formalization to Rocq" |
| N14 | `Schemes/*.v`, `Descent/*.v`, `Naturality/*.v` | `Schemes/` is a model of the scheme extension and stands as a record. `Descent/` and `Naturality/` contain statements about marked cells, to restate where N12 or R10 uses them | N12 | "Encode BREP β on cells and telescopes" |

N1 and N2 come first and block the rest. N5, N6 and N10 can then run at the same time, and N8 beside them. The refused examples of today are to be kept in their new form, among them: a composite as witness `coh`, an arrow in place of l or r, motive ⋆, a cell clause of (fib) that uses the instance being defined, an `inv` label on an operation with an unlabelled base part, and a `grpd_1` sort over a base without it.

### Native checker (`checker/src/`)

Owner of K1–K6: "Build a runnable kernel checker and dogfood proofs".

| | Files | Change |
|---|---|---|
| K1 | `syntax.rs` | `Ty` gets ≡; `Tm` gets refl, ind, comp, path, path° and `Wit`. `Marks`, `EvK`, `DesKind`, `TrK` go; labels stay on entries of declarations and diagrams |
| K2 | `check.rs` | Typing for K1. Remove `has_mark`, `inv_raw`, `gray_inv`, `obj_marks`, `full_mark`, `sub_mark`, `generic_op_mark`, `trunc_kind`, `trunc_witness` and the evidence cases. FULL, BREP and descent take elements of Inv as arguments. Remove SUB and the independent η, ε⁻, β⁻ (S83, S94) |
| K3 | `cyl.rs`, `gray.rs`, `pasting.rs`, `fill.rs`, `betacl.rs` | (CYL-ind) becomes derived terms. The Gray side condition loses its marks. Fillers and β on cells carry their entries of Inv |
| K4 | `elab.rs`, `elab/rw.rs`, `insert.rs`, `rewrite.rs`, `parse.rs` | The elaborator takes over the decision "is this cell invertible": it builds c and d by the closure lemmas. Surface syntax stays: `f : a → b` with `inv`, and `f⁻¹`. This is the largest part, and nothing in it is trusted |
| K5 | `kexport.rs`, `agda.rs`, `dagx.rs`, `stats.rs`, `main.rs`, `dag_export.py`, `dag_compiled.py` | Export the new terms. The Agda export stops |
| K6 | `vignettes/*.ktt`, `bench/gen.py`, `README.md` | Re-run the vignettes and restate those that use evidence, SUB or `trunc n` |

K1 and K2 should follow N1 and N2, so that the two checkers agree on the syntax.

### Agda (`src/`)

Nothing is redone (see the next section). The files on marks (`Gray/Marks*`, `Schemes/*`, `Binder/Mark`, `Binder/LamInvMark`, `Binder/FullMark*`, `Binder/GapMark`) describe the earlier kernel and stand as its record.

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
