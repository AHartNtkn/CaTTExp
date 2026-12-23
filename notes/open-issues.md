# Open issues

*The single list of known open items for the project (project standard 10). Rewritten 2026-12-23 against `spec/kernel-summary.md`: rows about rules that are gone are closed, and the others are restated in terms of the present rules. The full earlier text of every row, the old list of threads and the log of researcher questions are in [`archive/open-issues-history-2026-12-23.md`](archive/open-issues-history-2026-12-23.md).*

## How to use this file

- **Every thread that finds an open item adds a row here, and every thread that closes one moves its row to [`closed-issues.md`](closed-issues.md) with a pointer to the result.** Do this in the same PR as the finding.
- **Adding a kernel former** (from S78(d), 2026-12-16): the thread re-checks it against `primitive-audit.md` §4 (is it a standard definition rather than a new primitive?) and records the result on the former's row.
- **Status** is one of:
  - **in progress**: an active thread has this item on its checklist;
  - **out to researcher**: sent to an external researcher (internal attempts still continue, per standard 2);
  - **unowned**: nobody is working on it. Under standard 0 the coordinator starts a thread for it.
  - **blocked**: cannot advance until another item closes. The blocker is named, and adjacent work is listed.
- **Owner** is a thread, named by title and id. A thread that has finished its task does not own anything: items it left behind are listed as unowned, with the finished thread named as "former area" for context.
- **Keep a row short:** what the question is in today's terms, what is left, and who owns each part. History goes in the note or review that the row cites.
- IDs are stable. Do not renumber; retire an ID by moving its row to `closed-issues.md`.

## The kernel, on paper

| ID | Item | Status and what is left | Owner |
|---|---|---|---|
| E11 | **Soundness of the kernel on the sheet, in one place.** Every rule should have a proof that it holds in Cat_ω, and Theorem R (every term is natural in diagram models, which is why (nat) and (nat-β) are sound) should have a case for every rule. The table of rules in `kernel-coverage.md` is still the one for the kernel with marks. Also to settle: whether the reference model is the inductive or the coinductive one. | Argued. The statement for the present rules is `theorem-r-proof.md` §S, and the facts it rests on are in `kernel-soundness.md` §§60–62. Left: make `kernel-coverage.md` a table of the present rules, with proof, reader and model for each, and state the choice of model there. | "Prove the whole kernel sound" (table, model); "Review the conservativity reduction proof" (Theorem R) |
| S107 | **Canonicity: closed terms compute.** Every closed cell over a free shape is ≡ to a CaTT term, and every closed natural number is a numeral. | Argued and read for the rules on the sheet, except §16 of `canonicity-new-kernel-assembled.md` (the core as the last groupoid over Y, with a groupoid datum on the carrier). An algorithm is written and read (`canonicity-algorithm.md`) and not implemented. Left: a reading of §16, and the implementation. | reading of §16: **none**; implementation: "Build a runnable kernel checker and dogfood proofs" |
| S40 | **Chapter 8, maps with several inputs.** One coherence rule over planar trees covers composition, the coherence of slots and the unit case (`one-pasting-rule.md`, spec §8.1). The separate rules for gaps and slots are gone. | The rule is on the sheet and read. Left on paper: a second look at §4 of `one-pasting-rule.md`, which changed after its reading; and a reading of `reviews/cut-goals-higher-levels-2026-12-23.md`, which derives cutting a cell into a list at every level. Left in Rocq: that the planar table does not see definitions (`Core/PlanarNatural.v`, PR 3408, in review), cells at several vertices with the input word, dimension above 2, cells of type ≡ in a gap, and taking out the older heads for slots and planar substitution. | "Settle chapter 8's multimap judgment" |
| S76 | **Opaque definitions add no power.** A definition is checked once and no rule sees its body. Unfolding all definitions must turn every derivation into one without them. | Argued and read for the present rules (`opaque-definitions.md` §4.5; `reviews/opaque-unfolding-check-2026-12-23.md`), and proved in Rocq for the rules that `Core/` has. Left: check that the sheet states (nat) at cells with the type that its program computes, which the argument needs. *Low priority:* suspension of an opaque definition. | "Rewrite the kernel summary sheet" (sheet); "Build one integrated Agda kernel" (rest) |
| S108 | **Results lost with the fibration types.** Transport, base change, universality of colimits, colimits of families and lists over n-categories are derived again, and the last three proofs have been read (`lost-results-still-wanted.md`, `reviews/colimits-fibre-by-fibre-check-2026-12-23.md`). | Left: "a cell of level ≥ k into an object with a `grpd_k` datum is invertible" at a gap that is not the last, for k ≥ 2, and the matching statement for targets: decide whether a wanted result needs them, and derive them if so. | "Verify the repaired inner interchange proof" |
| S109 | **Can a rule still go?** The audits of the finished sheet (`rules-from-wanted-results.md`, `what-could-still-go.md`) separate (prod), (nat), (nat-β), (coh-β), (img) and both cases of (effective) from the other rules by models. | Open: does (cells), "a map that is an equivalence on cells of every dimension is one", follow from the other rules? It fails in a model with a closed ⊗ where descent at → holds and descent at ≡ fails, so a proof has to use descent at ≡ or (img) (`cells-and-ghost-disks.md` §2.6, unread). The researcher question `conjectures/cells-detect-equivalences-fixed-points.md` stays out of the outbox at low priority. | "Find what was smuggled into the kernel" |
| S110 | **Checking a term is decidable, and types are unique.** | Argued for the sheet, the one descent rule included (`decidability-new-kernel.md`; §4.6 is unread). Left: the machine statement: the Rocq checker for `Core/` is proved sound, and completeness is not proved. | "Move the formalization to Rocq" (machine statement); "Check kernel derivations and decidability" (note) |
| S111 | **Is (nat) also true along a directed cell between morphisms?** (nat) is stated along a morphism h. Along a cell h ≡ h′ it follows. Along a directed cell k : h → h′ it is derived when the source S does not mention the carrier, and is open when it does, under condition (PW) (`ad-hoc-primitives.md` §2.3). | Open, low priority: no wanted result or proof uses it. The other findings of the attack on the kernel (`kernel-combination-attack.md`) are closed. | **none** (the thread that found it, "Get the groupoid core by comprehension", has finished) |
| S113′ | **Does (lift) at an arrow follow from descent at →?** It is independent iff an untruncated version of the decorated model of `cells-of-structures.md` §3 exists. That is reduced to whether ⟦D²⟧ → ΣI is invertible (`reviews/cells-of-structures-ch8-uses-2026-12-23.md` §3). | Open, low priority: the rule is wanted either way. The Rocq part has moved to S86. | "Settle chapter 8's multimap judgment" |
| S64 | **What having no universe costs.** Finite sets, BAut(F) and the category of the fibres of a given family are ordinary objects now (`wanted-rows-derivations.md` §5, `directed-classifier.md`). | Left: (a) "every functor into small sets is a colimit of representables" has a proof with the old fibrations (`universe-classifiers.md` (d)), to be redone with Fib(X) by lifts; (b) towers over ℕ whose step is contravariant, E(n+1) ≃ G(E(n)). A rule for them, (REC-core), was sketched sound and not adopted, because no development needs it (`universe-cost.md`). *Low priority.* | (a) "Extend classifiers and fibration colimits"; (b) **none** |

## Formalization in Rocq

| ID | Item | Status and what is left | Owner |
|---|---|---|---|
| S86 | **The kernel of the sheet in Rocq** (`rocq/Core/`). `rocq-kernel-against-sheet.md` compares it with the sheet rule by rule. The coherence rule, (coh-β), (eqv) and opaque definitions are in the kernel table. The first-or-last rule and planar trees are in tables of their own, for a fragment. | In progress. (a) The first-or-last rule for all signatures of the sheet: several sources, μΔ′ and ∀Δ′, N ×_P X, bases with cells, multimaps and (shape). (b) Cells of cones as derived terms, at every entry and k ≥ 2. (c) The coherence rule without the displayed labels, and that Inv(t) is a property at every level: any two elements are joined (`Core/ArrowProperty.v`), and that the joins are joined again is argued in `invertible-cells-by-coherence.md`, unread. (d) Fib(X) and (effective); `rocq-desc-plan.md` plans the older descent rules and has to be rewritten. (e) (prod), Img with (img) and (cells), `trunc n`, `grpd_k` as Inv of the universal cell, coinductive objects and Core as last structures. (f) One table with every former, and one form of limits: `BrepPhi.v` and `Structures.v` encode the same rule twice. | (a) "Prove SUB's binder laws", "Settle chapter 8's multimap judgment"; (b) "Settle chapter 8's multimap judgment"; (c) "Move the formalization to Rocq", with Inv(t) to "Decide whether the kernel needs marks"; (d), (e), (f) **none** |
| S116 | **Statements of the removed Rocq files that still make sense.** They have no counterpart in `Core/` yet; the last commit with the old files is 8151b0a9. | Open: (a) W ⊗ Dᵏ as a first structure, for every k; (b) pullbacks and partially lax limits, with ≡ entries; (c) definitions read as abbreviations; (d) one lifting rule whose rows are tuples; (e) the duality D on structures (a theorem about the kernel, which no longer relies on D); (f) the three-head paste for the boundary of ρ_f, and functorialisation of pasting contexts; (g) the descent checks at a lax 2-cell and a 3-cell, and the two countermodels. | (a) "Settle chapter 8's multimap judgment"; (b)–(e) "Move the formalization to Rocq"; (f) "Build one integrated Agda kernel"; (g) "Settle the kernel mark judgment" |
| C1d | **Cylinders and cones written by program, in every dimension.** The elaborator writes the cone of a diagram and the cylinder of a term, and the kernel checks what it writes. The filler is proved to exist for every loop-free context (spec §§5.1–5.4) and is implemented only in low dimensions. Templates for M ⊗ Dⁿ (formerly D3) are part of this. | Open. The kernel does not depend on it: where the program fails, the user writes the cell. Left: the filler in dimension ≥ 2 in Rocq (`rocq/Naturality/`, `Core/Cylinders.v`), or a check of the produced terms only. The Agda state is in the project file `rocq-handoff/naturality.md`. | "Review the conservativity reduction proof" |

## Checker and surface

| ID | Item | Status and what is left | Owner |
|---|---|---|---|
| S94 | **No program checks the whole kernel.** The native checker implements the former kernel. It has no type t ≡ u, still decides object marks, and still has FULL and DESC₀ (its `README.md`, "What the checker accepts beyond the kernel"). For Rocq see S86. | Open. The work is K1–K6 of `port-scope.md`, plus limits of diagrams with 2-cells, cells whose source mentions the carrier, and the keyword `seal`. The coverage table in §10 of the sheet describes the former Rocq kernel and has to be brought in line with `rocq-kernel-against-sheet.md`. | "Build a runnable kernel checker and dogfood proofs"; table: "Rewrite the kernel summary sheet" |
| S73 | **The rest of the surface elaborator.** Holes, `match` and families over discrete colimits work on the former kernel. | Open, after S94: families over diagrams with arrows, written with (effective); goals for maps with several inputs beyond cuts at n = 0; gaps under binders and below the top boundary. | "Build a runnable kernel checker and dogfood proofs" |
| S74 | **Showing that an object is an n-type.** `trunc n` is a datum (sheet §9): no rule concludes it, so the elaborator has to write the term. For ℕ, ℤ, ‖A‖ₙ and limits the proofs exist on paper only, so these cannot yet be used in the checker where `trunc n` is needed. | Open. Left: the terms for first structures and for limits, at every n, with the present datum δ_n. The partial terms of the native checker are for the former datum (`kernel-checker.md` K21–K24). | "Build a runnable kernel checker and dogfood proofs" |
| S66 | **What the surface may identify.** Associativity, units, whisker distribution, and coherences between such expressions may be treated as equal everywhere. Theorem F≡ says that this proves nothing new and hides no choice. Interchange may not. | Argued and read (`surface-faithfulness.md`); the decision procedure has a prototype. Left: `surface-faithfulness.md` §6, items 1–7, first the normal form for words with cells of type ≡, whether (coh-β) can be strict, and the Rocq lemmas (done for words of arrows, `rocq/Surface/WordTerms.v` and `Core/SurfaceTheory.v`; open with cells of type ≡); and congruence inside definitions and formers in the elaborator (`surface-decision-procedure.md` §5). The prompt `conjectures/outbox/semistrict-surface-heads-r7.md` asks about the kernel with marks and must not be sent: move it to `conjectures/retired/`. | "Settle what the surface may identify"; Rocq lemmas: "Verify coherence for homwise Steiner diagrams"; elaborator: "Build a runnable kernel checker and dogfood proofs" |
| S87 | **Q0.3: is the surface strict, or does it insert coherences?** Theorem F≡ (S66) shows that always-on strictness is safe, and the spec still records Q0.3 as open. | Open. Left: give the evidence for both options in the spec and settle Q0.3 by it; then trust (check the elaborated term, or rely on the theorem), whether holes are filled without being asked, and whether matching of omitted arguments works up to ≈. | "Settle what the surface may identify" |
| S65 | **Which sets of strict laws are conservative?** The surface needs only associativity, units and whisker distribution, and those are settled by S66. | Open, low priority, with no consumer: the relation on raw parallel terms; the two no-unit overlap examples with kernel typing; the reading with all cuts for three or more cuts (consecutive triples fail, spaced triples are open). | "Settle what the surface may identify" |
| S79 | **Does the way a structure is written matter?** A first or last structure is a closed index applied to arguments. One structure over Γ can be split into index and arguments in several ways, and the elaborator has to choose. Are the results always joined by a canonical ≡? | Open. `conjectures/closed-binder-declaration-choice.md` treats the former kernel; its parts about marks are moot. Closed indexes themselves are adopted in Rocq. | **none** ("Build comparison cells for closed binders" has finished its other work) |
| T7 | **Explaining the surface choices to Anthony.** Q2.2–Q9.4 were settled by evidence and are provisional until they have been walked through (`walkthrough-progress.md`, `stated-preferences.md` §4.1). | Waiting for Anthony to resume the walkthrough at piece 2.1. | the coordinator |

## Open parts without an owner

- **S86 (d), (e), (f)**, the rules that no Rocq part covers: descent; (prod), (img), (cells), `trunc n`, coinductive objects and Core; and one table with one form of limits.
- **S111**, naturality along a directed cell between morphisms (low priority).
- **S79**, whether two ways of writing one structure agree.
- **S107**, a reading of `canonicity-new-kernel-assembled.md` §16.
- **S64 (b)**, towers over ℕ with a contravariant step (low priority).

## Threads named above

| Thread | Id |
|---|---|
| "Build a runnable kernel checker and dogfood proofs" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbSc5qrka2vDFpLPLyvNFRj8` |
| "Decide whether the kernel needs marks" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gb4j83oGXCw7xa12icTXbzPC` |
| "Settle what the surface may identify" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbQpdxb1pAjK3B63fgAfH4sN` |
| "Build one integrated Agda kernel" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbFWKE1xHUsWieFfou57svBx` |
| "Verify the repaired inner interchange proof" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbVC5f8PbiKzyUuRn1XpDF9A` |
| "Settle the kernel mark judgment" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbSEfjXPScYukUsA3u84Wphd` |
| "Extend classifiers and fibration colimits" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbBFgd6dhAf4UDP7bJtDAfGf` |
| "Prove the whole kernel sound" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbEQqiZvEqQp4brkvZyQ3EaF` |
| "Find what was smuggled into the kernel" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbWaooijFjdyiZhW1a8NxiDb` |
| "Settle chapter 8's multimap judgment" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbSznBwBhPGiZ2m5DiMUiLx5` |
| "Check kernel derivations and decidability" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbV7v9XUo4t4sXtmdLJsofEW` |
| "Move the formalization to Rocq" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gb2tjZCXQV76sRexf7EAzM1V` |
| "Review the conservativity reduction proof" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbA9jgC8NB8j31qNsUxxcYcm` |
| "Rewrite the kernel summary sheet" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbVsV8MFTTDfZDbnvmdTakrr` |
| "Prove SUB's binder laws" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gbD5f5ivRV4UnyPFMS89krbk` |
| "Verify coherence for homwise Steiner diagrams" | `cmsg_018pe2CvdFGDdsWgn8Tjn5gb5w5cuCb16zAYwjVRXLG5dx` |

## Out to external researchers

Nothing is out, and nothing is ready to send. Paste-ready prompts live in `conjectures/outbox/`, and the status of every prompt and answer is in [`conjectures/README.md`](conjectures/README.md). The one file in the outbox now, `semistrict-surface-heads-r7.md`, is about the former kernel and must not be sent (S66).

## Closed

Closed rows are in [`closed-issues.md`](closed-issues.md). When an item closes, move its row there in the same PR as the result.
