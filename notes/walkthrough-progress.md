# Spec walkthrough: progress

Anthony's piece-by-piece walkthrough of `spec/`, run in the project thread *Walk me through the system spec*. One piece per message; the next piece starts only when Anthony says to continue. `[x]` covered, `[ ]` not yet. Questions Anthony raised, and what was settled on open surface questions, are logged under each piece (decisions are also recorded in the chapter). Anthony's exact words, with the design in place at the time, are in `notes/stated-preferences.md`; entries here are summaries.

Spec version at start: main @ 2d75c32 (2026-11-21).

**2026-12-16 (thread *Finish the surface walkthrough*):** every remaining surface question (Q2.2–Q9.4) is settled by evidence under project standard 3, in `notes/surface-decisions.md`: measurements in `checker/` (`--pseudo-default`, `--infer-marks`, `--lint-marks`, sections, folded error reports, `vignettes/10-surface.ktt`), or the precedent of earlier decisions where the checker cannot yet test an option. *Corrected 2026-12-22:* one such precedent, Q0.3, was never decided, so the automatic halves of Q5.1 and Q9.4 are open with it (S87). Each decision states its basis, and Anthony can reopen any of them. These decisions are provisional until the walkthrough has covered them (`notes/stated-preferences.md` §4.1 says where to start). The reading pieces (2.1–9.9) are unchanged: they are walked with Anthony. Resumed at chapter 2 on 2026-12-14 (main @ 64137c3) in the thread *Resume the spec walkthrough*.

## Chapter 0. Principles

- [x] 0.1 What the system is about
  - Q (Anthony): is "lax transformations as 2-cells" a truncation at dimension 2, like (∞,2) ⊂ (∞,ω)? Answered: no; laxness is an orientation axis, not a dimension axis, and every level of Fun^lax is lax (maps A ⊗ Dⁱ → B). The more general direction is uniform L (directed interchange inside objects too), which the kernel took. *Correction (2026-12-16): that answer treated more general as matching 𝒦. It does not: 𝒦's homs Fun^lax(B, C) are ordinary ω-categories, so 𝒦 is two-tier. Anthony then switched the kernel to two-tier L (`notes/archive/kernel-uniform-vs-two-tier.md`).* Worked picture of D¹ × D¹ vs D¹ ⊗ D¹ and of a lax modification given.
- [x] 0.2 No universes
  - Q (Anthony): what are the practical limitations, beyond rephrasings? Answered: no large recursion (families by recursion), no encode–decode (EX had to be a rule), no power objects, no categories of structures as objects (Set, Grp, presheaves), object-indexed diagrams as fibrations, quantification over objects only outermost.
  - Q (Anthony): System F has impredicative ∀ without a universe; could (co)end calculus be adapted? Answered: yes in principle, as a binding end former; corrected my earlier "no impredicative definitions". Sub-findings: S15 (§0.1 vs §0.2 contradiction), F10(c) (which ends are sound).
  - Finding (Anthony): the resulting growing list of extra rules is unacceptable. Logged as ledger F10.
- [x] 0.3 Universal properties are witnessed by cells
- [x] 0.4 Lax by default, the most general version first
  - Correction sent: my first message said one `ord` mark per object recovers plain behaviour. After E13 (PR #398) it recovers invertibility only for operand-pure heads and none of two-tier L's extra coherences. Finding S16, resolved the same morning by PR #404 (`ord` = inner letters trivial, rule (COH-ord)); told Anthony. Pending for chapter 3 surface questions: whether to keep the invertible-only `ord` as a weaker mark (Anthony's choice); E15 (mixed heads) open.
  - Q (Anthony): was the marker system thought through; what alternatives, or was it forced? Answered: partly forced (pseudo is a property of lax cells, recursive; no definitional equality), alternatives for getting pseudo back were compared, alternative forms of marking were not. Finding S17.
- [x] 0.5 The kernel and the surface are kept apart
- [x] 0.6 Decidability of checking
- [x] Q0.1 (surface question): Which composition order does the user write?
  - **Decided:** Option A, diagrammatic only; principle: align surface with kernel, ignore historical convention. Application written `x ; F` (the notes' inference from the principle).
- [x] Q0.2 (surface question): Are objects written as types or as terms?
  - **Decided:** Option A, kernel form `x : ⊤ → C` (also settles Q6.1). Users define abbreviations like `El(C) := ⊤ → C` themselves; surface must support user-defined abbreviations.
- [x] Q0.3 (surface question, added 2026-12-14, S19): How is coherence bureaucracy handled? **Settled by evidence 2026-12-30 (S87), not by any stated preference: strictness, always on (`spec/10-surface.md` §10.2).** Before that it was open (corrected 2026-12-22). This was recorded as answered in favour of insertion. That was wrong. Anthony's words (2026-12-14, replying to a description of an elaborator that inserts associators and unitors as kernel terms): "hmm, if that can be done everywhere, then this is more convenient than switches. It's essentially something like an "auto" proof feature. If the choice is between this and switches, I'd want this." On 2026-12-22 Anthony said that reading this as a decision was wrong ("I never agreed to that"). The remark is conditional on insertion working everywhere. That is not yet the case, since the filler refuses some holes (`notes/conservativity-reduction.md` §7.3). It was also made when the kernel was uniform L. In Anthony's words (2026-12-22): "that question was asked when we were using the old Uniform L design, which was significantly more restrictive in terms of its options. In particular, we disproved the possibility of having proper semi-strictness in that setting, which is why this question even came up." So the remark has no standing over two-tier L, where semistrictness has not been disproved. **Q0.3 is open.** Bounds on definitional strictness (interchange never; A,U only at `ord` objects) are theorems, recorded in `notes/surface-conservativity.md` §5.

## Chapter 1. Core syntax

- [x] 1.1 Raw syntax
- [x] 1.2 Judgments
- [x] 1.3 Pasting contexts
- [x] 1.4 The coherence rule
- [x] 1.5 Metatheorems
- [x] 1.6 Signatures (presented with heads, after S27(a) landed; Agda S27(b)–(c) still open)
- [x] Q1.1 (surface question): Names or positions. Decided: A, distinct names, no shadowing.
- [x] Q1.2 (surface question): How much of a coherence the user writes. Decided: B (top-dimensional arguments), names as abbreviations. (A proposal Anthony agreed to.)
- [x] Q1.3 (surface question): How pasting contexts are presented. Decided: A′, ordinary context in any order, canonicalised. (A proposal Anthony agreed to.)

## Chapter 2. The lax core L

- [ ] 2.1 Notation
- [ ] 2.2 The side condition
- [ ] 2.3 Examples
- [ ] 2.4 Which coherences are invertible
- [ ] 2.5 The implemented checker
- [ ] 2.6 The generality ordering
- [ ] 2.7 Dualities
- [x] Q2.1 (surface question): Which setting a development starts in. *Removed before it was walked (S31, 2026-11-24): file-level switch settings were replaced by per-object split marks; how those are supplied is part of Q3.3.*
- [x] Q2.2 (surface question): How a horizontal composite across objects is written. **Settled by evidence (2026-12-16):** B, the ∂⁻-layering. `notes/surface-decisions.md`.
- [x] Q2.3 (surface question): How a failed side condition is reported. **Settled by evidence (2026-12-16):** B + C, with definitions folded (K6). `notes/surface-decisions.md`.

## Chapter 3. Invertibility markings

- [ ] 3.1 Notation
- [ ] 3.2 Judgments and marked declarations
- [ ] 3.3 Rules
- [ ] 3.4 Recursive pseudo
- [ ] 3.5 Pseudo = L + marks
- [x] 3.6 (Removed 2026-12-16 with the switch to two-tier L; archived in `notes/archive/uniform-l-alternative.md`)
- [ ] 3.7 The form of the marks, and saturation (added 2026-11-22, S17)
- [x] Q3.1 (surface question): Where marks are written. **Settled by evidence (2026-12-16):** M1. `notes/surface-decisions.md`.
- [x] Q3.2 (surface question): Whether `ps` and `ps*` are both visible. **Settled by evidence (2026-12-16):** B, no `pseudo` abbreviation. `notes/surface-decisions.md`.
- [x] Q3.3 (surface question): How object marks are supplied. **Settled by evidence (2026-12-16):** A + D (sections, used-only scoping); B only as lint/report, since 15 of 20 marked checks have several incomparable minimal markings. `notes/surface-decisions.md`.

## Chapter 4. Context checking

- [ ] 4.1 Coherence contexts
- [ ] 4.2 Bases are read weakly
- [ ] 4.3 Finite presentations over every base
- [ ] 4.4 Above the kernel: the fast path ⊢hpol
- [ ] 4.5 What the limit rules actually need from a base
- [x] Q4.1 (surface question): Whether the user sees ⊢hpol. **Settled by evidence (2026-12-16):** C, report only (re-test with 2-dim diagrams, S73(b)). `notes/surface-decisions.md`.
- [x] Q4.2 (surface question): How bases are written. **Settled by evidence (2026-12-16):** A, contexts. `notes/surface-decisions.md`.

## Chapter 5. Derived constructions

- [ ] 5.0 Which core the constructions are valid in
- [ ] 5.1 Relative coherence (RC)
- [ ] 5.2 Naturality of coherences (N)
- [ ] 5.3 Cylinders and the Gray tensor of contexts
- [ ] 5.4 Cones, cocones and transfor shapes
- [ ] 5.5 Canonical Gray terms (introducing a lax cell from components)
- [x] Q5.1 (surface question): Whether derived constructions are visible as names or only as elaborator output. **Settled by evidence (2026-12-16):** C, both. The automatic half is the strictness of Q0.3: cells between ≈ ends are inserted, and others are named or written `?` (2026-12-30, S87). `notes/surface-decisions.md`.
- [x] Q5.2 (surface question): How much of the generated term the user sees. **Settled by evidence (2026-12-16):** B, stored by reference. `notes/surface-decisions.md`.

## Chapter 6. Limits and representables

- [ ] 6.1 The limit object and its universal cone
- [ ] 6.2 The universal filler (horn form)
- [ ] 6.3 Colimits
- [ ] 6.4 Weighted limits
- [ ] 6.5 Derived objects
- [ ] 6.6 Elements and representables
- [x] Q6.1 (surface question): Element notation. **Settled by evidence (2026-12-16):** kernel form, with Q0.2 (2026-11-23). `notes/surface-decisions.md`.
- [x] Q6.2 (surface question): How diagrams are given to `lim`. **Settled by evidence (2026-12-16):** A, named shapes as user abbreviations. `notes/surface-decisions.md`.
- [x] Q6.3 (surface question): Whether lax is the default marking. **Settled by evidence (2026-12-16):** A, lax unless marked. `notes/surface-decisions.md`.

## Chapter 7. Free objects

- [ ] 7.1 How a universal property is stated
- [ ] 7.2 The free object on a context (A1 = R-A)
- [ ] 7.3 Attaching a cell (A2), derived
- [ ] 7.4 Free object as a lax colimit of the point
- [x] Q7.1 (surface question): How free objects are named. **Settled by evidence (2026-12-16):** A, named by `let` (two declarations of one context are one object). `notes/surface-decisions.md`.
- [x] Q7.2 (surface question): How lifts are written. **Settled by evidence (2026-12-16):** B, pattern matching with β inserted. `notes/surface-decisions.md`.

## Chapter 8. Closed structure: the Gray biclosed rules

- [ ] 8.1 Judgments
- [ ] 8.2 Corollas
- [ ] 8.3 Rows, cuts and directed cuts
- [ ] 8.4 Derived rules
- [ ] 8.5 Conservativity over L
- [ ] 8.6 What the closed structure does not change
- [x] Q8.1 (surface question): How multimaps are written. **Settled by evidence (2026-12-16):** A, `(X₁, …, Xₙ ▸ Z)`. `notes/surface-decisions.md`.
- [x] Q8.2 (surface question): Which residual names the user sees. **Settled by evidence (2026-12-16):** A, `A\C` and `C/A`. `notes/surface-decisions.md`.
- [x] Q8.3 (surface question): Whether currying is explicit. **Settled by evidence (2026-12-16):** B, implicit currying. `notes/surface-decisions.md`.

## Chapter 9. Ordinary mathematics

- [ ] 9.1 h-levels
- [ ] 9.2 Descent (DESC)
- [ ] 9.3 Initial models (INIT)
- [ ] 9.4 Families, induction and the natural numbers
- [ ] 9.5 Quotients and the integers
- [ ] 9.6 Function sets
- [ ] 9.7 Colimits indexed by objects
- [ ] 9.8 Lax functors
- [ ] 9.9 Filler tactics (admissible, no rule)
- [x] Q9.1 (surface question): Whether `trunc n` is written or inferred. **Settled by evidence (2026-12-16):** B, formers inferred, variables declared. `notes/surface-decisions.md`.
- [x] Q9.2 (surface question): How INIT instances are introduced. **Settled by evidence (2026-12-16):** A, positive context with `let`. `notes/surface-decisions.md`.
- [x] Q9.3 (surface question): How descent data are supplied. **Settled by evidence (2026-12-16):** B, recursion syntax over DESC₀. `notes/surface-decisions.md`.
- [x] Q9.4 (surface question): Whether the filler tactics run automatically. **Settled by evidence (2026-12-16):** B, automatic fill. Since Q0.3 (2026-12-30, S87), a gap between ≈ ends is closed by strictness, and other holes are filled where the user writes `?`. `notes/surface-decisions.md`.

## Findings raised during the walkthrough

- S36 (2.6): object marks (ord, grpd_k) could not reach defined objects; fixed by the markings thread.
- S32 (2.3): a development must not choose its class of models (models stay a justification tool).
- S31 (2.3): per-file switch settings may be unjustified; proposal to drop them.
- S30 (2.2): completeness of the lax side condition is unstated.
- S29 (2.2): §2.2 frames SC as computed in a strict theory; should present it as a combinatorial test with soundness alongside.
- S28 (1.6): user postulates removed; the signature is closed to users, and assumptions are context variables.
- S27 (1.5): how kernel extensions enter (closed constants vs substitution-applied heads) is under-specified; metatheory doesn't cover limit formers.
- S26 (1.1): §1.6 forbids the binders §0.2 allows.
- S24 (0.6): `⊢hpol` is an optimisation but sits in the kernel; move it to the conservative-extension layer.
- S19 (0.5): Anthony endorsed strictness in the user-facing language, "just not the core". "Opt-in" and "two of three as a decision" were errors in the record (`notes/stated-preferences.md` §1). The S19 policy of trusting surface layers by proof was replaced by kernel re-checking (S62); for an always-strict surface that is open (S87).
- S18 (0.5): the spec carries history ("an earlier version of this section").
- S17 (0.4): alternatives to the form of the marking system never compared.
- S16 (0.4): marks no longer recovered two-tier L from uniform L. Resolved by PR #404 / #406.
- S15 (0.2): chapter 0 contradicts itself on internal quantifiers.
- F10 (0.2): the universe-free rule list keeps growing; seek a small general set of principles that closes it.
