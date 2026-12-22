# What is still needed before the design has no ambiguities

> **Archived 2026-12-22.** Snapshot of open design questions on 2026-12-14. Replaced by `open-issues.md`.

> **Current state (2026-12-16):** this is a snapshot of 2026-12-14. Many items have since closed; the live list is `open-issues.md`. The text below is the research record and may describe superseded designs.

*Compiled 2026-12-14 by the thread "Map remaining design ambiguities", from `spec/` (main @ 0ffd2f9c), `notes/design-decisions.md`, `notes/open-issues.md`, `notes/conjectures/` and the outbox. Ledger IDs refer to `open-issues.md`. This note is a map, not a decision record: each item points to the ledger row that tracks it.*

*Update 2026-12-14 (LSF, `limits-free-soundness.md`): D2, D4, D14 and E8 are closed; E11, C5a, B4, B17, B20, B21, B23 and C3 are reduced to [argued] steps awaiting an independent check. The rows of §2 for limits, free objects and derived constructions are updated in the ledger.*

*Update 2026-12-14 (review, `limits-free-soundness.md` §10): the independent check is done. Proposition C (restated), C5w, Proposition T and C3a pass. §5's universal-property route to transfor composition is circular, so B4 composition is proved only where the composite context is homotopical (B4-g open). B17 covers unmarked diagram generators only (B17-m, B17-o open).*

## 0. Reading guide

Every open item falls into one of three kinds.

- **Design choice (D).** The spec does not yet say what the rule is, or says "proposed". Two systems that both satisfy the spec could differ here.
- **Proof obligation (P).** The rule is fixed. What is missing is a proof that it is sound, complete, conservative or decidable. A failed proof can reopen the design. The item names that risk where one exists.
- **Formalization gap (F).** The rule and its proof exist on paper (or as a verified researcher answer), but the Agda development does not yet check it. Standard 9 requires the check. A gap here does not leave the design ambiguous, but it can hide a defect.

In one sentence: the **kernel** is close to fully specified. What remains is one real choice about how `inv` is decided in the uniform core (§1.2), a handful of "proposed" rules awaiting adoption (§1.3–1.5), and about twenty **surface** questions that the spec leaves to Anthony on purpose (§1.6). Most of the ledger's open rows are proof obligations or formalization gaps, and none of them currently has an active owner (§4).

## 1. Genuine design choices

### 1.1 Core rules (chapters 1, 2, 4): settled, with one reopening risk

- Chapter 1 (syntax, pasting contexts, `coh`, heads and binders) is fixed and Agda-checked.
- The lax core's side condition is fixed: it computes in F_V with the inner letters into `ord` objects killed (split marks removed 2026-12-14, `design-decisions.md` §11, ledger S48). The operation clause uses the forced lift with **generator support**, (D-gen), adopted 2026-11-29 (§5.10). The coherence clause is Var-shaped in every row (S30, PR #591).
- Context checking is fixed: bases are read weakly, and `⊢hpol` is an optimisation above the kernel (§2.7, S24).
- **Reopening risk (P, S30).** (D-gen) rests on Lemma 6.2 of `lax-sc-completeness.md`. Two inputs of its clause 2 are only [argued]: F = ν on linear diagrams, and that the sesquicategory compositions reduce to ∗_{d−1} and whiskering. `design-decisions.md` §5.10 states that a failure of either reopens the choice between (D-gen) and (E). Soundness of uniform L in two-tier models also goes through Theorem 6.4 (translation by two-tier fullness), on paper only.

### 1.2 Invertibility marks in the uniform core: the main open kernel choice (D)

Chapter 3 currently decides `inv` and `ps` by a fixed list of propagation clauses (OP-inv_S′, INV-fac_V, COH-ord, PART-ord and the rest). These clauses are sound but not known to be complete. The unified-engine proposal (S37, U1) would replace them by one judgment read in the free model F_E(Δ)[M⁻¹]: a cell is `inv` iff it becomes invertible there. Whether the kernel can adopt U1 depends on whether that is decidable.

- Over all admissible theories it is undecidable (verified 2026-11-29).
- For the five fixed theories (𝔉 and the four V + S settings), the in-house result decides it letterwise through dimension 3 (U1.4).
- **Filed and verified 2026-12-14 (thread "Settle the uniform-L mark judgment"; decision in `design-decisions.md` §6):** a researcher answer to `free-model-invertibility-r2.md` (now in `answered/`), appended 2026-12-03. It claims three things. Invertibility is decidable in every dimension at the Gray endpoint 𝔉, by a top-row test on Steiner tableaux. In all four directed theories the **letterwise test fails**: there is a two-letter counterexample on a 3-dimensional diagram, with a separating algebra. Whole-term invertibility there is only semi-decidable by certificate search, and whether it is decidable remains open.

It was verified. The kernel had to choose one of three readings of `inv` in V + S:
1. keep the clause list (decidable, sound, provably incomplete);
2. adopt U1 with a certificate (evidence) premise, which makes `inv` checkable but not inferable (this is S21's evidence layer, §3.7, still "proposed");
3. adopt U1 at 𝔉 only and use clauses in V + S.

Related open design items in the same area:
- **E15:** marks on heads where only some objects are `ord`. (a) Is SC in F_m decidable? (b) Is the target object's mark enough? (b) is expected to be no.
- **S36:** object marks (`ord`, `grpd_k`, splits) on object *terms*. There is no rule per former yet, so ℕ, ℤ, limits, ⟦Γ⟧ and ‖A‖_n cannot carry marks, and nothing relates `ord` to chapter 9's `trunc n`. This is a gap in the spec, not just in its proofs.
- **S35(d):** mark schemes beyond Inv, Ps and Grpd_k (projections, ∀-clauses).
- **S11 (j′):** completeness of PART-ord against non-canonical translations (completeness against the canonical one was proved, #645).

**Settled 2026-12-14** (`design-decisions.md` §6): readings 1 and 3 coincide at 𝔉 (the clause list is already exact there, Proposition 6.1), and in V + S the kernel takes reading 1 plus reading 2: the clause list, the new clause (INN-fac_χ), and the certificate premise (COH-cert). What remains is decidability in V + S (`outbox/free-model-invertibility-r3.md`, together with E15(a)) and the Agda encoding of (COH-cert).

### 1.3 Limits, colimits and free objects (chapters 6, 7) (D, small)

- Limits: the design is done (B7). P and L share the specified shapes and the horn-form filler, and differ only in which comparisons are certified.
- **Colimits: primitive or INIT instance?** S37(g) adopted ⟦Γ⟧ := μ(Δ_Γ) in the binder kernel (`Binder/FreeAsInit`). colim as μ(Cocone) is "held until U4.1 at level n" (S37(e), REP soundness). Until that is settled, chapter 6 §6.3 and chapter 9 give two readings of colimits.
- **S23 (stale):** "free objects as INIT instances" is still listed open, but S37(g) adopted it in Agda. The spec's chapter 7 should say which reading is primary.
- **S26m:** one ⊤ (as lim_ε) versus look-alike heads. A choice in the Agda signature that the spec implicitly makes (one ⊤).

### 1.4 Closed structure (chapter 8) (D, small)

The five rows and GB-shape are adopted. **L-× (contraction at `grpd_2` targets) is still "proposed"** (F8b, spec §8.8 and §9.6). The evidence for adoption is in: sound for sets and for every κ-local target (= (∞,1)-categories, verified 2026-11-21), maximal, and it derives function sets (F8). Without it the kernel has no projections out of ⊗. What remains is a decision record (`design-decisions.md` §3) and the spec change. F8c (another route to F8) is moot once it is adopted.

### 1.5 Ordinary mathematics and (co)inductive formers (chapter 9) (D, medium)

DESC and INIT are the two general principles, and neither derives the other (F12). Open choices:
- **h-level introduction clauses.** T-hom⁻ must exclude n = 0 (now stated). T-init without cell variables is adopted. Whether T-graph and T-loc stay rules or become theorems depends on F10d and F10g (encode–decode, sketches). A complete clause with cell variables is impossible (Adian–Rabin), so further clauses (Gersten weight test, homotopical polygraphs, F11d) are optional sound extensions whose inclusion is a choice. The directed form waits on B24.
- **U-⊔ / U-∅ (F12d).** These are proposed as a rule weaker than DESC. Given that DESC is in the kernel, they matter only if DESC is ever restricted. Decide whether to list them as a derived rule or drop them.
- **G_k and G⁺ (F10g, F11c).** These are rules if the derivations from DESC and DJ fail, theorems if they succeed (sketches say theorems).
- **Coinductive objects.** Streams and constant-arity M-types come from INIT (F12b). Dependent-arity M-types need universality of coproducts (F12c, verified). No coinductive former is needed if DESC stays, so there is no open choice here unless DESC is weakened.
- **Universe-free closure (F10).** Whether DESC + INIT + the limit, colimit and closed rules close the list of "universe-shaped" rules. Every former ad hoc rule now has a derivation (sketch level for several), so the remaining work is proof, not choice.

### 1.6 Surface language (D, deliberately left to Anthony)

The spec makes no surface decisions. Anthony decided Q0.1, Q0.2 (which also settles Q6.1), Q1.1–Q1.3, and Q0.3 (2026-12-14: no definitional strictness; associators and unitors inserted automatically as kernel terms). Correction 2026-12-14: an earlier version of this line said he decided "the surface may strictify two of associators, unitors and interchange"; that was him recounting a theorem, not a decision (S6/S19). The walkthrough stopped before chapter 2 (`notes/walkthrough-progress.md`; its thread was resolved 2026-12-02). Twenty questions remain open: Q2.1–Q2.3, Q3.1–Q3.3, Q4.1–Q4.2, Q5.1–Q5.2, Q6.2–Q6.3, Q7.1–Q7.2, Q8.1–Q8.3 and Q9.1–Q9.4. Each has options and a comparison in its chapter.

The one surface feature already chosen has an open proof obligation. **S19(a): strict associativity and units over a kernel with directed interchange.** The prompt is ready to send: `notes/conjectures/outbox/semistrict-surface-conservativity-r4.md`. It is proved over plain CaTT and two-tier L, but not over uniform L.

## 2. Proof obligations (rule fixed, proof missing)

Ordered by how much of the design rests on them.

| Area | Item | What is missing | Risk to the design |
|---|---|---|---|
| Lax core | S30 | Lemma 6.2's two [argued] inputs; Theorem 6.4 (uniform → two-tier by translation) beyond paper | reopens (D-gen) vs (E) |
| Marks | E5 | Conjecture 3.2: P = two-tier L + marks, syntactic half (realize the strict inverse as an L⁺ term) | §0.4's generality claim |
| Semantics | E11 | sound weak interpretation of L (L's coherator); strict substitution vs (∞,ω) | blocks C5a, B4's soundness under P |
| Limits | B17, B4 | (∞,ω) Theorem A for general Γ; composition of transfors over higher generators | soundness of chapter 6 beyond the strict model |
| Free objects | C3 (closed 2026-12-22) | none: since decision C2, LIFT at all levels is sound from INIT; C3 was the superseded direct route | none |
| Free objects | B20, B21, B23 | free object = lax colimit of the point in dimension ≥ 3; Step B; horns are cones | none (redundancy results) |
| Derived constructions | D2, D3 remainder | RC for contexts that are not strong Steiner (equivalent to homotopicality) | only for Gray tensors of such contexts |
| Derived constructions | D4 (G4), D14, D15(b), E8 (CT) | associativity of ⊗ on contexts; cube bracketings; laws of vertical composition; canonical Gray terms for general pairs | none known |
| Marks | U1.3′, E15(a), S37(e) | see §1.2 and §1.3 | decides §1.2 and §1.3 |
| Ordinary math | F10d, F10g, F11c, F11e, F3c, F12d check | encode–decode, G₁/G_k from DESC, directed squash, T-lim/T-hom against `ctrf`, independent check of U-⊔ | decides §1.5 |
| Cost | E9 | polynomial bound for the side condition on shared terms | none (decidability is proved) |
| Surface | S19(a) | conservativity of strict A + U over uniform L | the chosen surface feature |

## 3. Formalization gaps (standard 9)

The largest gap is that **no checker implements the kernel's actual rule.** The certified checker is two-tier L. The uniform checker (`Uniform/Kernel.agda`) is sound and complete *relative to* the free objects F_{V+S}, whose layers are not constructed in every degree (S3a; S3d follows). Other gaps:

- **Above-kernel components trusted by re-checking** (S20): the RC generator (C1c, the Python tools), the naturality filler in every dimension (C1d/S26h), the sharing-aware checker (G6), and the general typing of cones (B22).
- **Limit rules:** B1–B3 and B15–B16 (horn form beyond n ≤ 1, the d = 4 collapse).
- **Binder kernel as one signature:** S26b–S26m and S27(e′) (limit, colimit, Gray and free-object heads, presupposition, positivity, one ⊤).
- **Marks:** E4 (DES), S21(a), S35 (e′, f), S37(c) (marks as clause lists).
- **Models:** A5 (ν for merely loop-free bases), C5c and C5d (literal 𝔖, named bases), D7g (no reverse cells for directed instances), D15(a) (D³ certificate or lift typing theorem).
- **Context checking:** B26 (obligations of the `⊢hpol` fast path).
- **Ordinary math:** F10f part 3, F11f review.

## 4. Ledger state found by this audit

1. **Every owner is finished.** All 63 earlier threads are resolved, the last on 2026-12-07. Under the ledger's own rule ("a thread that has finished its task does not own anything"), every row not closed is unowned. About 95 rows are affected, including every "in progress" row. The thread table at the top of `open-issues.md` still says "active" for most of them. `open-issues.md` now has an ownership-audit section mapping each open row to a proposed new thread (T1–T7). The coordinator starts those threads.
2. **(Resolved 2026-12-14: verified and filed.) An unverified researcher answer was sitting in the outbox.** `outbox/free-model-invertibility-r2.md` received Researcher Response 1 on 2026-12-03 (commit 0ffd2f9c, with two scripts in `scripts/e6/`). The ledger still lists it as "ready to send", with "Sent, awaiting response: none". It needs verification and filing to `answered/` (proposed T1).
3. **S23 vs S37(g):** S23 is still listed as open, but S37(g) adopted ⟦Γ⟧ := μ(Δ_Γ) (proposed T3).
4. **Spec walkthrough paused** at chapter 2 with its thread resolved. The surface questions have no thread (proposed T7).
5. Rows whose status cell is an owner name and whose owner cell is a status (S28, S29, S31–S34) are swapped columns. They are cosmetic and left as they are.
