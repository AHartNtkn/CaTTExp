# Which design elements follow from the aims? (2026-12-14, ledger S49): archived sections

**Archived 2026-12-22.** Sections moved out of the live note [`../vestigial-review.md`](../vestigial-review.md), with their old numbers. Reason: the inventory and the candidates describe the uniform kernel, and their items are closed or moved to the ledger; it is about uniform L, which the kernel does not use (it is two-tier).

## 2. Inventory

| Element | Where | Verdict | Reason |
|---|---|---|---|
| CaTT core: contexts, types, coh, substitution, ⊢ps | ch. 1 | keep | A1 |
| Heads h[σ] with Valid(h) | §1.1, §1.6 | keep | A1 (CaTT_lim's class) |
| INIT binder | §1.1, §9.3 | keep | A3, A6 (the one Lawvere binder) |
| lim, λ, uni over Cone/Horn | ch. 6 | keep | A1 (CaTT_lim), A2 (lax by default) |
| colim heads | §1.6, §6.3 | open, §4.4 | INIT instance, but derived syntax needs U4.6-L |
| ⟦Γ⟧, η, ⟨–⟩ heads | §1.6, §7.2 | **removed from the head table**, §3.2 | INIT instance (S23) |
| Side condition in V; forced lift; generator support | ch. 2 | keep, with one open question, §4.3 | A2; forced lift is the more general rule (§2.2) |
| Admissibility requirements 1–2 and the T₁₂ signature | §2.3 | open, §4.3 | decision-device requirements; does leastness depend on them? |
| Mixed-`ord` device V + S(Δ) | §2.3 | keep as a workaround | sound sub-procedure until E15(a) gives the exact F_m test |
| "V + S" as the kernel's theory | ch. 3, 5, 8, 9 | **reworded**, §3.3 | S48 left a parameter the kernel no longer has |
| Two-tier L, `graySide` checker | §2.5 | keep (not kernel) | implemented checker; formalization gap (T6) |
| `inv` with DES (two inverses) | §3.3 | keep | ICaTT precedent (A1); the Inv scheme |
| `ps` | §3.2 | keep | the pseudo step of A2 |
| `ps*` | §3.2, §3.4 | **removed as a judgment**, §3.1 | derivable from `ps` since S47 |
| `iord`, `ord` | §3.6 | keep | A2: the steps from uniform to two-tier L (S48 §2) |
| `grpd_k` | §3.2 | keep | Grpd_k scheme; an h-level of ω-categories |
| `trunc n` with fill, ctr, T-inv | §9.1 | **restated** as scheme Trunc_n, §3.4 | special case of the scheme mechanism |
| `inv` clause list ((OP-inv_S′), (INV-fac_V), (PS-fac_V), (INN-fac_χ), (OBJ-seg), (ORD), (PART-ord), …) | §3.3, §3.6 | open, §4.1 | each is a special case of (COH-cert) in derivability |
| (COH-cert) "the head carries a certificate" | §3.6 | **reworded**: a premise of the mark derivation, §4.1 | marks are proof-irrelevant (§3 preamble) |
| Evidence layer, (INV-clock) | §3.7 [proposal] | open, §4.1 | one special infinite-tower pattern |
| Entailment table | §3.2 | keep | the list of proved instances of U3 inclusion (S39(b)) |
| Schemes | §3.9 | keep | A7 (P7) |
| Weak reading of bases; ⊢hpol above the kernel | ch. 4 | keep | A5 |
| Chapter 5 (no rules) | ch. 5 | keep | derived algorithms |
| Multimap judgment and cuts | ch. 8 | open (S40, not this note) | no published precedent (S41(c)) |
| GB-pt, unit row at ⟦D⁰⟧, GB-probe, inv mode | §8.1–8.3 | open, §4.2 | one-sort leftovers? |
| (unit) and (L-×) rows | §9.6 | keep | A6; L-× has the maximal target class (proved) |
| DESC (one LIFT schema), DESC-univ, DESC-tr | §9.2 | keep; DESC-tr open | A6; DESC-tr's derivability is with the researchers (`truncation-descent.md`) |
| h-level clauses per former | §9.1 | keep | a syntax-directed judgment needs one clause per former |
| Lax functors as A^lax; filler tactics | §9.8, §9.9 | keep | no rule; S43 closed |

## 4. Open candidates

### 4.1 The `inv` clause list, (COH-cert), and where certificates live (S49(b))

**Evidence.**
- (COH) is "the forced value has `inv` in F(Δ, μ_γ)" (U1).
- Every `inv` clause of (COH) is a lemma "in F(Δ, μ_γ) the value is invertible whenever …" (`unified-engine.md` §2.2). That is how each one is proved sound.
- (COH-cert) is complete for that predicate: every invertible value has a finite certificate (`Uniform/CohCert.check-complete`).
- So with (COH-cert) present, the clauses add **no derivable `inv` judgment**. They are decidable sufficient tests for something the kernel already derives.
- That is the ⊢hpol situation, which §0.6 resolves by putting the test above the kernel.
- `design-decisions.md` §6 recorded only the other direction: a decision procedure would make (COH-cert) redundant.

**Options.**

| | A: clauses + (COH-cert) (status quo) | B: (COH-cert) only in the kernel; clauses above it | C: U1 decided exactly, if S37(a) is positive |
|---|---|---|---|
| inv judgments derived | U1 | U1 | U1 |
| kernel size | clause list + certificate checker | certificate checker | one decision procedure |
| every inv coherence needs a certificate in the kernel | no | yes, supplied by the elaborator | no |
| conservativity obligation | — | clause ⇒ certificate: clause soundness in F (paper) + `check-complete` (Agda) | — |
| available now | yes | yes | waits on `free-model-invertibility-r4.md` |

*Worked example.* For a composite f ; g of two `inv` 1-cells:
- under A, (OP-inv) applies and no data is needed;
- under B, the kernel derivation carries the certificate u = g⁻ ; f⁻ with two short derivations, which the elaborator emits from (OP-inv);
- under C, the decision procedure accepts it.

**Where the certificate lives.**
- The spec said "the head carries a certificate". That makes two terms that differ only in their certificate distinct terms, contradicting "marks are proof-irrelevant judgments" (§3 preamble). It also disagrees with `design-decisions.md` §6, which calls the certificate a premise of the mark judgment.
- The spec now says premise (§3.6). That is decisive, and it changes nothing derivable.
- The next step is to make (COH-cert)'s certificate, inv-intro, `can` and (INV-clock) forms of the one evidence judgment Γ ⊢ t inv by e of §3.7. Today they are three certificate mechanisms.
- (INV-clock) is a single special infinite-tower pattern. The general form is a cyclic (regular coinductive) certificate with a guard condition, of which the clock is one instance. Whether a decidable guard condition is sound for every cyclic certificate is the question to settle before the evidence layer leaves [proposal].

**Why not decided now.**
- C would replace both A and B, and its question is ready to send (`archive/conjectures/answered/free-model-invertibility-r4-2026-12-14.md`).
- B's cost, certificates in every kernel `inv` derivation, is only worth paying if C fails.

**Plan.** If r4 is positive, take C. If it is negative, take B with evidence-form certificates.

**Owner:** this thread (the analysis, and the cyclic-certificate guard question). r4 is ready for Anthony to send.

### 4.2 Chapter 8 after one sort (S49(f))

Under one sort (S40), with unit ⊤ = lim_ε and ⟦D⁰⟧ ≃ ⊤ (§8.1), four things look like leftovers of the two-sort design.
- **GB-pt**, pt : ( ▸ ⟦D⁰⟧). ⟦D⁰⟧ = μ(X, x : ⊤ → X), and its generic model η_x : ⊤ → ⟦D⁰⟧ is a point by the unit row at ⊤. So pt looks derivable.
- **The unit row at ⟦D⁰⟧** (§8.3) and **the unit row at ⊤** (§9.6). There are two unit rows for equivalent objects. The ⟦D⁰⟧ row should follow from the ⊤ row by precomposition with the equivalence ⊤ ≃ ⟦D⁰⟧ (INIT: ⊤ with the identity is the initial pointed object). That needs "precomposition with an equivalence is an equivalence of multimap spaces", which should follow from the cut rules but has not been checked.
- **GB-probe**, p_{Δ,Θ}. By INIT on ⟦Δ⟧ and the right row, a multimap (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) is a Δ-model in ⟦Δ ⊗ Θ⟧/⟦Θ⟧. Its data are maps ⟦Θ⟧ ⊗ ⟦Dᵏ⟧ → ⟦Δ ⊗ Θ⟧ for the cells of Δ, which the generators f ⊗ θ of Δ ⊗ Θ supply through the cylinders of chapter 5. So p may be derivable. Whether the probe-pair row is then an equivalence is the substantive content (⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧).
- **The inv mode at a time slot** (§8.1, "an extra slot in the rightmost gap"). This is a second invertibility mechanism beside chapter 3's `inv` mark.

**Removal costs.** Each removal shrinks the corolla and row list. GB-probe's removal would also make S40(c)'s ⊗-headed generators less special. None of the four is decisive yet: the first two need the equivalence-precomposition lemma, the third the INIT construction, the fourth an argument that `inv` marks on multimap cells give the same judgments.

**Owner:** this thread (analysis). The rest of S40 (the multimap judgment itself, S40(b), (c)) belongs to the one-sort review, which is finished, so it is reported to the coordinator as unowned.

### 4.3 Is V least for a reason in the aims? (S49(g))

- V is least among **admissible** theories (§2.3): strict theories on the **T₁₂ signature** satisfying requirements 1–5.
  - Requirements 3–5 state aims: directed interchange, recovery of two-tier L and CaTT, substitution.
  - Requirements 1–2 are decision-device requirements: an explicit description, and support determining cells in the expanded basis.
  - The signature (elementary χ for each k < l, Leibniz-signed naturality cells, higher cells between routes) is the research route's T₁₂.
- A theory outside that class with fewer equalities between parallel cells would accept fewer coherence-case heads, and so would be more general by A2. Requirement 2 is an equality-adding condition.
- So "V is the most general possible choice" (`design-decisions.md` §1.7) holds relative to a class whose boundary came partly from the research route. This is the same pattern as S48, at the level of the theory rather than the marks.
- The aims-level question: for the weak models uniform L is meant for (objects whose own composition interchanges directedly, §2.3 "What uniform L adds"), is every V-coherence sound? If not, which class is the right one, and does it have a decidable least member?
- Today soundness is proved for strict admissible algebras (by construction) and for two-tier models (by translation, Theorem 6.4). It is not proved for weak models with directed inner interchange.
- **Not vestigial yet.** Requirements 1–2 have a reason in A5 (decidability), and no smaller sound theory is known.
- **Owner:** this thread. The next step is the precise statement of the weak model class and of the soundness question. If an in-house attempt does not progress, it becomes a general outbox prompt (standards 2, 11, 12).
- **Posed generally (2026-12-15, standards 11–12):** `archive/conjectures/retired/weak-models-directed-interchange-every-level.md`, ready to send. Q1 asks for a homotopical notion 𝒲 of directed interchange at every level and its sound acceptance profile on all pasting diagrams, and whether it is V's. Q2 asks whether requirement 2 and the T₁₂ signature are forced by 𝒲. Q3 asks whether simple-witness uniqueness is the right canonicity condition in 𝒲 (the "simple witness" item of the kept list). The literature search (2026-12-15) found no weak notion with directed inner interchange. The nearest are Bourke–Lobbia (dimension 4), "stricter n-categories" (arXiv:2509.26563) and diagrammatic sets, where interchange is invertible.
- **In-house, first reduction.** On pasting diagrams F_V(Γ) = F_B(Γ), where B is the forced base, because the guarded equations already hold in F_B (r8 Response 1). So the soundness half of Q1 needs only B's equations to hold up to contractible choice in 𝒲. Those equations are of two kinds:
  - the structural ones of the signature (associativity, units, faces, vertex transports), whose weak versions are standard;
  - the inner operations on generic unary arities, which requirement 4 forces to their killed value by the hemisphere argument.
  The second kind is the real content. In the strict proof, requirement 4 together with a boundary comparison forces an equation. In 𝒲 the same comparison gives only that the two cells have equal boundaries and equal images in the oriented quotient, so an invertible cell between them needs a contractibility principle relative to that quotient. That is Q2 in its sharpest form. Next step: state that principle as "conservativity of 𝒲 over oriented (∞,ω)-categories on generic unary arities" and test it on the first inner case (k = 1, degree 4, Σ(D¹ ∨ D¹) whiskered), where the loop H also lives.

### 4.4 Colimit heads (S37(e′))

- colim_Γ[γ] := μ(Cocone(Γ; X)[γ]) is the reading (§6.3).
- Deriving couni's user-facing coTr_n syntax from INIT in L needs Conjecture U4.6-L, which is in the outbox (`gray-catt-relative-coherence-steiner.md`).
- If it holds, the colim heads leave the §1.6 table as the free-object heads did (§3.2). §1.6 now says so.
- **Owner:** U46R, which is finished, so this is reported as unowned.

## 6. Owners

| Item | Owner |
|---|---|
| S49(a) `ps*` | done (this thread) |
| S49(b) clause list vs (COH-cert); evidence-form certificates; cyclic guard | this thread; r4 ready for Anthony to send |
| S49(c) free-object heads | done (this thread) |
| S49(d) "V + S" wording | done (this thread) |
| S49(e) Trunc_n | done (this thread) |
| S49(f) chapter 8 leftovers | this thread (analysis) |
| S49(g) V's leastness and the weak model class | this thread |
| S37(e′) colimit heads | ORPH (thread "Take over orphaned invertibility and colimit items"), since 2026-12-14 |
| E15(a), S37(a) via r4 | ORPH, since 2026-12-14; r4 with the researchers |
| S40(b), (c) | ORPH, since 2026-12-14 |

### 7.3 `iord`, `split`, `ord`: already one family; the menu resists

- All three are quotients of the inner letters landing in an object. `iord` inverts them and acts on the mark judgment (U1). `split` imposes the Split laws and `ord` sets the letters to identities; both act on acceptance (U2).
- There is one (coh) rule and one mark rule. The entailments are inclusions of quotients.
- The finite menu resists replacement by "any quotient". Admissibility of law sets is undecidable (r8) and not closed under unions (r9 R4). Inverting cannot act through the side condition, because it creates loops.
- `ord` is 𝒦's case, `iord` the pseudo step, and `split` the one canonical admissible composite-crossing family (S48(c)).
- Spec §3.6 now has a short paragraph saying this.

### 7.4 The forced lift: collapsed into the side condition

- The side condition of every row is: "a simple full-support witness exists, and all such have one value", the unique filler of the type in the device.
- On ν and 𝔉 this equals SC, because support determines cells and there are no loops. **Agda** `Uniform/ForcedUniform.agda` (`sc⇒forced`, `forced⇔sc`) proves the reduction for any layer whose full-support witnesses with the same endpoints have equal values and where cutting a cycle keeps full support. The two properties are hypotheses, cited from the support facts; no ν or 𝔉 layer is built in Agda yet. Independent honesty review: PASS WITH FIXES (wording), applied.
- **What resists:** the restriction to *simple* witnesses. Uniqueness over all witnesses would reject every head whose witnesses pass a looped vertex, the identity coherence included, and loops are real in F_V (Lemma F is false). A simple path is the canonical loop-free representative of a witness.
- A candidate that drops "simple": quotient the values by the loops at their endpoints. It is not attempted, because loop groups are not known to act freely or decidably.

### 7.5 The mixed-`ord` device: one rule, approximated

- The mixed row is the one (coh) rule over F(Δ, μ_Δ^eq), decided with `ord` read through its entailed `split` where the exact quotient F_m is not known to be decidable.
- (COH-ord⁺) already makes it exact on every component that meets an `ord` object. It does not subsume the rest: heads with a component of non-`ord` objects remain.
- **Resists until E15(a).** Equality in F_m is uniformly r.e. (r5 Part D), so acceptance in the coherence case could be certified like (COH-cert). The operation case's forced condition quantifies over all simple witnesses, so it cannot be certified that way. ORPH's decision stands: no new researcher round without a sharper question.

### 8.3 `split` cannot be entry-stable while `ord` ⇒ `split`

For an equation-type mark (a family of parallel pairs to be equated), Proposition 8.2 has the same proof with detection in place of reflection: genuine lax limits detect, so an entry-stable pair family gives a limit-closed mark.

**Proposition 8.3 [proved, from verified results].** Let 𝒮 be any family of parallel pairs that contains the contextual Split instances and is closed under the two entry operations, with its equations required at C for every assignment of the global parameters. Then saturated `ord` does not imply "the equations of 𝒮 hold at C".

*Proof.* The all-shapes answer, Part C (verified): there is a saturated `ord` target C and a contextual Split pair u, v with E₃,₄(u, Z) ▷ p ≠ E₃,₄(v, Z) ▷ p. The observation is one principal followed by one final 1-whiskering, so it lies in 𝒮, and its equation fails at C. ∎

So every limit-closed reading of `split` that is implied by `ord` must close under limits by some argument other than entry-stability. The reading adopted at the time, P = `ord` ∨ H (superseded 2026-12-14 by ParObsSplit, `object-marks.md` §10 fifth decision, which also escapes Proposition 8.3 because its premise is conditional on actual parallelism rather than an unconditional entry-stable equation), (`object-marks.md` §10, fourth decision) does exactly this: its non-`ord` branch H is *global* (it constrains every object B with a 1-cell B → C) and its limit closure composes a 1-cell with a leg. In particular `split` is not an enriched locality class in any reading with `ord` ⇒ `split` in which locality would imply entry-stability, and the (T-lim) clause for `split` stays a separate argument. This is a reason, not a gap: the evidence rules out the one-proof form for `split`.

### 8.4 What stays open: a local limit-closed reading of `split`

Part C's principal is an arbitrary one. The all-shapes answer (A.5) notes that along a genuine universal cone the entries are standard transfor entries, which behave better. This leaves room for a *local* reading that is not entry-stable as a syntactic family.

**Candidate (cotensor hull).** For a condition S on objects, let S♯(C) hold if S holds at every genuine lax cotensor C^W, for W a finite computad with any marking.
- S♯ ⇒ S (W the point).
- `ord` ⇒ (I)♯: `ord` is closed under genuine lax limits (Q1), so C^W is `ord`, and `ord` ⇒ (I) (§10).
- Every object of a V + Split algebra with genuine lax limits satisfies (I)♯, since every object there satisfies (I).
- (I)♯ depends only on cells into C and their cone transfors, so it is local in the sense the S48(c) research question asks for, unlike H.
- **Open: is (I)♯ closed under genuine lax limits?** For graph-indexed limits the in-house argument goes through as far as (I) at the apex: a cone cell λ : f q_v ⇒ q_w factors as λ = λ̂ ▷ κ through the universal 2-cell κ of the lax arrow object D_w^{[1]}; the middle transport of the unary cylinder (base equation (8) of [P]) gives cyl(λ, u) = cyl(κ, λ̂ ▷ u); and λ̂ ▷ u = λ̂ ▷ v by (I) at D_w^{[1]}. Two steps are missing. (a) For a higher generator the same factoring needs middle transport of the higher principals, which V does not have. (b) (I)♯ at the apex needs (I) at L^W, not only at L. That needs lax cotensors to commute with lax limits, and the Gray tensor is not symmetric (J ⊗ W against W ⊗ J).

**Answered 2026-12-14 (verified, partial; `archive/conjectures/answered/local-marks-lax-limits-2026-12-14.md`).** Q1 no: strict structural interchange (SI) is closed under genuine lax limits but has no entry-stable presentation, so entry-stability is sufficient (Proposition 8.2) but not necessary. Q2 no: cotensor hulls need not be limit-closed (Boolean-lattice countermodel). Whether (I)♯ itself is limit-closed is unsettled. Q3 yes: **ParObsSplit** (Split pairs observed by postwhiskerings and cut-0 principals are equal whenever the observed values are actually parallel) is local, satisfies `ord` ⇒ ParObsSplit ⇒ (I)♯ ⇒ (I), is closed under every genuine finite lax limit and marking, and holds at every V + Split object. It contains P = `ord` ∨ H, since H gives every cut-0 observation ending at C (all-shapes answer B.1). So it is a strictly more general, local reading with the properties the kernel uses. Being conditional on parallelism, it is not an entry-stable family, which is consistent with Proposition 8.3. Adoption as the reading of `split` was recommended to the split-marks thread, which owns S48(c). Open, and not affecting soundness: a non-`ord` ParObsSplit object in an algebra with all finite genuine lax limits.

Originally posed per standards 11 and 12 as the general question (which contextual conditions give marks closed under genuine lax limits, and whether the cotensor hull is always the largest local one), with `split` as the motivating instance: `archive/conjectures/answered/local-marks-lax-limits-2026-12-14.md`. *Answered 2026-12-14, verified, partial* (`archive/conjectures/answered/local-marks-lax-limits-2026-12-14.md`): limit closure does not characterize entry-stable marks (SI); cotensor hulls need not be limit-closed; **ParObsSplit** (observed Split pairs equal when actually parallel) is a local reading with `ord` ⇒ ParObsSplit ⇒ (I)♯ ⇒ (I), closed under every genuine finite lax limit, true at every V + Split object; a non-`ord` example inside an algebra with all finite lax limits is open. In-house work continues on (a) for 2-generators.
