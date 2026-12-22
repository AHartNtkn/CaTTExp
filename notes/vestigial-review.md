# Which design elements follow from the aims? (2026-12-14, ledger S49)

*Thread "Remove vestigial design elements". Anthony (2026-12-14): "the design should be reviewed for other vestigial elements that don't follow from the big picture aims." The precedent is `archive/split-marks-review.md` (S48): `lsplit`/`rsplit` came from the research route (T₁₂), not from the aims, and were removed. This note applies the same test to every element of spec chapters 0–9 (standards 3, 4: options with a practical comparison, evidence decides, most general version).*

## 0. Result

**Removed or demoted (evidence decisive):**
1. **`ps*` as a kernel judgment** (S49(a), §3.1). Since S47 no rule reads it. It is now a defined abbreviation over `ps`. Agda: `Gray/MarksNoPsStar.agda`.
2. **Free-object heads in the §1.6 head table** (S49(c), §3.2). ⟦Γ⟧, η_{Γ,x}, ⟨–⟩ and LIFT are INIT terms (S23 closed). They are notation, not kernel formers.
3. **The law-set parameter "V + S" in kernel statements** (S49(d), §3.3). After S48 the kernel computes in V with `ord` objects killed. Chapters 3, 5, 8 and 9 no longer describe the kernel's theory as V + S.
4. **`trunc n` as its own mechanism** (S49(e), §3.4). It is the built-in scheme Trunc_n. (T-fill), (T-ctr) and (T-inv) are scheme instances, with no change to what is derivable.

**Open (not decisive), each with an owner:** the `inv` clause list against (COH-cert), and where certificates live (S49(b), §4.1); chapter 8's one-sort leftovers, GB-pt, the unit row at ⟦D⁰⟧, GB-probe and the inv mode (S49(f), §4.2); whether V's leastness depends on the T₁₂ signature and on the decision-device requirements (S49(g), §4.3); the colimit heads (S37(e′), §4.4).

**Kept** with the reason from the aims: §5.

## 1. The aims, and the test

CaTTExp designs a CaTT-style proof assistant whose reference reading is 𝒦, the ω-category of ω-categories with lax transformations (§0.1). It is one system, with no choice of model class (S31, S32); models justify rules and are not targets. Its commitments:
- **A1.** CaTT-style rule classes with published precedents (§0.3).
- **A2.** The most general version by derivability (§0.4): uniform L, with less general systems recovered by marks (lax / pseudo / strict).
- **A3.** No universes (§0.2).
- **A4.** No definitional equalities; universal properties are cells (§0.3).
- **A5.** A minimal, decidable kernel, with conveniences and fast paths above it, proved conservative (§0.5, §0.6, the ⊢hpol precedent).
- **A6.** Enough ordinary mathematics (chapter 9 criterion).
- **A7.** Few general principles rather than a growing list of special rules (P5, P6 of `stated-preferences.md`).

**The test.** An element belongs if one of these commitments requires it, or if it is an instance of a general mechanism that one of them requires. It is **vestigial** if it is history of the research route, a workaround, a special case of a mechanism the kernel already has, or derivable from other kernel rules.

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

## 3. Changes made

### 3.1 `ps*` (S49(a))

**Evidence.**
- Since S47 the premises of (PS-fac), (OP-ps) and (PS-fac_V) are top-only `ps`. (OP-ps_S′) has no ps* branch, because it is unsound.
- No rule of the kernel has ps* as a premise.
- ps* is "hd 0, or ps and both boundaries ps*". That is a recursive conjunction of `ps` judgments on a term and its boundary terms.
- C1″, cited in §3.7 as forcing ps*, forces strongness to be read on every boundary. A conjunction of `ps` marks says exactly that.
- The declaration form `(x : A)^{ps*}` also asserted marks on the earlier boundary terms of A, which a declaration cannot do. It amounts to marking x and the boundary variables `ps`.

**Options.**
- *A: keep ps* as a judgment.* It costs a second judgment and a declaration form whose meaning involves earlier terms, and it gains nothing derivable.
- *B: make it a definition (adopted).* Every inv and ps judgment is unchanged. "Pseudo in P's sense" is still expressible.
- *C: drop `ps` and keep only ps*.* This is less general. A pseudo modification between lax transformations could not be declared, and its naturality cells would lose invertibility (S47).

**Agda** (type-checked locally, Agda 2.6.3, `--safe`), `Gray/MarksNoPsStar.agda`:
- `forget-judge`: for every fuel, marks, context and term, `judge` with its ps* component dropped equals `judge₀`, the rule set with no ps* component.
- `inv-same`, `ps-same`: hence every inv and ps judgment is unchanged.
- `pss-def`, `pss-is-psStar`: the encoded ps* equals a predicate defined from `judge₀`'s ps alone.
- The uniform rules (`Uniform/MarksRepaired`) never read the ps* field.
- Independent honesty review: PASS WITH FIXES. All three fixes were comment wording and have been applied.

**Spec.** §3.2 (the judgment list and declarations, plus the new definition paragraph), §3.4, §3.6, §3.7, §3.9, Q3.2 (now a surface question about a `pseudo` abbreviation), README.

### 3.2 Free-object heads (S49(c))

- S23 is closed: ⟦Γ⟧ := μ(Δ_Γ), LIFT_n is INIT's level n by Lemma U4.5 (argument level), and the Agda is `Binder/FreeAsInit`.
- The §1.6 table still listed ⟦Γ⟧, η_{Γ,x} and ⟨–⟩ as kernel heads. Listing a primitive and its derivation side by side is exactly the vestigial pattern.
- The rows are replaced by a paragraph: they are notation for INIT terms.
- S26k (separate Agda heads `Binder.FreeObj`, `GenHeads`) is superseded as kernel work. Those modules stay as the record and as examples.
- Removal costs nothing derivable. The INIT fragments that the Agda does not yet cover (S26b: rec_y and uni_y at cell variables) are formalization lag of INIT, already tracked.

### 3.3 The law-set parameter (S49(d))

- S48 left "V + S" in kernel descriptions: "side condition in V + S" (§8.1, §8.6), "Uniform V + S" (§5.0 table), F_{V+S} as the device (§3 preamble, §3.6), "over V + S" (§9 preamble), and the 𝕋 = V + S row of §2.2.
- These are reworded to V, or to the side condition of §2.3.
- Results that really quantify over all four law sets (r2's exactness "in all four settings", K73, Theorem D4) keep their form, since they are about those theories.
- §2.3's own decision procedure still uses V + S(Δ) for the mixed-`ord` device, which is correct.

### 3.4 `trunc n` as a scheme (S49(e))

- `trunc n` had its own formers (fill, ctr) and rules (T-fill, T-inv, T-ctr), outside the scheme mechanism that §3.9 adopted for Inv, Ps and Grpd_k.
- It has a scheme's shape: Trunc_n(C) := ∀ u, v parallel into C of level ≥ n + 1. ∃ f : u → v [Inv]. This is the same ∀-then-∃ nesting as Ps, whose ∀-clause ends in [Inv].
- Read that way:
  - (T-fill) and (T-ctr) are (S-∀) followed by (S-proj);
  - fill and ctr are the projections;
  - (T-inv) is (OBJ-k) through `trunc n ⇒ grpd_{n+1}`.
- Spec §3.9 and §9.1 now say so. Nothing derivable changes, so no Agda work is needed. The Agda of the T-rules (`Trunc/`) is unchanged.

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

## 5. Kept, and why

- **`iord` and `ord`.** These are the lax / pseudo / strict steps for interchange inside an object. `ord` must act through the side condition (E13).
- **The mixed-`ord` device.** It is a sound workaround until E15(a) gives the exact F_m test (r4).
- **(L-×).** It has the maximal target class (proved), and without it there are no maps out of products.
- **The forced lift.** It is the more general rule by A2 (§2.2).
- **Generator support in V and basis support in 𝔉.** Each is forced in its row (§2.2).
- **DES with two inverses.** This is ICaTT's form, the Inv scheme.
- **Two-tier L.** It is an implemented checker and a point of the generality ordering, not kernel.
- **The h-level clauses per former.** A syntax-directed judgment on object terms needs one clause per former.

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

## 7. Unifying the kept list (2026-12-14, ledger S49(h))

Anthony read the §5 "kept" list as the special cases that stand out. This section takes each item as a target for unification, not as a keep-or-remove decision. Since §5 was written, `split` has returned as one canonical mark (S48(c)) and (COH-ord⁺) has been added (E15). This section uses that state.

### 7.1 The two-inverse destructors: collapsed into the Inv scheme

- (DES) is (S-proj) of the Inv scheme. t⁻ˡ, t⁻ʳ, λ_t, ρ_t are the projections onto its ∃-clauses, and `λ_t inv`, `ρ_t inv` are the projections of its clause marks. Spec §3.3 and §1.6 now say so.
- **What resists:** `t⁻ˡ inv`, `t⁻ʳ inv`. They could become clause marks (Inv(t) := ∃ s [Inv], s′ [Inv], l [Inv], r [Inv]), which is coinductively fine and semantically redundant. The cost is that Inv's intro would then ask for inverse data for s and s′, and ICaTT's inv-intro would stop being Inv's generic intro (`Gray/MarkSchemes.inv₁-instance`). So they stay as one closure rule of Inv.
- "Two inverses" is not a special case. Bi-invertibility is the simplest invertibility scheme that is a property: quasi-inverse data is not a property (§9.1's Altenkirch–Scoccola example), and HAdj needs a triangle.

### 7.2 The per-former h-level clauses: partly collapsed

- **One principle (U3):**
  - (T-var) and (O-init) read declared marks;
  - (T-cum) and the entailments are inclusions of locality classes;
  - (T-lim) is one clause for every atom and marking.
  - For the inner atoms, closure under limits needed its own proof (the transfor entry lemma), so "locality class" is not yet one argument for every atom. Whether `iord`, `ord` and `split` are enriched locality classes, which would make (T-lim) a single proof, is open.
- *Update 2026-12-15 (`grpd-locality.md` §5, ledger S51(b), sketch):* (T-hom), (T-hom⁻) and the ⊤ half of (T-unit) are the finitary introduction rules of the locality reading, justified by one argument (corrected: they stay rules, since ∀-clauses have no intro). The exceptions of (T-hom⁻) are exactly the levels whose generators are not suspensions. Right-residual (T-exp) needs the use rules widened to every gap (proposal).
- **Resists, with reason:** (T-unit), (T-hom), (T-hom⁻), (T-init), (O-colim), (O-pd), (O-init-g). Each is a theorem about one class, with the same status as Inv's closure rules in §3.9. No general colimit or INIT clause exists: truncation is not closed under colimits (the circle is a colimit of points), and (T-init) with cell variables is undecidable (Adian–Rabin, §9.1). (O-colim) for `grpd_k` is coreflectivity of Cat_{k−1}, but `grpd_k` is the only coreflective atom, so a "coreflective atoms" clause would have one instance.
- Spec §9.1 now sorts the clauses into these kinds.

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

### 7.6 (L-×): the locality reading of `grpd_2`; not a limit instance

- By soundness and maximality, `B grpd_2` holds exactly when B is local for every κ_{A,W} : A ⊗ W → A × W. So L-× is the U3 reading of `grpd_2`, used as a row.
- **It resists being an instance of limits.** It is about maps *out of* a product, and the graded and filtered countermodels (§9.6) prove it is not derivable from the other rules.
- A general "row along the generating maps of a locality mark" schema would have this as its only instance, so it would add a rule class without removing one.
- Spec §9.6 now says what L-× is.

### 7.7 Summary

| Item | Outcome |
|---|---|
| Two-inverse destructors | collapsed: (DES) = Inv's (S-proj); `t⁻ˡ inv` stays one closure rule |
| h-level clauses | partly collapsed: entailments, (T-lim), (O-init) are one principle; the colimit, INIT and hom clauses resist (per-class theorems) |
| `iord` / `split` / `ord` | already one family (U1/U2); the finite menu resists (undecidable admissibility) |
| Forced lift | collapsed: one side condition for every row (Agda); "simple" resists (loops) |
| Mixed-`ord` device | one rule, approximated; resists until E15(a) |
| (L-×) | the locality reading of `grpd_2`; not a limit instance (proved non-derivable) |

## 8. Are the object marks locality classes? (ledger S49(h), the locality question; 2026-12-14)

§7.2 left open whether `iord`, `ord` and `split` are locality classes in the strong (enriched) sense, which would make (T-lim) one proof for every atom. The answer splits into three parts. The strong sense is not the right notion over the kernel's model class. A weaker uniform notion does cover `trunc n`, `grpd_k`, `ord` and `iord`. `split` provably cannot be brought under it while keeping `ord` ⇒ `split`.

### 8.1 The strong sense needs transport, which V lacks

Enriched locality means: C is local for a class J of maps when 𝒦(j, C) : 𝒦(B, C) → 𝒦(A, C) is an isomorphism of hom structures for every j : A → B in J. Closure under genuine lax limits then follows in one line, *provided* the cone construction is natural in the apex: precomposition with j must commute with forming the cone entries, which are postwhiskerings and the cut-0 principals E(–, λ_α) (`object-marks.md` §10, the all-shapes answer, §1). That is an exterior transport law for the principals.
- V does not have it. Exterior transport already fails for the inner naturality head N_L (degree 5) and for the outer join h (degree 4) (`archive/conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, Q4 and C.1). Above degree 4 the only top-word equations of V are subdivisions and transports of the *unary* cut-0 heads; higher principals are rigid ([P] §§2, 4, as quoted there).
- So in a general V-algebra, 𝒦(–, C) is not a functor into V-algebras, and "C is local" in the strong sense is not a usable notion for the inner marks. This is the semantic content of (PW)'s failure (`unified-engine.md` §4, U3.2). In V^tr-algebras (exterior transport on both sides for every head; admissible by the r4 answer, Q3) the bare and contextual readings coincide, and `ord`, `iord` are locality classes (U3.2, sketch). The kernel's model class is every admissible theory, so this does not reach the kernel (`object-marks.md` §9.4′).
- `trunc n` and `grpd_k` are locality classes in the reading of spec §9.1 (mapping objects, J_m between finite computads; U3.1). Their (T-lim) is the locality argument.

### 8.2 The uniform notion: entry-stable conditions

What Proposition 9.3 and the all-shapes answer (Q1, Part A) actually use is weaker than locality and needs no transport.

**Definition.** A *contextual condition* is a family Z = (Z_Γ) indexed by pasting diagrams Γ, with Z_Γ a set of cells of F_V(Γ) of positive hom degree in homs (aᵢ, aₙ) into the last object. It is **entry-stable** if it is closed under the two cone-entry operations:
- postwhiskering by a new final 1-generator q : aₙ → aₙ₊₁ (Γ ↦ Γ ∨ [1]);
- the cut-0 principal E(–, λ) against a new generator λ of any dimension landing in a new last object.
The *kill* mark of Z holds at C if every algebra map φ : F_V(Γ) → 𝒦 with φ(aₙ) = C sends Z_Γ to identities. The *invert* mark is the same with "strictly invertible" in place of "identity" (the saturated reading: operands not in the image of φ are allowed, as in the all-shapes answer, §1).

**Proposition 8.2 [proved at the level of the all-shapes answer A.5].** For every entry-stable Z, the kill mark and the invert mark of Z are closed under genuine lax limits over every finite computad, with any marking.

*Proof.* This is A.5 with Z in place of the Gray-null cells. Let L be a genuine lax limit of D and c ∈ Z_Γ with φ(aₙ) = L. Under 𝒦(X, L) ≅ Cone_J(X, D), the entries of φ(c) are φ′ of the postwhiskering q ▷ c (at a vertex) and of E(c, λ_α) (at a generator α), for the extension φ′ of φ that sends the new generators to the legs and the cone cells. Entry-stability puts these in Z at a diagram whose last object goes to D_v, so the vertex mark makes them identities (respectively strictly invertible). The transfor entry lemma (A.1–A.4: a transfor whose generating entries are identities, respectively strictly invertible, is an identity, respectively strictly invertible, in positive hom degree) gives the same for φ(c). ∎

**Instances, in the strict models of chapter 3:**

| Atom | Type | Z_Γ | Why entry-stable |
|---|---|---|---|
| `trunc n` | kill | cells of hom degree ≥ n + 1 | entries do not lower hom degree (a k-generator's entry has degree n + k) |
| `grpd_k` | invert | cells of hom degree ≥ k | the same |
| `ord` | kill | contextual cells with identity Gray image | postwhiskerings and principals are tensor atoms, so a Gray-null input gives a Gray-null output (all-shapes answer, §1) |
| `iord` | invert | the same | the same |

So for these four atoms, (T-lim) is one proof, the transfor entry lemma, plus a one-line stability check per atom. This is the uniform statement §7.2 asked for, with "entry-stable" in place of "enriched-local".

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

### 8.5 Outcome for §7.2

- (T-lim) for `trunc n`, `grpd_k`, `ord`, `iord`: one proof (Proposition 8.2). Spec §9.1 is corrected: the uniform principle for the inner atoms is entry-stability, not locality, which V does not support.
- (T-lim) for `split`: provably not that proof under `ord` ⇒ `split` (Proposition 8.3). It stays a separate argument: the P-argument at the time, now ParObsSplit's skeleton-wise entry induction with a parallelism premise (local-marks-lax-limits answer, Part C).
- A local limit-closed reading of `split`: found (ParObsSplit, §8.4) and adopted by the split-marks thread (`object-marks.md` §10, fifth decision).
- No kernel rule changes, so standard 9 asks for no new Agda work. `Uniform/ObjectMarks.agda` keeps `lim-innId`, `lim-innInv` and `lim-spl` as per-former assumption fields. Factoring the first two (and the strict `trunc`/`grpd` fields) through one entry-lemma field would need a transfor model in Agda, which does not exist yet.

## 9. L-× as one member of a family (ledger S49(i); 2026-12-14)

Anthony asked why L-× is product-specific: if maps out of a product need this rule, why is it not one member of a family of rules for maps out of other limit constructions? This section finds the general statement, sorts its members, and generalizes L-× where the evidence allows.

### 9.1 The general statement

`B grpd_k` means B ∈ Cat_{k−1} (spec §3.2 semantics), and Cat_{k−1} ⊂ Cat_ω is reflective with reflector τ_{k−1}. So:

> **(Loc-k)** For every map c : X → Y with τ_{k−1}(c) an equivalence and every B with `B grpd_k`, precomposition c* : Map(Y, B) → Map(X, B) is an equivalence.

This is the U3 reading of `grpd_k` (its locality class is exactly the τ_{k−1}-equivalences), and it is sound by reflectivity alone. L-× is its instance at k = 2 and c = κ_{A,W} : A ⊗ W → A × W, because τ₁ is strong monoidal for the Gray tensor and preserves finite products, so τ₁(κ) is an equivalence (Campion Thm 3.14 / Cor. 3.15; Goldthorpe Lemma 3.0.3; the verified answer `gray-cartesian-local-targets-2026-11-21.md`).

A kernel rule needs a *syntactic* family of comparisons. The candidates are the comparisons from a lax construction to its stricter counterpart.

### 9.2 The members, sorted

| Comparison c | τ_{k−1}(c) an equivalence? | In the kernel |
|---|---|---|
| lax colimit → colimit with more generators marked (any marking M ⊆ M′) | yes, for k ≤ the least dimension of the generators in M′ \ M | **derived**: a cocone into a `grpd_k` object has its cells of hom-dimension ≥ k invertible by (OBJ-k), so it is already a cocone for M′, and the colimit's universal property gives the map |
| INIT with an X marked `grpd_k` | yes | **derived**: (O-init) and INIT's universal property |
| ⊤ (the empty product): (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z) | yes, for every B (an equivalence outright) | the unit row (weakening) |
| binary product: κ_{A,W} : A ⊗ W → A × W | yes for k ≤ 2; no for k ≥ 3 (D¹ ⊗ D¹ is the lax square in Cat₂) | **L-×**; not derivable (graded and filtered countermodels, §7.6) |
| lax or pseudo limit → stricter limit, or the reverse (maps out of a limit) | **no, not even for k = 1** | not a rule (countermodel below) |
| lax cotensor C^W → strict cotensor | no in general | not a rule; the kernel has no syntax for maps out of a cotensor |

*Countermodel for the limit row.* Take the cospan pt →⁰ D¹ ←¹ pt in Cat_ω, where D¹ = {0 → 1}. A lax cone needs cells 0 ⇒ q_c and 1 ⇒ q_c, so q_c is constantly 1, and the lax limit is pt. A pseudo cone needs 0 ≅ q_c ≅ 1, so the pseudo (and strict) limit is ∅. The comparison ∅ → pt is not inverted by τ₀: Map(pt, Bool) has two points and Map(∅, Bool) one. So no target class containing the sets is local for comparisons between limits of different laxness. The oplax orientation fails the same way, with 0 and 1 swapped.

**Why the product is special.** Two things have to hold at once. (i) τ_{k−1} has to invert the comparison. For colimits it always does, because τ is a left adjoint; for general limits it does not (the cospan). (ii) The lax side has to have *syntactic maps out*, so the rule says something. For colimits the universal property already supplies maps out, so those members are derived and need no rule. Among limits, only the products have a lax counterpart with known maps out: the Gray tensor, whose maps out are chapter 8's multimaps. So the binary product is the only member that is both sound and new. This is the reason, not an accident of how the rule was found.

### 9.3 A second premise for the same row: a groupoid factor

Read L-× as "κ_{A,W} is local at B". Then the premise on B is one sufficient condition, not the only one:

**Proposition 9.3 [proved].** In Cat_ω (Campion's inductive or coinductively complete model), κ_{A,W} is an equivalence whenever A or W is an ∞-groupoid. Hence (A × W, S ▸ B) ≃ (A, W, S ▸ B) for every B, when `A grpd_1` or `W grpd_1`.

*Proof.* The inclusion of ∞-groupoids S ⊂ Cat_ω is left adjoint to the core functor, so it preserves colimits, and every space is the colimit of the constant diagram at pt indexed by itself: A ≃ colim_A pt. – ⊗ W preserves colimits (⊗ is closed on both sides), and so does – × W (Cat_ω is cartesian closed). κ is natural, and κ_{pt,W} is the unitor W ≃ W (the unit of ⊗ is terminal). So κ_{A,W} ≃ colim_A κ_{pt,W} is an equivalence. The case W ∈ S is the mirror case, using the other closure. For a time slot S = ⟦Dᵏ⟧, apply the same argument to – ⊗ Dᵏ, which also preserves colimits. ∎

- *Not derivable from the kernel.* In the filtered model 𝒬 of `ordinary-math.md` Theorem 6.4(b), A = W = y(1) are pointwise discrete, so `grpd_1`, but A ⊗ W = y(2) and A × W = y(1). The identity of y(2) is a multimap (A, W ▸ y(2)), and there is no map y(1) → y(2). The kernel holds in 𝒬 (sketch level), so the source premise is new content.
- *Consequence.* With it, F8 is derived for every A with `A grpd_1` and **every** B: [A, B] := A\B is the cartesian exponential (Agda below). For example ℕ\B is the cartesian exponential B^ℕ (maps W → ℕ\B are maps ℕ × W → B) for an arbitrary B, a category or an (∞, 2)-category included, where the target premise covers only (∞, 1)-categories. Distributivity Bool × W ≃ W ⊔ W for every W follows, since ⊗ preserves colimits.
- *Not a separate rule.* L-× keeps one row with the premise "B grpd_2, or A grpd_1, or W grpd_1". The premise is still syntax-directed (chapter 3), so decidability is unchanged.

### 9.4 Most general form, and what is open

- The target premise is maximal: if κ_{A,W}* is an equivalence into B for all A, W, then `B grpd_2` (proved, spec §9.6).
- **(S49(i)(1)) closed 2026-12-15:** the source premise is maximal. A is an ∞-groupoid iff κ_{A,I} : A ⊗ I → A × I is an equivalence, where I is the interval (gray-cartesian-locality-classes answer, Theorem 1.2). So `A grpd_1` is exactly the class of sources for which the row holds at every target.
- **Open (S49(i)(2)):** whether the source premise is derivable from the kernel *with* the target-premise L-×. 𝒬 refutes both, so it does not separate them. An in-house attempt (2026-12-15) also fails to separate them: 𝒬 with the marks read as "a constant sequence, pointwise marked". There the target premise reduces to Cat_ω through colim, which is strong monoidal for Day convolution and commutes with finite products, but the source premise also holds, since const a ⊗ W = a ⊗ W_m. Either answer leaves the rule sound. It decides only whether the source premise is redundant. Low priority; owner this thread.
- **Open (S49(i)(3)), the general question:** the exact class of triples (A, W, B) with B κ_{A,W}-local, and more generally, for which lax-to-strict comparisons c of finite limit constructions τ_{k−1}(c) is an equivalence, and with which k. This is one question, and it is posed generally in `conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`. *Answered 2026-12-15, verified, complete* (`conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`): exact marking criterion for every triple; A is a space iff A ⊗ I → A × I is an equivalence; locality for A ∈ Cat_j, W ∈ Cat_ℓ depends only on c_{j+ℓ}B; for (∞,1)-factors, B is local iff A ⊗ W → c₂B inverts the interchange 2-cells; marked-limit locality is decided by two weight diagrams; pullbacks have no Gray counterpart and τ₁ preserves pullbacks over C iff C ∈ Cat_1.

- **Further generalization: adopted 2026-12-15** (§9.6 below).

### 9.5 Changes

- Spec §9.6: L-× takes the premise "B grpd_2, or A grpd_1, or W grpd_1"; a paragraph places it in the family of §9.2; the semantics gains Proposition 9.3.
- **Agda** `Gray/Biclosed/FunSetsLoc.agda`: the row with a general premise `Loc A W B` (`ContrLoc`); FunSets' row is the instance `Loc A W B := isSet B` (`contr⇒loc`); F8 derived for every pair with `∀ W → Loc A W B` (`ExpLoc`: `ev`, `lam`, `β`, `η`, `uni`); the three premises as fields of `LxRow`, with `exp-tgt` (every A, a `grpd_2` target) and `exp-src` (a `grpd_1` source, every target). Type-checked locally (Agda 2.6.3). 1-truncated, like FunSets; the soundness of the premises is semantic and is not proved in Agda; the countermodels are not encoded.

### 9.6 The graded row (adopted 2026-12-15)

The coordinator pointed out that "no use is known" is not a reason to specialize (standard 4). So the two-sided bound of Theorem 1.3 is adopted.

- **The atom.** `C linv_p` (p ≥ 1): every cell of C of dimension d, 1 ≤ d < p, is invertible. It is read on C's own cells. On every hom 𝒦(X, C) it would be false in general, because an n-cell of a lax hom has components of dimension above n. It cannot be derived from existing atoms: `grpd_k` constrains the cells *above* k, and `grpd_1` (all cells) is linv_∞.
- **Its rules.**
  - Declarations.
  - grpd_1 ⇒ linv_p, and linv_p ⇒ linv_p′ for p′ ≤ p.
  - On formers it is read through grpd_1. A limit, colimit, hom or INIT object is linv_p when it is grpd_1.
  - Sharper clauses, sound on paper but not in the decision procedure:
    - limits with a dimension shift: vertices linv_{p+d} ⇒ the limit is linv_p, for an indexing computad of dimension d, because an n-cell of the limit is invertible iff its entries, of dimensions n to n + d, are;
    - Hom_C linv_p from C linv_{p+1};
    - colimits and INIT. The linv_p objects are coreflective: keep the invertible cells below p and every cell above, which gives a right adjoint to the inclusion. So the class is closed under colimits.
  - **One paper obligation is in the decision procedure.** (O-init) gives μΔ the marks declared on X, linv_p included (Agda `mu-decl`). Its soundness is INIT's soundness when X ranges over the coreflective class: the class is closed under colimits, so the Adámek tower of the construction stays inside it. With the coreflector, the initial algebra among models whose X is linv_p is the ambient initial algebra of the restricted functor. That is argued here at sketch level and has not been checked independently.
  - The conjunctive entailment linv_p ∧ grpd_p ⇒ grpd_1 is sound, but it has no place in the unary entailment table, so it is omitted.
- **The row.** L-× reads "A linv_p, W linv_q, B grpd_{p+q}" with p, q ∈ {1, …, ∞}, where linv_1 and grpd_∞ are no condition and linv_∞ = grpd_1.
  - (1, 1) is the original premise. (∞, q) and (p, ∞) are the source premises (Theorem 1.2, Proposition 9.3).
  - The finite cases are Theorem 1.3, which is sharp.
  - The time slot works because B/Dᵏ stays in Cat_{p+q−1}.
  - The side condition stays decidable: try the largest derivable p and q.
- **What it does not cover.** Theorem 1.4 (upper bounds on A and W make locality depend on the core c_{j+ℓ}B) and Theorem 1.5 (the exact criterion for (∞, 1)-factors: interchange 2-cells inverted in c₂B) are not mark conditions on B alone. They would need a premise on the core of B or on maps out of A ⊗ W. They are not adopted, because no rule class of the kernel reads such premises. That is a concrete obstruction of form: these conditions are not atoms of the mark judgment.
- **Agda.**
  - `Uniform/ObjectMarks.agda`: the atom `linv l`, its entailments (`ent-refl`, `ent-trans`), the former queries (`limQ`, new, plus the `homQ`, `glevel` and `tlevel` cases), `md-up`, `md-subst`, `ent-sound` and `sound`. New Base fields `LowInv`, `inv⇒low`, `low-mono`; no new Formers field. Examples `G-linv`, `ℕ-linv`, `V-linv2`, `V-linv4`, `V-grpd₁`, `limGℕ-linv`, `limV-linv`.
  - `Gray/Biclosed/FunSetsLoc.agda`: `LxGraded` with the single field `loc`. `graded⇒row` derives the three earlier premises as the instances (1, 1), (∞, 1) and (1, ∞). `exp-graded` gives F8 at a linv_p source and a grpd_{p+1} target.
  - Both type-checked locally (Agda 2.6.3). Independent honesty review: PASS WITH FIXES (comment, notes and spec wording); the fixes are applied.

## 10. The inv mode at time slots, and (OBJ-k)/(T-fill) in every gap (S49(f), fourth item; S51(b)(2); 2026-12-15)

§4.2 listed chapter 8's inv mode ("an extra slot in the rightmost gap") as a possible second invertibility mechanism. The thread "Derive L-× by defining grpd_k as local" found (`grpd-locality.md` §5.3) that the right residual B/A has no h-level clause, stated or derived. Both are settled together.

- **The inv mode is a definition.** A cell (Z, ⟦Dᵐ⟧, Z′ ▸ C) is `inv` iff its full currying (⟦Dᵐ⟧ ▸ Z\(C/Z′)), through the left and right rows, has chapter 3's `inv`. Z\(C/Z′) ≅ (Z\C)/Z′, so the order of currying does not matter. In the rightmost gap (Z′ empty) this is the earlier reading. So there is one invertibility mechanism, chapter 3's `inv`, read through the rows. The mirror of chapter 8 sends the definition to itself.
- **(OBJ-k) and (T-fill) read slots in every gap.** This widens the scope of two existing rules and adds no new rule. It is sound because Cat_{k−1} and the n-truncated objects are closed under C ↦ C/Z′. For `grpd_k`, τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14). For `trunc n`, Map(X, C/Z′) ≃ Map(τ_n(X ⊗ Z′), C). The soundness argument was independently checked by the grpd-locality thread on 2026-12-15.
- **What it derives.** Every use of `grpd_k` and `trunc n` at B/A, given the mark at B. A cell into B/A is, by the right row, a cell into B with the slot in the same gap, and the widened rule applies there. The conclusion moves back to B/A by the inv-mode definition (for `inv`) or, for fillers, because the right row is a bijection on cells and their boundaries. The left residual was already derived in the same sense. With the widening, the two residuals are mirror images, as the rest of chapter 8 is.
- **What it does not derive (correction, 2026-12-15, from the grpd-locality thread; cf. PR 842 on T-hom).** The mark judgment `B/A grpd_k` itself. `grpd_k` and `trunc n` are ∀-clause marks with no intro (spec §3.9, (S-∀)), so a use rule cannot conclude them. Where a rule takes the mark as a premise (the L-× row, (T-lim), substitution into a marked variable), (T-exp) for both residuals stays as a closure certificate in spec §9.6. Its soundness is the closure argument above. So the widening makes left and right symmetric and derives all uses, but removes no listed rule.
- **The graded L-× row** does not depend on this. Its time-slot case is a primitive row whose soundness is semantic (B/Dᵏ ∈ Cat_{p+q−1}).
- **Agda** `Gray/Biclosed/ExpRight.agda`: over an abstract slot-cell typing, with the inv mode read through the right row and the widened use rule as hypotheses, `exp-right` derives the use rule at C // A at every gap (not the mark). Type-checked locally; independent honesty review 2026-12-15: pass with wording fixes, applied. The gap index is uninterpreted in the Agda (the widened rule quantifies over all gaps), so the file checks the currying step, not the role of the widening. That the rightmost-gap rule alone does not derive it is not shown (no countermodel is encoded).
- **S49(f) after this.** The fourth item is closed. Open: GB-pt, the unit row at ⟦D⁰⟧ and GB-probe, which need the equivalence-precomposition lemma and the INIT construction (§4.2).

