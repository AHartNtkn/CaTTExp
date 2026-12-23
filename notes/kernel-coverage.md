# Coverage of the kernel: where each rule's soundness, Theorem R case and canonicity are proved

*Audit of 2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request (ledger E11, E31). Read against the spec on main after PR 2377. It records where each proof is and who has read it. It is not a new check of those proofs, and everything it cites is at argument level. The one new argument is §5.*

**How to read the table.**
- `ks` is `kernel-soundness.md`, `ms` is `marks-soundness.md`, `TR` is `theorem-r-proof.md`, `rv/` is `reviews/` with the date 2026-12-22 left out. "Row n" is a row of `ks` §40.3. "S-row n" is a row of the soundness table in `ks` §1.
- **Theorem R case.** P1–P10 are the packages of `TR` §4. "Property" means that the rule only concludes a mark that holds at every diagram shape, so it needs no package. "Derived" means that the rule is a derivation, so it has the cases of the rules it uses.
- **Read** says whether someone other than the author has read the cited places: *yes*, *part*, or *no*.
- **Gap** points to the list in §2.
- **Conditions: proof against spec** (2026-12-23, `reviews/proof-versus-spec-conditions-2026-12-23.md`) compares the rule's statement in the spec and on the sheet with the statement its soundness proof proves. *Same* means that every condition of the proof is in the spec. F1–F10 are the findings of that note, and D1–D5 its findings on derived rules, all now restored. The comparison itself is written down condition by condition in `rule-conditions.toml`, which `tools/check_rule_conditions.py` checks: a new or changed rule fails the check until someone has compared it with its proof. A fix that a review asks for is applied in the same PR or given an owner in `open-issues.md`. It is not left in this table as a note.

## 1. The table

### New rules (2026-12-22)

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| (EQ-pt) (ch. 3), **derived** since 2026-12-23 | `eq-pt-derivation.md`, from the rules it uses | derived | derived | yes: `rv/eq-pt-derivation-check-first-reader`, `rv/eq-pt-derivation-check-a` | none | same: the premise "no corecursive instance in the evidence" included |
| (INV-pt) | derived from (EQ-pt), `collage-rule.md` §5 | derived | derived | yes: `rv/collage-rule-check` §6 | none | same in the spec. D4: the sheet left "W, Z, α do not mention w" implicit. Said |
| (G-abs) (ch. 6) | `rv/g-abs-check`; `ks` §44 | `TR` §4.10 | row 51 | yes: `rv/g-abs-row-51-check` | none | same (R1–R3 of its check are in the spec) |
| (CYL-ind) at one entry, with comp (ch. 3 §3.9) | `rv/cyl-ind-check` §1, `ks` §46.3 | P10a, P10b, relative to H6b | `ks` §46.3, §50 row | yes: `rv/cyl-ind-check`, `rv/cyl-ind-final-text-check`, `rv/kernel-soundness-46-check`, PR 2355 | G1 | same in the spec |
| (CYL-ind) for a telescope without gap marks | derived: `cylinder-induction.md` Prop. 0 | derived | derived | yes: `rv/cylinder-induction-prop0-second-check` (schemes with a free q); the lines on certified entries and object marks no | G9 | same |
| (CYL-ind) for a telescope with a gap mark (part of the rule) | `ks` §46.3, stated for every Π | P10a, P10b | `ks` §46.3 | yes, as for one entry; nobody has read it for gap marks in particular | G9 | same |
| Comparison e ≈_c e′, refl; supplied q at certified entries | `rv/prop-exemption-check` §2; Theorem 9.5′ item 8 | in P10a as part of E_δ, for free q only | `ks` §46.3 step 2, for free q only | part: the supplied case is read semantically in `rv/prop-exemption-check` | G1 | same |
| (S-conj), conj evidence | derived from (CYL-ind) | P10 | row 15 | yes: PR 1741, `rv/kernel-soundness-39-7-check` | none | same |
| (PROP) | `property-certificates.md`; `rv/property-certificates-check`, `rv/prop-exemption-check` | no line needed. It adds no term | row 54 | yes: `rv/kernel-soundness-51-52-check` §4 | none | **F2, unsound as written**: every clause mark, and every R of a ∀-clause, must be a property. Restored |
| Certificates: closure, entailment, property; former templates; mutual greatest fixed point | `former-certificates.md`; `mark-schemes.md` Thm 9.5, 9.5′ item 6′ | `TR` §4.10 ("their recipes are terms") | row 14, written before former templates and mutual cycles | yes: `rv/former-certificates-check` (R1, W1, W2 applied); item 6′: `rv/mark-schemes-9-5-prime-items-3-6-check` (S2, S3 applied) | G2, G8 | **F3, unsound as written**: no ∀-clause of the conclusion Q may have parameters. Restored. F4: the sheet lacked guardedness. Restored |
| The one lifting rule (LIFT): BREP, FULL, (G-abs), tr, DESC | `one-lifting-rule.md`; each instance as its own row | each instance | rows 28, 33, 51, 47, 37 | yes, instance by instance | none | same |
| (LIFT-inv), k ≥ 1; at (G-abs) and tr too | `ms` §§4.1, 11 | property | row 6, which lists neither (G-abs) nor tr | soundness yes; the two new instances in row 6 no | G2 | same |
| V_d(T) as a target; the `grpd_k` cotensor datum | `ks` §50; `grpd-k-cotensor.md` | P8, P1 | row 23 (new form), §50 | yes: `rv/kernel-soundness-50-check` §2, second-read in §50; `rv/grpd-k-cotensor-check` | none | same |
| Core_def and (CORE-…), T_k | derived: `groupoid-core.md`; `k-core-theorem.md` | derived (P2, P4) | derived (§50) | yes: `rv/core-without-sub-check`, `rv/k-core-theorem-check` (K1–K3 applied) | G10 | same: the premise of (CORE-uni) and the levels of (CORE-tail) and T_k |
| (GLB) in (MIX-intro); (GLB-Σ) | `globe-tests.md` §§1–2 | property | row 49 | yes: `rv/globe-tests-check` | none | **D1, unsound as read on the sheet**: (GLB-Σ) needs both premises, X := U and X := U ⊗ ΣA; the sheet said "or". Restored. The spec: same |
| (GRPD-intro-rel) | derived: `object-marks-as-data.md` §2.3 | `TR` §4.10 | row 50 | yes: `rv/globe-tests-check` §7 | none | F7: the sheet lacked "S, T, p do not mention X, α". Restored, twice: the S90(o) rewrite had dropped it again |
| (GRPD-intro), restricted premise included; (OBJ-k) in any gap | derived: `rv/globe-test-gt-check` §§2–3 | derived | derived | yes: `rv/gt-prime-second-reading` | G7 | same |
| (FIB-tr), (tr-mark), (tr-lift), (tr-cc) (ch. 9) | `ks` §§43, 43.5 | `TR` §4.10 (P2) | row 47 | yes: `rv/fib-tr-lift-form-check` | none | same; (tr-cc), derived since 2026-12-23, at two distinguished cells over one base cell, not pointwise |
| `cocart`/`cart`, `dist`, `dist-pres`, `cc` as schemes; Fib(X) as a finite context | `ks` §45 with Thm 9.5 | P1, level by level | rows 35, 14; `ks` §45 | yes: `rv/fib-finite-form-check` (repairs applied) | none | same |
| Variance v = − (ch. 9) | `kernel-duality.md` | by the symmetry | row 52 | yes: `rv/kernel-duality-check` | none | same, by D |
| (SLOT-coh), (SLOT-coh⊗) (ch. 8) | `slot-coherence.md` §§2, 4 | `TR` §4.11, `ks` §52 item 3 | row 41; `ks` §§41–41.3 | yes: `rv/slot-tensor-check`, `rv/kernel-soundness-40-second-reading` §1; the Theorem R case with fix R2 | G3 | F9: the sheet lacked the pasting condition on `inv` cells (unsound without it); spec and sheet left "allowed heads only" implicit, and the spec lacked the last condition of (SLOT-coh⊗). Restored |

### Chapters 1, 2 and 4: core syntax, coherence, bases

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| (ε), (ext), (⋆), (→), (var), (const), (op), (⟨⟩), (ext-sub), (pss), (pse), (psd), (ps) | S-row 1 | H1 (`TR` §0) | row 1 | yes: PRs 1579, 1583, 1595 | none | same |
| (coh), full and two-tier side condition | S-row 2 | P1 | row 2 | yes: PRs 1579, 1583 | none | same |
| (coh) with destructors in its type, the one exception to "operation-free" | `limits-free-soundness.md` §11.9 (a destructor is a cell of a cofibrant extension) | P1 | row 2 with row 16 | part: §11.9 was read before the exception was written, so nobody has read it for this use | G11 | F10: the spec and the sheet did not say that the entries of a coherence context carry no marks. Said |
| Opaque definitions, (opq-mark) | S-row 16; by unfolding | `TR` §4.10 | row 20 | yes: `rv/kernel-soundness-40-check` §2 | none | same: the proof is unfolding |
| Contexts as bases, ⊢hpol | S-row 3 | P2 | row 3 | yes: PR 1583 | none | same |

### Chapter 3: marks

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| (mark), (DES), (DES-inv) | `ms` Theorem M; S-row 4 | P1 | rows 4, 16 | yes: PRs 1583, 1675 | none | same |
| (COH-inv), (OP-inv), (OP-ps), (INV-fac), (INV-obj), (PS-fac), (INV⇒PS) | `ms` Theorem M | property | row 4, row 48 for (INV⇒PS) at evidence | yes: PRs 1583, 1675, 1712 | none | same |
| (OBJ-k) at the last gap, (OBJ-seg) | `ms` §4.3 (the cotensor datum's meaning, no SUB); `grpd-k-cotensor.md` §4 | property | row 5 | yes: PR 1675, `rv/grpd-k-cotensor-check` | none (G7 closed) | same |
| Object marks of each former; `linv_p`; entailments | S-row 21; `ks` §50; `ms` §4.3 | property | rows 25–27, 46 | yes: PRs 1669, 1675, 1677, 1738 | none (G7 closed) | same, except (O-colim) and (O-init-g) below |
| `trunc n` as a telescope; (TRUNC-intro) | `ks` §13 | `TR` §4.10 | row 44 | yes: row 44, Lemma Tr, `ks` §13 (`rv/kernel-soundness-13-check`) | none | same |
| Evidence inv, can, rel, dinv, dλ, dρ | `ms` Theorem M; `ks` §§39.2, 40.2 | `TR` §4.10 ("evidence forms") | rows 8–11 | yes: PRs 1579, 1583, 1677, `rv/kernel-soundness-40-check` | none | F7: the sheet's `rel` lacked hd(t) ≥ k. Restored |
| Evidence intro, conj, cut for gap marks | `ms` §4.6 | `TR` §4.11, `ks` §52 item 5 | row 13 | yes: `rv/mix-evidence`, `rv/kernel-soundness-51-52-check` (R3, wording) | none | same |
| (S-mark), (S-proj), (S-intro), (S-sub) | `mark-schemes.md` Thm 9.5 | `TR` §4.10 | row 14 | yes: PRs 1675, 1725 | none | F7: the spec's (S-intro) line did not say "no ∀-clause with parameters". Restored |
| (S-∀), at computed evidence | Thm 9.5′ items 3′ and 9 | `TR` §4.10 (natural section) | row 14, `ks` §46.4 | part: item 9 read in `rv/cyl-ind-final-text-check` §4; item 3′: `rv/mark-schemes-9-5-prime-items-3-6-check`, right given S1 | G8 | same (S1 is in the spec) |
| (S-coh₁) | `cylinder-induction.md` Thm 9 | derived with conj | row 14 names (S-coh′) | yes: `rv/cylinder-induction-s89f-check` | G2 | **unsound as written until 2026-12-22/23**: no ∀-clause at all, (COH₁). Restored by PRs 2437 and 2457 |

### Chapters 6 and 7: limits, FULL, free objects

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| lim and cone rules | S-row 9 | P2, P3 | rows 28, 45 | yes: PRs 1550, 1583, 1595 | none | same |
| FULL: form, mark, uni, lift | `ms` §10.2, for D only; `ms` §10.6 relative to (E_FULL) | P8, relative to (E_FULL) in 𝒱^J | row 33 | yes for D and Gl; (E_FULL) in C and 𝒱^J: §5, checked (`rv/e-full-c-diagrams-check`: correct with precisions P1–P6; C relative to the owed Θ-space citation P1) | G4 (closed relative to P1) | same: (FULL-mark) only at domain ⊤ |
| FULL at a certified user scheme | `rv/property-certificates-check` | `TR` §4.11, `ks` §52 item 7 | rows 33, 54 | yes, **wrong as argued**; repair in `rv/kernel-soundness-51-52-check` R1 | G3 | relies on (PROP), F2 |
| (LIFT₀), (LIFT_{k+1}), (FREE), (GEN), (ATTACH) | derived from BREP; S-rows 3, 9 | derived | row 45 | yes | none | same: instances of INIT and of (LIFT) at BREP |

### Chapter 8: closed structure

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| Multimap judgment, slot action, planar substitution | `rv/multimap-interpretation` (S-row 14) | P11 (`TR` §4.11), `ks` §52 item 1 | row 40 | yes: PR 1583, `rv/kernel-soundness-51-52-check` | none | same |
| ⊗, I, \ and / | S-row 9 | P2 with P11 (`TR` §4.11), `ks` §52 items 1, 2 | rows 32, 45 | yes: PR 1583, `rv/kernel-soundness-51-52-check` | none | same |
| (A1), (C1′), (a′) | `ms` §4; S-row 15 | property (`TR` §4.11), `ks` §52 item 4 | row 42 | yes: PRs 1583, 1675, `rv/kernel-soundness-51-52-check` | none | same |
| Gap marks: declared, target, source, closure, cells | `ms` §§4.6, 12 | property (`TR` §4.11), `ks` §52 item 5 | row 43 | yes: PR 1675, `rv/kernel-soundness-51-52-check` | none | **(source): F1, unsound as written**: every input of one block must be `grpd_1`, not some input. Restored. F8: a cut that empties a block concludes nothing. Said. The other clauses: same |
| (MIX-intro) | `ms` §4.6; `no-go-reexamined.md` §1.6; in C relative to the owed citation of S53 | P12 (`TR` §4.11), `ks` §52 item 6 | row 43 | yes: PR 1675, `rv/kernel-soundness-51-52-check` | none | same |
| Rows of §8.3; (GB-cut), (GB-dcut), (×-out), marked evaluation, (MIX-refl), (MIX-iso) | derived; (×-out) from (C1′) | derived | row 45, `ks` §39.4 | yes: `no-go-reexamined.md` §4.1, `rv/core-without-sub-check` | none | same in the spec. D5: the sheet did not say that the cut must carry the gap mark at the rows for products and marked evaluation, nor that a shape input stays in its gap. Said |

### Chapter 9: ordinary mathematics

| Rule | Soundness | Theorem R case | Canonicity | Read | Gap | Conditions: proof against spec |
|---|---|---|---|---|---|---|
| (CF-1), (CF-hom), (CF-wh) | S-row 13; `dj-over-l.md` | P1, as evidence towers | row 35 | yes: PR 1646, `rv/kernel-soundness-40-check` §3 | none | same |
| (DESC₀) | `ks` §2, S-row 12; `desc-by-construction.md` | P9 | rows 19, 36, 37 | yes: PRs 1583, 1646, `desc-by-construction` check | none | same |
| (DESC_{k+1}), (DESC-cc), and (LIFT-inv) at DESC | as above, with `desc-cell-match.md` | P9 | row 37 | part: `desc-cell-match.md` yes (`rv/desc-cell-match-check`: correct with precisions D1–D4; vertical cotensor lemma above degree one checked, V1–V4) | G6 (closed) | same |
| (DESC-univ) | S-row 12 | P9 | row 37 | yes | none | same |
| (DESC-tr) | derived: `truncation-descent-derivation.md` | derived | row 38, not independent | yes: `rv/truncation-descent-derivation-check` | G7 | same: base a groupoid |
| (LOC-fib) | S-row 23, two proofs | `TR` §4.10 | row 39 | yes: PR 1583, `theorem-loc` review | none | same |
| Positive contexts (SORT), (OP), (CELL), entry marks, nested sources, list apices | S-rows 8, 11, 19, 20 | P4 | rows 21–27, 32 | yes: PRs 1583, 1669, 1675 | none | same |
| BREP: form, leg, cone (u, w), intro, β, η, higher, mark | S-row 8 | P4–P7 | rows 28–31 | yes: PRs 1550, 1583, 1595, `rv/kernel-soundness-40-check` §1 | none | same |
| INIT, (INIT-lax) under (PW) | derived from BREP; S-row 11 | derived | row 45 | yes | none | same in the spec. D2: the sheet lacked the single orientation of the unmarked comparisons (false without it, `marked-init.md` §5) and the condition on the base at `grpd_1` sorts. Restored |
| (T-init), (T-hom-pt), (O-pd) | derived: `truncation-of-initial-models.md`, `rule-replacements.md` Part B | derived | rows 17, 18 | yes: Theorem T twice, `rv/t-hom-pt-lemma-check` | G7 | same as Theorem T |
| (O-colim) over a finite context | derived: the closure theorem, `k-core-theorem.md` §2, which repeats `k-test-closure.md` with J1–J4 applied | derived | row 46 | yes: `rv/k-test-closure-assembled-check`, `rv/k-core-theorem-check` | G10 | F6, wording: the cocone cell of every variable of Γ must be `inv`. Said |
| (O-colim) over an object, (O-init-g) | derived: `k-core-theorem.md` | derived | row 46 | yes: `rv/k-core-theorem-check` | G10 | **(O-init-g): F5, unsound as written with several sorts**: the capped sorts X depends on must be `grpd_k`. Restored |
| (T-fill) at levels ≥ n + 2 | derived: `trunc-definable.md` §3, sketch | derived | row 44 | part: the algebraic step is in Agda; Lemma Tr checked | G11 | same |
| (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (T-coprod) as lemmas | semantically S-row 21; the witnesses are a sketch (`grpd-locality.md` §9.2) | derived | row 44 | no for the witnesses | G11 | same |
| (T-graph), (T-loc) | derived (sketch, spec §9.1) | derived | row 44 | no | G11 | same |

Chapter 5 has no rules of its own. Its algorithms produce derivations.

## 2. Gaps

*Taken 2026-12-22 by "Prove the whole kernel sound":* G5 → `kernel-soundness.md` §51 (Theorem K for the kernel on main, with assumptions A1–A5); G3 gluing side → §52; G2 → row 54 for (PROP), rows 6, 14, 33 updated; G1 → §46.3 step 2, `mark-schemes.md` item 8, `theorem-r-proof.md` P10a; §3's rows deleted or reduced; §4's withdrawn citation in §40.1 fixed. G8: closed by PR 2409 with S1–S3 applied (spec §3.9 parameter condition, kernel sheet, `mark-schemes.md` §9.5 setting and item 6′, `ks` §§39.4, 45, 51). G11: read in `reviews/g11-small-steps-reading-2026-12-22.md` (items 1, 3–5 hold; §13 rewritten and read, `rv/kernel-soundness-13-check`; (T-graph)/(T-loc) already had a reading).

No gap below is a known unsoundness. (The column on conditions found four rules that were unsound as written although their proofs are right: F1, F2, F3 and F5, and (S-coh₁) before them. All are restored.) Ordered by weight.

- **G6. [Closed 2026-12-22: `desc-cell-match.md`, read in `rv/desc-cell-match-check`, precisions applied.]** The cell match was an unlisted assumption. (DESC_{k+1}), (DESC-cc) and (LIFT-inv) at DESC assumed that the kernel's componentwise k-cells of Fib(S) and Desc^μ are the cells of the cited theorems, and `ks` §40.1 did not list this. It is listed there now as (G-e). `desc-cell-match.md` proves what the rules need. It rests on the vertical cotensor lemma of the lax-straightening answer, whose induction above degree one nobody has checked independently. **Checked 2026-12-22** (`reviews/desc-cell-match-check-2026-12-22.md`): correct with precisions D1–D4. The vertical cotensor lemma's induction above degree one was checked in full: correct with precisions V1–V4, and the handedness of the connecting factor does not matter.
- **G4. (E_FULL) is proved only for D.** FULL's soundness in C, and Theorem R's P8 in diagrams, assume that the full sub-object exists. §5 below proves both. **Checked 2026-12-22** (`reviews/e-full-c-diagrams-check-2026-12-22.md`): correct with precisions P1–P6. In C it holds relative to the citation that the Segal-and-completeness Θ-spaces present C (P1, the same citation as S53).
- **G3. [Both sides read 2026-12-22, `rv/kernel-soundness-51-52-check`. Applied: R1, FULL at a certified user scheme must test for evidence over j/J and not at the vertices; R2, the package for (SLOT-coh).]** **[Written on the syntactic side, 2026-12-22: `theorem-r-proof.md` §4.11, P11 (multimaps, slot action, ⊗/I and \, / as ends over j/J), (SLOT-coh)/(SLOT-coh⊗) as P1, marks and gap marks as properties, P12 for (EQ-pt) and (MIX-intro), P8 at certified schemes; packages agreed with `kernel-soundness.md` §52.]** Theorem R had no case for chapter 8 and some new forms. `TR` says every head has a package or a stated reduction. There is none for planar substitution and the slot action, (SLOT-coh) and (SLOT-coh⊗), (A1), (C1′), (a′), the gap marks with their evidence, or (EQ-pt). ⊗ and the residuals have one sentence. P8 does not say what happens at a certified user scheme. Expected cases: the slot formers are functors of the diagram, (SLOT-coh) is of P1's type (a contractible space of fillers), and the marks are properties. (MIX-intro) needs its generic premise at every shape, as (EQ-pt) does. *Owner: "Prove the whole kernel sound", and "Review the conservativity reduction proof" for the syntactic side.*
- **G5. [Written as `ks` §51 and read 2026-12-22, `rv/kernel-soundness-51-52-check`: no rule is missing. Applied: K1, the C5⁺ wording; K2, the unnamed assumptions; K3.]** There was no soundness theorem for the kernel as it is now. The table of `ks` §1 stops at S-row 23. It has no row for (FIB-tr), (G-abs), (EQ-pt), (CYL-ind), (PROP), the certificates, (GRPD-intro-rel), (SLOT-coh⊗), V_d or v = −, and S-rows 5, 10 and 18 describe SUB. `ks` §17 is a list of hypotheses for an older kernel. The proofs exist where the table above says. One statement of Theorem K for the current kernel, in D and in C without the tower sources, is missing. *Owner: "Prove the whole kernel sound".*
- **G1. The supplied comparison is not in the proofs.** Spec §3.9 and the kernel sheet supply q from the certificate at a certified entry, and leave it free at `trunc n`, `linv_p`, the gap marks and other schemes. `ks` §46.3 step 2 (R2), and Theorem 9.5′ item 8 still say that every user scheme is compared and that the five built-in marks are exempt. P10 has to say that E_δ stays contractible when q is supplied. It does, because evidence for a property is unique up to contractible choice. *Owner: "Prove the whole kernel sound".*
- **G2. [Row 54 is written and read; rows 6, 14 and 33 are updated. Row 6 at (G-abs) and tr is still unread.]** Rules with no canonicity row, or an outdated one. (PROP) has none. (G-d) and row 33 cite the criterion of S35 and not the certificate. Row 14 names (S-coh′) and does not cover former templates or mutual cycles. Row 6 leaves out (LIFT-inv) at (G-abs) and at tr. *Owner: "Prove the whole kernel sound".*
- **G8. [Read 2026-12-22: `rv/mark-schemes-9-5-prime-items-3-6-check`. Right, given a formation condition that the spec does not state (S1): no mark of the scheme being declared in the parameters of its ∀-clauses. S1–S3 are applied.]** Its heading says unchecked. Items 8, 8a and 9 were read in `rv/cyl-ind-check` and `rv/cyl-ind-final-text-check`. Items 3′ (∀-clauses) and 6′ (certificates) have no recorded reading. Soundness of (S-∀) at computed evidence, and `ks` §46.4, rest on item 3′. *Owner: "Review the Rocq port".*
- **G10. [Read 2026-12-22: `rv/k-core-inputs-check`. Correct with small fixes F1–F5, with the author; K1–K3's repaired steps right.]** Its fibration inputs are now proved in `k-core-inputs.md`, which nobody else has read. The steps of `k-core-theorem.md` repaired by K1–K3 need a second look. T_k, (O-colim) and (O-init-g) rest on both. `ks` §50 still calls the closure theorem a sketch. *Owner: "Review the Rocq port".*
- **G7. [Closed 2026-12-22, PR 2411.]** Proofs that still use SUB**, which is no longer a rule. `truncation-descent-derivation.md` §§2, 7 (for (DESC-tr)); `rule-replacements.md` Part B (for (T-hom-pt)); the introduction and table of `truncation-of-initial-models.md`; `ms` §§4.3, 10.3, 12.4 (for the `grpd_k` datum); `TR` H3, §1 and §4.8. `ks` §50 gives the replacements for rows 17 and 18, but not for (DESC-tr), where (SUB-uni) and (SUB-cons) become (CORE-uni) and (CORE-cons). *Owner: "Get the groupoid core by comprehension".* **Closed:** each use is replaced in place: (DESC-tr) by (CORE-uni), (CORE-cons), (CORE-grpd) with their premises checked; (T-hom-pt) by (CORE-uni) and (GRPD-intro); `truncation-of-initial-models.md` by Lemma V and T_k; `ms` §4.3 by the cotensor datum's meaning; `TR` H3 and §4.8 drop SUB; the entailment `grpd_1 ⇒ grpd_k` in `grpd-k-cotensor.md` §6 by (OBJ-1). Notes that only record the kernel of their time carry a header saying so.
- **G11. Small steps nobody has read, or that are sketches.** The destructor exception of (coh); `ks` §13; (T-fill) at levels ≥ n + 2; the witnesses for (T-lim), (T-hom), (T-hom⁻) and (T-exp); (T-graph) and (T-loc). *Owner: "Prove the whole kernel sound".*
- **G9. (CYL-ind) at gap marks, and a stale line.** For a telescope with a gap-marked entry the rule is primitive. `ks` §46.3 and P10 are stated for every telescope, but should say that the mark is preserved along the path in E_δ, which is what the derivation of Prop. 0 could not do. The paragraph on certified entries and object marks in `cylinder-induction.md` §1.1 is unread. Spec §3.9 still calls Theorem R a sketch. *Owner: "Find unbiased rules for the kernel".*

## 3. Rows for rules that no longer exist

- Row 34, SUB.
- Row 23 in its old form, and row 26's Sub clause. The V_d form replaces them.
- Row 48's clause for (FULL-mark) at maps. The rest of the row stays.
- Row 49's clause for (SUB-uni)'s tail premise, and row 6's clause for SUB's β̄ and ē.
- `ks` §50's rows for (OBJ-gap) at k ≥ 3 and for (GRPD-intro) with a restricted premise. Both rules are derived now, and the second reading has passed.
- Rows 18 and 38, (T-hom-pt) and (DESC-tr), are lemmas. They are marked as such.
- Row 14's (S-coh′) is now (S-coh₁).

## 4. Proofs that rest on unchecked, withdrawn or superseded sections

- **Withdrawn.** The corollary of `ks` §40.1 cites §10, which §15 withdrew. It should cite §15 and §40.
- **Unchecked, and load-bearing.** None at present.
- **Labelled unchecked although a check exists.** `ks` §§39, 43.5, 44, 45, 46 and 48; row 41's entry "no, sketch" for Π with `inv` 2-cells, closed by E20; `TR` §9's "sketched" for H2(b), which `ks` §48.1 supplies; `truncation-of-initial-models.md`'s remark that Lemma V is unchecked, although `rv/lemma-v-check` exists.

## 5. (E_FULL) in C and in diagrams [checked; corrected at user schemes, that correction unread]

*Checked: `reviews/e-full-c-diagrams-check-2026-12-22.md`, correct with precisions P1–P6, applied below. The test at a user scheme was corrected afterwards (`reviews/kernel-soundness-51-52-check-2026-12-22.md` R1).*

**Claim.** (E_FULL) of `ms` §10.6 holds in C, and in 𝒱^J for 𝒱 = C or D and every shape J of `TR` §1.

**In C.** The proof of `ms` §10.2 applies, with C presented as the complete Segal Θ-spaces, i.e. local for the suspensions of (walking isomorphism) → D⁰ in place of the coinductive collapses.
- *Citation owed (P1).* That this localisation presents C is standard for finite n. For ω it is the citation that S53 owes, and this half is relative to it.
- *Repleteness of S (P2).* This is Lemma R1 of `ms` §10.5. In C it is used only for inductive equivalences, which are the paths of the object space, and repleteness needs no more.
- (M0) and (M1) use only the Segal condition and density of Θ.
- In (M3), take 𝔄 := the θ-cells of L with all vertices in S. Conditions 1–3 do not mention completeness.
- *Condition 4.* Let K → Dⁿ⁻¹ be a completeness map, and extend a map K → L with vertices in S to Dⁿ⁻¹. Every vertex of Dⁿ⁻¹ is the image of a vertex of K, so its value is in S.
- So L_S is an object of C, and the enriched form follows as in §10.2, because the vertices of θ ⊗ Dᵏ are pairs of vertices.

**In 𝒱^J.** Let L be a J-diagram.
- *Points.* The subdiagram on j/J has j as initial vertex, up to H6a at the 𝔼 factors (P6). So a point of L over j/J is, up to contractible choice, a point x of L(j), with its images L(f)x at f : j → j′.
- *The test.* Let S_j be the set of x such that c, at the extension of x to j/J, carries its mark over j/J. For the built-in marks this means at every vertex of j/J. For a certified user scheme P it means that there is P-evidence in 𝒱^{j/J}. That is stronger than evidence at each vertex: a map can be cocartesian at every vertex while the transitions do not preserve the lifts. S_j is replete, because marks and evidence move along `inv` cylinders over j/J. If f : j → j′, then j′/J is an end face of j/J and the mark restricts to it, by Lemma 1.2 and (E) of `TR` (P5). So L(f) sends S_j into S_{j′}.
- *The object.* A fully faithful functor is a monomorphism on cores of functor categories, so each L(f) restricts uniquely to the sub-objects (P4). So L_S(j) := L(j)_{S_j} is a J-diagram, with a levelwise fully faithful map ι to L. It exists by the case of 𝒱.
- *The universal property.* 𝒱^J(W, L) is the end ∫_j 𝒱(W(j), L(j)), a limit over the twisted arrow category of J, by the adjunction (– ⊠ J) ⊣ (–)^{(J)} of H2(b) (P3; Gepner–Haugseng, *Enriched ∞-categories via non-symmetric ∞-operads*, §5, for the (∞,1) case). A limit of fully faithful maps is fully faithful. By the monomorphism on cores, a point of the end lifts iff each component does (P4). So a strong map h : W → L is in the image iff each h(j) sends the points of W(j) into S_j. By the description of points, this is FULL-uni's premise at the generic point, read over every end face j/J.
- *Restriction to an end face U.* For j ∈ U, j/U = j/J, so S_j does not change and L_S restricts to L_S. ∎

For the displayed objects of Gl^J, row 33 and `ks` §47.1 already give the construction.
