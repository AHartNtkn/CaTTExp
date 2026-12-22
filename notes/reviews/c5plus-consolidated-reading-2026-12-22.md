# C5⁺: a consolidated reading of `kernel-soundness.md` §§40–41 against the spec as it stands

2026-12-22, thread "Check the DJ over L derivation", at the coordinator's request.
- Read end to end: §40 (statement, table, open items) and §§41–41.3.
- Compared with: `spec/kernel-summary.md` and the spec chapters at origin/main after PR 1900.
- Also read: every spec change since the commit that §40 is pinned to (3053fe3d, PR 1731), and the checks that each row cites.
- Defects go to "Prove the whole kernel sound".

## 0. Verdict

**C5⁺ is proved at argument level for the kernel without the rewriting form of (SLOT-coh), and with opaque definitions handled by unfolding.**
- It is relative to the global assumptions (G-a)–(G-c) and to the cited external theorems of §2.
- Every row is checked by a reader other than its author.

**With the rewriting form, C5⁺ is conditional on Claim D, which is open.** Claim D is the homotopical Squier statement for planar operads (`slot-coherence.md` §2.6, T2; `conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`).
- Spec ch. 8 itself calls the rewriting form "Conditional: its soundness depends on Claim D".
- §40 does not list this dependence, and its status line ("relative to E20") is out of date now that E20 is closed. That is defect K1.

So the plain statement is: **proved at argument level for the kernel minus the rewriting form; conditional on Claim D for the kernel as it stands.** Nothing in the gluing needs the rewriting form, so excluding it costs C5⁺ nothing (§3).

## 1. Statement and exclusions

- **Opaque definitions.** The exclusion is right and is now in spec §1.6: "canonicity (C5⁺) is stated for the unfolded term".
  - The counterexample (o : ⊤ → ⟦D¹⟧ with body η_x) is in `kernel-soundness-40-check` §2.
  - The corollary uses the conservativity of opaque definitions (spec §1.5, S76).
  - §42's (opq-act) is a proposal, not a rule, so nothing changes here.
- **"The kernel of `spec/kernel-summary.md`".** That sheet does not contain the tensored form (SLOT-coh⊗) or the class 𝒮. Both are in spec ch. 8 §8.1 only. Read literally, the theorem's kernel lacks the rule that row 41's (HR) argument now uses. **K2:** add (SLOT-coh⊗) to the sheet, with its four conditions and 𝒮, and re-pin §40 to the current commit.
- **The corollary's citation.** It cites "C5-full (§26.4)", but C5-full is stated and proved at §10 (Theorem K, line 275); §26.4 only uses it. C5-full is soundness of every rule in the model with ⟦Θ⟧ = Free_∞(Θ), so it carries the same Claim D caveat as the theorem. **K5.**

## 2. What C5⁺ rests on

"Checked" means read by someone other than the author, with fixes applied.

| Item | Used by | Status |
|---|---|---|
| (G-a) unit condition r4/r5: Mod(CaTT)[W⁻¹] ≃ ∞Cat^coind | every row | verified answer (§38.4) |
| (G-b) Parts I–II of response A (E_D presents the marked core; factorisation (L, R)) | every row | checked, PR 1579 |
| (G-c) strictification §34.3, rectification Lemma C §38.6 | rows 1, 28 | checked, PR 1595. This is not the Lemma C repaired in PR 1824, which is the collage lemma of `truncation-of-initial-models.md`. |
| (G-d) FULL's ms is a property | row 33 | a restriction stated in the spec. S35 (recognising other property schemes) is a completeness question, not a gap. |
| Response A Part III with (R1)–(R4′) (descent in the gluing) | rows 19, 35–38 | checked: PRs 1583, 1625, 1646; `kernel-soundness-40-check` §3 |
| Gepner–Heine descent and DESC-tr in C | rows 19, 35–38 | cited; DESC-tr verified |
| Campion's pasting theorem for Dʲ ⊗ Dᵐ (loop-free Steiner) | row 18, (T-hom-pt) in C | cited (arXiv 2311.00200; Chanavat 2603.22242) |
| Campion's cube density | row 42, (C1′) in C | cited |
| `gray-cartesian-locality-classes` Thm 1.1 | row 42 | checked (PR 1675) |
| Higher Algebra 2.4.3.18 over BM (typed P̂) | §§41.1, 41.3 | cited; the BM typing is from `reviews/lemma-cyl-directed-closed-formula-check-2026-12-22.md` (PR 1804) |
| Lemma Cyl (§41) | row 41 | checked (`reviews/lemma-cyl-check-2026-12-22.md`) |
| Lemma Cyl′ and the directed closed formula (§41.1) | row 41, directed step of Theorem B | checked (`reviews/lemma-cyl-directed-check-2026-12-22.md`; PR 1804) |
| Closed formula P_{Π⊗J} ≃ P_Π × \|J\|^⊔ (§41.3) | Theorem B, Lemma S | checked by hand and by brute force (PR 1874), fixes G1 and G3 applied (PR 1880) |
| (SLOT-coh⊗) and Theorem B (`slot-coherence.md` §2.7) | row 41 (HR) | checked against the 15 items of §41.2 (PR 1851). Repaired with 𝒮 (PRs 1881, 1887); brute-force recheck passed in degrees 0–1 (PR 1895). |
| Lemma S (\|J\| is a poset for J in 𝒮) | Theorem B | argued in §2.7. **I read it here, and it holds**: gluing along one object gives hom_J(a, v) × hom_{J′}(w, b); (S-fill) adds an arrow equivalent to an existing path, so \|J\| does not change; (S-⊗) is the closed formula. Before this reading it had no hand check, only the brute-force recheck in low degrees. |
| Theorem A (soundness for aspherical Π) with (T0), (T1) | (SLOT-coh) base rule, every `inv` form | checked (slot-coherence checks; §2.6) |
| (T2): the rewriting test implies asphericity | the rewriting form, and (SLOT-coh⊗) over a Π that passes only the rewriting test | **open: Claim D** |
| (T-hom-pt) in C and its gluing | row 18 | checked (`t-hom-pt-soundness-and-gluing-check` §2; `kernel-soundness-40-check` §4) |
| Theorem T, deriving (T-init) | row 17 | checked twice |
| (S-conj) projections, Lemma F | row 15 | checked (PRs 1741, 1755), Agda shadow (PR 1761) |
| Lid lemma over B, Lemma Tr (b) | rows 25, 44 | checked (PRs 1738, 1741) |
| Rows 30, 35, 36, 38, 11, 20 (§40.2) | — | checked (`kernel-soundness-40-check`), second reading (PR 1775) |

## 3. Each case against the current rule

I compared every rule of the current sheet (and of ch. 8, for the tensored form) with its row. Rules unchanged since 3053fe3d are not repeated here: the rows' cited checks were made against those forms. What changed:

- **(SLOT-coh), row 41.**
  - *Bare Π and Π with `inv` cells between nodes.* Theorem A with (T0) or (T1), checked. The (HR) cells over cylinders, spans, iterated cylinders and [2] are (SLOT-coh⊗) instances with J ∈ 𝒮 and the base test (T0) or (T1). Theorem B (closed formula, Lemma S) then covers them. Holds.
  - *Directed spine cells and the combined form.* Theorem B's directed step uses L's argument on 𝔉_mm and §41.1's uniqueness. Checked. Holds.
  - ***The rewriting form (`inv` 2-cells between composites).*** It is a rule of the kernel: the sheet lists it as the third kind of cell. Its soundness is Theorem A applied after (T2). (T2) reduces to Claim D, which is open in general. For a bare cylinder Claim D also rests on a planar Boardman–Vogt step that has not been checked. The same dependence enters (SLOT-coh⊗) through its condition 1, which admits "rewriting" as a base test, and Theorem B's proof uses "the soundness of the base test". So **row 41 is conditional on Claim D for every Π whose only passing base test is the rewriting test.** That is K1.
  - *Why excluding the form costs nothing.* The gluing needs (HR) only for accepted heads, and those come from the tensored form over (T0) and (T1) contexts. E20's closure goes through this route and does not use §2.5 (§41, "What it does not use").
  - *`inv` cells of dimension ≥ 3 between composites* are refused. That is a completeness gap and not an input, as §2.7(b) says.
- **(T-hom-pt), row 18.**
  - The current rule is the same as the one the row's checks read: n ≥ 1, the premise at two generic *points*, which `t-hom-pt-…-check` §2 identifies as the one place where fibred homs would fail.
  - (O-pd) is now a lemma two ways: from (T-hom-pt), and without it, through §5.3 (filler half repaired in PR 1885/1891). Either way it is glued as a derivation.
  - **K4.** The span translation needs one line for (T-hom-pt)'s premise in an extended context, at each vertex, "of the same kind as FULL-uni's". `kernel-soundness-40-check` §4 confirms it holds. But it is not written into §32's (B1)/(B2) lists, where FULL's line is. Add it.
- **SUB, row 34.** The sheet's SUB is unchanged since 3053fe3d: form, mark, tail, uni, lift with its premise, (SUB-cons), and η derived by (SUB-cons). The SUB repairs (the (SUB-lift) premise and (SUB-cons), S64(ii″)–(ii⁗)) predate that commit, and row 34's citations (§39.3 item 5, §39.5 F5) read this form. Holds.
- **(T-init), row 17.** The sheet now calls it a lemma with the side conditions of the T-init refutation repair (unbased sorts, capped or free, operations X_i → X_i only, marks on parameters). Theorem T derives it from INIT, DESC, SUB and chapter 8, checked twice. Holds.
- **BREP, rows 28–30.** Spec §9.3 now says that Φ(h) on the arrows of θ exists only for cones that factor through a leg, and is used only on those (`lemma-cyl-check` §6). §40.2(a) uses Φ only on Φ(rec_X)·π_G and on cone_h at Φ = X_i, which factor through the legs π_G and π_σ. Holds.
- **(PW), row 45.** It is the repaired form (S82 D2, PR 1659, re-read). Holds.
- **(a′), row 42.** PR 1899's audit keeps the clause unchanged. Holds.

## 4. Stale text

**K3.**
- §40.3 row 41's "Open: restrict shapes …" is done (PRs 1881, 1887, 1895).
- §40.4's E20 bullet and §40's status line still say "relative to E20". Replace them with "relative to Claim D for the rewriting form only".
- §41.3's heading and status still say "unchecked". It is checked (PR 1874, fixes in PR 1880).
- Spec ch. 8 still says "The repaired rule is awaiting its brute-force recheck". It passed (PR 1895).
- Spec ch. 8's rewriting bullet says "the compatibility of the group collapse with the node collapse is still to check". `slot-coherence.md` §2.6 (T2) says it is proved there.
- Row 22 should keep "(forward comparison only)" with the reason: A §3 needs only that.

## 5. Defects, for "Prove the whole kernel sound"

- **K1 (substantive).** State C5⁺, and C5-full, for the kernel without the rewriting form of (SLOT-coh), and without (SLOT-coh⊗) over a Π that passes only the rewriting test. Or state it as conditional on Claim D. Record the dependence in §40.4 and in row 41. Owner of Claim D: S40 ("Settle chapter 8's multimap judgment"), outbox `planar-operad-squier.md`.
- **K2.** The sheet lacks (SLOT-coh⊗) and 𝒮. Add them, and re-pin §40 to the current commit.
- **K3.** The stale lines of §4.
- **K4.** The (T-hom-pt) line in §32's span-translation lists.
- **K5.** The C5-full citation (§10, Theorem K), with K1's caveat.

None of these touches the other 45 rows.
