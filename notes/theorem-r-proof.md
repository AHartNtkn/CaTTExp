# Theorem R: every term is strictly natural in diagram models

## S. The statement, for the kernel as it now stands (2026-12-23) [argument level; supersedes §0 and §9 for the current rules]

*Thread "Review the conservativity reduction proof", at the coordinator's request. This section is the statement. §§0–9 below are the working record, kept because other notes cite them by number. Packages for rules that are gone have been removed from it (S.5). A row of the record that names a gone rule is not part of the statement.*

### S.1 The kernel and the models

**Kernel.** `spec/kernel-summary.md` §§1–10 as of 2026-12-28, with its nine assumptions. S.3 has a row for each of them.

**Models.** 𝒱 is C, Loubaton's inductive (∞,ω)-categories, or D, the coinductively complete ones. The diagram models are 𝒱^{(J)} for J in the cube category □ of §1, with Λ and 𝔼 factors, and strong naturality (H2(b), proved in `diagram-models.md`). The gluing Gl is covered only in the relative form of §0, and only once T5 holds (S.6, item 2).

> **Theorem R.** Fix the sections s_h of Lemma S for the packages of S.3, in the order of §4. By structural recursion on terms, every term t over Γ has an interpretation ⟦t⟧, a map of presheaves on □ from points of Γ to values in Y_•. It satisfies:
> - **(E)** ⟦t⟧ commutes strictly with every end face;
> - **(I)** ⟦t⟧ commutes strictly with every projection;
> - **(S)** ⟦t[σ]⟧ = ⟦t⟧ ∘ ⟦σ⟧, strictly.
>
> Every rule's conclusion is the chosen solution of its package, so every rule is sound in every 𝒱^{(J)}. In particular **(nat) and (nat-β) are sound** (Corollary 5.0), and **(Core_J)** holds for every head (Theorem 7.1). This holds in C and in D, and in C with no restriction.

*Proof.* §5 "Definition, (E), (I), (S)": a head is interpreted by s_h at the datum built from its arguments, and a datum contains only values. A term over a signature, the c of (nat), is read as a body: its values over all shapes, which the recursion supplies. Each package is (S-face), (S-deg) by Lemmas 1.2 and 1.3, and (S-contr) as in its row. ∎

*What it is for.* Theorem R is the reason that a term over a signature is natural. It is the soundness of (nat) and (nat-β), and of every rule in diagram models. Diagram models are used by the canonicity proof (in Gl^J, relative form) and by (Core_J).

### S.2 What changed

The old theorem was about BREP with an open body, and its main clause was (B), β at open terms. BREP is gone. Its job is now done by (lift) and (unit), which are rules about closed data and a substitution, so they are P4 and P3, and by **(nat)**, which is the clause about open terms. So (B), P5, P7's cells u and w, and Corollary 5.1 are removed (S.5), and Corollary 5.0 takes their place.

### S.3 Each rule, with its package and its readers

*Brought up to the sheet of 2026-12-28.* **The assumptions and their rows:** 1 (coh): the rows of §§2, 4 and 5. 2, 3 (con), (con-β): the rows (con) at (≡), and (unit) and (nat), which are its cases at (lift) and (mor). 4: (eqv). 5: first structures, over ⋆, full over B, and (arrow). 6: last structures and residuals on lists. 7: (prod). 8: (img). 9: (fill). Rows marked *derived* are for terms whose bodies Theorem R already covers. They are kept as checks. The names (coh′), (coh-β), (unit) and (nat) in the rows are those of `kernel-summary.md` before 2026-12-28 (`three-simplifications.md` §§2, 5).

| Sheet | Rule | Package (where) | Readers |
|---|---|---|---|
| §1 | structural rules, substitution, (op) | §5 definition: data are values, so (S) is literal | rev. 3 check (PR 2284); second reading (PR 2344) |
| §2 | (coh′) over a globular pasting context, without ≡-variables | P1 (§4.1) | rev. 3 check; second reading |
| §2, §4 | (coh′) with ≡-variables, contracted: patterns | the complex of Δ with an identification (P1 notes) | design: `reviews/theorem-r-new-packages-check-2026-12-23.md` §3. Planar Δ (PR 3107): read (`reviews/theorem-r-remaining-rows-check-2026-12-23.md`, H-3) |
| §§2, 4, 5 | (coh) with the side condition "exactly one cell of 𝔉(Δ₀)" (S149) | P1 with the complex of Δ. The proof uses that the cell is one of the free object on Δ₀, and not that it is total or uses every variable (`three-simplifications.md` §5). So the three rows for (coh′) without the general form serve it | read (`reviews/three-simplifications-check-2026-12-28.md`, Update 2) |
| §4 | (con), (con-β) at (≡) (S149) | P10 with one based path space: a path from (u, refl) to (y, c), and an element of C over it. For (con-β) the path is constant (`three-simplifications.md` §5). It replaces the next row, whose rule is derived now | read (same review) |
| §2, §4 | *derived* (sheet §11): (coh′), general form (A with any former) | P10a, P10b (§4.10), with d the pattern's coherence | the same check §3 |
| §4 | *derived:* (coh-β) | comp of P10: the path is constant at κ | the same check §3 |
| §4 | (eqv), (eqv°), two inverses; entry forms (i)–(iii) | the type is a proposition, pointwise; the solution space is contractible once inhabited, and inhabited by soundness in 𝒱 | argued here; no separate reading |
| §5 | opaque definitions | their bodies (§4.10) | — |
| §6 | (form), (lift), (unit): **first**, by the table of places (S122) | P4 with the **weak H4′(b)** only: restriction to end faces and p* have right adjoints that lift to algebras, so they are left adjoints on algebras and preserve initial objects. No vertex-pointwise H5 is used, since a first source K\X with K varying is not pointwise at vertices (H-1); the former class had the same sources. Existence in the syntactic diagrams 𝒮^{(J)}: the finite signature Δ^J (M-2 of `reviews/s122-s123-metatheory-check-2026-12-23.md`). A carrier over an object is the former displayed base, computed | read (`reviews/s122-s123-metatheory-check-2026-12-23.md` §2, `reviews/pr-3639-rows-check-2026-12-23.md` A-1); M-2 read twice (`kernel-soundness.md` §62.2) |
| §6 | (form), (lift), (unit): **last**, by the table of places (S122), without the `grpd_k` clause | P4 with the lemma on last structures (P1 notes); (lift) at cells is P3 | lemma read (`reviews/theorem-r-remaining-rows-check-2026-12-23.md`, H-2) |
| §6 | first structures **over ⋆** (S139): carriers over ⋆, with fixed values | *[2026-12-28: directed entries of dimension ≥ 2 are covered only in the repaired form of PR 4263, as an arrow with a further disk input (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* P4 with the base V_J, V_J(j) := Fun(j/J, V), V the classifier of small families. It classifies the small families over a diagram, so the row of first structures applies with this base. End faces: a right adjoint built from the comma object of Lemma 1 there. Projections: the part where the fibres do not vary. (nat) at w ≡ w′ for w fixed: the last paragraph of §3 (`structures-over-the-sort-canonicity.md` §§2, 3). Cardinals: P14 in S.4, H7 | read (`reviews/structures-over-the-sort-canonicity-check-2026-12-27.md`, S-1 to S-4) |
| §8 | **full over B**, B an object or ⋆: entries d over g and e over κ; universes | two more entries of a first signature over a base, so the row above, and the row of first structures for B an object. For B = ⋆ the data say that arrows of X are the maps between the fibres, which Fun(j/J, V) has at each j (`structures-over-the-sort-canonicity.md` Prop. 2) | read (the same; the entry e: `reviews/full-over-a-base-entry-e-check-2026-12-28.md`) |
| §6 | (nat), (nat-β) in the contraction form (PR 3488) | `contraction-nat-metatheory.md` §2: C is a left fibration over σ/Str_J(Δ)^{str}, and the solutions are the cocartesian lifts at p, with Gr(1_σ) := p*σ. The old §5.0 package is history; its step "Comparison of T" drops out | read (`reviews/contraction-nat-metatheory-check-2026-12-23.md`) |
| §6 | (unit), (unit-β) in the contraction form (S117) | `contraction-unit-metatheory.md` §2: P10's package with base M_{J′}(τ), contractible in 𝒱^{J′} by P4 at every shape. (unit-β) is the comp of P10, the constant path. P4's uniqueness clause at carriers goes | read (`reviews/contraction-unit-metatheory-check-2026-12-23.md`) |
| §6 | (arrow) (S123; replaces (tensor) and the disk case, now derived) | After currying (§4.12 (a)), the parameters X⃗, Y⃗, A enter through R := X⃗\A/Y⃗ only, and (s, t, p, q, r) is one map ⟦Q_j⟧ → R, with Q_j the Steiner polygraph of Dʲ ⊗ D¹ with its top cell. (arrow) says that restriction along c_j : ⟦Q_j⟧ → ⟦Dʲ⟧ ⊗ I, the old (tensor) comparison at (Dʲ, D¹), is an equivalence relative to ∂Dʲ ⊗ I. c_j is a map of constant diagrams and an equivalence (`shape-form-metatheory.md` §2), so (S-contr), (S-face), (S-deg) and (unit-β) follow. In Gl: a pullback of three equivalences, which uses CN §17.3 for c_j as a map of Gl. *One row for the two write-ups* (A-2 of `reviews/pr-3639-rows-check-2026-12-23.md`; M-1 of `reviews/s122-s123-metatheory-check-2026-12-23.md`). §4.13 is history | read (`reviews/s122-s123-metatheory-check-2026-12-23.md` §1, `reviews/shape-form-metatheory-check-2026-12-23.md`) |
| §6 | inputs beside the carrier: the residuals on lists (the arrow case is the row above) | §4.12 (a): currying into the residual, then P4/P3. The general structures in multimaps are derived. Cells in the other gaps: `multimap-presentation.md` | §4.12 (a): read, holds (`reviews/diagram-models-independent-reading-2026-12-28.md`). The other gaps: read, holds (`reviews/multimap-presentation-reading-2026-12-28.md`) |
| §6 | \|W\|, Core (S122: an ordinary last structure with sources X, X × I, (X, I)) | the first and last rows. In 𝒱^J it is pointwise, P8′: it is the old Core, since (core-grpd) is a derived term and so holds in 𝒱^J | the check §2 for the old Core; the new form written out in `kernel-soundness.md` S.5, read (`reviews/pr-3639-rows-check-2026-12-23.md` §1) |
| §6 | first and last structures under the one condition; carriers over an object; Core (S122) | `s122-s123-metatheory.md` §§2–4 ((arrow): the row above): P4 for first structures uses only the weak H4′(b) (end faces and p* are left adjoints on algebras), so no vertex-pointwise H5 | argued, read (`reviews/s122-s123-metatheory-check-2026-12-23.md`) |
| §6 | Img, (full) both directions | P4 and P8′: Img pointwise by Ran_j; (full) a proposition, pointwise | the check §2 |
| §8 | (img); *history:* D, Cell, (cells) | P8′: Cell pointwise because its sources use only the constant ℕ and D | read (`reviews/theorem-r-remaining-rows-check-2026-12-23.md`, H-4) |
| §8 | **(fill)** (S137) | componentwise: Cube, Lifts and Im are pointwise, the premise at j is that of the fibre at j, and Inv is a proposition, pointwise (`reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §6) | the review is by a reader of S137; no second reading |
| §7 | Fib(X) (S124: j is Inv(χ(ℓ)), ℓ cocartesian), maps of fibrations, map objects | *S124:* χ(ℓ) is a map between limits built from the constant ⟦D¹⟧ and a generic apex, as P was, so it is pointwise, and Inv(χ(ℓ)) is pointwise (`kernel-soundness.md` S.5, read: `reviews/pr-3639-rows-check-2026-12-23.md` §2). The rest as for the ℓ-form, §4.9′ (a): T E, α ↓ E and M are limits by the constant ⟦D¹⟧, so they are pointwise. P is pointwise and Inv(P) is pointwise, so Fib_J(S) is the sections of §4.9 (b). That Fib is a property is a derivation in the kernel (`fibrations-by-lifts.md` §2), so it needs no package | read, R-3 and R-4 applied |
| §7 | *derived since S139* from (lift) into ⋆ (`structures-over-a-base.md` §7a; read, `reviews/lift-into-the-sort-derived-check-2026-12-28.md`): **(effective)** at → and ≡, with G_T(h) a plain pushout (sheet after PRs 3389, 3395) | `descent-single-rule-soundness.md` §2: G_T(h) is pointwise; the fibration structure is a property, each transition is Φ(u₀, u₁, σ) and preserves lifts; Inv of the ends is pointwise. (universal) and v = − are derived terms of sheet §11 and need no package | read (`reviews/descent-single-rule-soundness-check-2026-12-23.md`) |
| §5 | (DESC), (DESC-maps), now opaque definitions | their bodies, from `descent-forms-translation.md` §1 (read: `reviews/descent-forms-translation-argued-lines-check-2026-12-23.md`), by Theorem′. The old P9 (§4.9) is kept as a consistency check. It computes the same values | translation read |
| §5 | planar trees in (coh); composition of multimaps | P11 for composites, P2 for ⊗ and the residuals, the complex of Δ for coherences | §4.11 agreed with `kernel-soundness.md` §52 and read there (R1–R3) |
| §6 | (prod) at n = 0, (A1), and n = 2, (C1′). Every other n is derived | §4.12 (b): P(A⃗) pointwise by Ran_j; Inv of the canonical map is a proposition, pointwise | n = 0, 2: `kernel-soundness.md` §52. General n: read (`reviews/theorem-r-4-12-check-2026-12-23.md`, PR 3251) |
| §9 | `trunc n`, `grpd_k` | data: entries of signatures (first ones only, for `grpd_k`, since S122); nothing to interpret | — |
| — | (Core_J), for every head | Theorem 7.1, with H6a only | rev. 3 check |

### S.4 The exact inputs

- **H1** (presentation by an algebraically fibrant Y; Theorem L for the coherence fragment).
- **H2** (a) 𝓜_or, combinatorial, left proper, simplicial, with completeness; (b) J ↦ 𝒱^{(J)} with strong naturality, an ∞-functor with the product law. *Both are proved in `diagram-models.md` (2026-12-28, argued, read).* For (a), 𝓜_or is localised further than in `models-comparison-extensions.md` §B.2, which gave categories that need not be univalent (§1 there). (b) is Theorem 5 there.
- **H3**, restated for this kernel. In 𝒱^J:
  - limits, colimits and ⊗ exist and are pointwise, and the residuals exist and are ends over j/J (P2; `diagram-models.md`, Propositions 8 and 9);
  - first structures exist (H5), and last structures exist (presentability of 𝒱^J and linear sources, P1 notes);
  - Img exists and is pointwise (P8′);
  - descent row 12: R_S an equivalence of categories in 𝒱, natural in base change (§4.9 (c), (d); in C by Loubaton Thm 4.1.4.2, Cor. 4.1.4.3, Prop. 4.1.3.28, Cor. 4.1.3.30; in D by `kernel-soundness.md` §61.3).
- **H4′** (§5.0): each source and target is a functor of the structure so far on strong morphisms, and pointwise in 𝒱^{(J)}. This replaces H4. Accessibility is used only for existence (H3, H5).
- **H5**: initial models in Mod_J(Δ) with contractible mapping spaces.
- **H6a** (the interval 𝔼), true in every model. **H6b** (an ≡-cell extends to 𝔼), used only in P10 and at the ≡-variables of the coherence rule. It holds in D and in Gl, and in C for every ≡-cell, since t ≡ u is a type read as a path.
- **H7**: a Grothendieck universe in the metatheory only. For signatures over ⋆ also **P14**: for each finite d, a d-good cardinal above any cardinal, where d bounds the nesting of such structures (`reviews/structures-over-the-sort-strength-reading-2026-12-27.md` §3).
- The section lemma (§3), the cube category (§1), Lemmas 1.2, 1.3, 2.1, 2.3, the graph lemma 4.6′.

### S.5 Removed packages (their rules are gone)

- **P5** (the BREP object and its legs), **P7's** cells u, w and cone_h, **(B)** with its cell-body repair T3, and **Corollary 5.1**: BREP's binder is gone. The transport T_h and the packages Gr_n of §4.7 stay, because the (nat) package reads T(h) through them.
- **P8** (FULL, SUB), **P8 at a certified scheme**, **P12** ((EQ-pt), (MIX-intro)), the mark and evidence rows of §4.10 and §4.11, **(G-abs)**, and the (SLOT-coh) and (SLOT-coh⊗) package: the rules are gone. The planar coherence uses the complex of Δ (P1 notes).
- **P10 as (CYL-ind)** and **conj**: ind and the witnesses are gone. P10a and P10b stay as the package of the general coherence rule.

### S.6 The two consequences a user relies on

**1. Opaque definitions add no power** (`opaque-definitions.md` §4.1: unfolding |–| sends every derivation of 𝕊 + o to one of 𝕊). The proof is syntactic: induction on derivations, with facts 1–3 of §4.2. Theorem R gives only the semantic half, ⟦o⟧ := ⟦b_o⟧ (§4.10). **For the changed rules it still holds, with one repair.**
- *Stable without change.* Each new rule passes the audit of §4.3. That is: the planar coherence rule, contraction, (coh-β), (eqv) and the entry forms, the signature grammar, the first and last classification, (form), (lift), (unit), (nat), (nat-β), (shape), Img, (full), (img), (cells), (DESC), (DESC-maps), (A1), (C1′) and `trunc n`.
  - Their syntactic premises are typing premises, or tests on head-free data, or matches against formers, which an opaque head fails (rejection only).
  - The classification of an expression as K reads only "an object over Γ, free of carriers". Unfolding never adds a variable, so K stays K even if the body of o uses μ.
- **Not stable: the program that types a morphism.** For an operation symbol applied to entries, u = o[w], the program gives h_u := nat_u(h), since u is neither an entry, nor over Γ, nor a composite or coherence. After unfolding, |u| = b_o[|w|] may be a coherence or a composite, and then the program gives the pasting P(|u|). So the unfolding of a morphism type is not the morphism type of the unfolded signature. The cells h_r of a morphism have different types on the two sides whenever a cell entry of a signature has an opaque head applied to entries in its boundary.
- **Repair (argued here).** The determination lemma, repaired as in `reviews/theorem-r-new-packages-check-2026-12-23.md` §6, gives a cell nat_c(h) ≡ P(c) for every term c over Γ, Δ. Both are solutions of the type of nat_c(h) that reduce to the coherence cell at 1_σ, and (nat-β) determines such a solution (`canonicity-new-kernel-assembled.md` §10.2). So |–| is a translation that inserts, at each morphism, the transport of its h_r along these cells. Families are invariant along ≡, so every rule is preserved. The theorem then holds as stated for judgments that do not mention morphism types of such signatures, and up to this transport for the rest. Conservativity (o-free J) is unchanged.
- **Written and read:** `opaque-definitions.md` §4.5 states the translation with the transports and adds the row for the morphism program (read, `reviews/opaque-unfolding-check-2026-12-23.md`, with its corrections applied). It still needs (nat) at cells with the program's type in the sheet, which the sheet's thread owns.

**2. The new kernel is conservative over CaTT** (canonicity, `canonicity-new-kernel-assembled.md` §0.2). Every closed k-cell e_Θ w → e_Θ w′ is ≡ to e_Θ v for a CaTT term v, and two CaTT terms joined by ≡ are joined in CaTT. This is claimed at free shapes, for closed cells, in C, and it is not claimed in D. Theorem R enters through its relative form in Gl^J, for (nat) and for every rule read at open terms. **It still follows for the changed rules.** T5 for the new H3 is written (§62 of `kernel-soundness.md`) and read (PR 3206; `kernel-coverage.md`, T5 row).
- *What Theorem R must supply in Gl^J, rule by rule:*
  - first structures: initial models in Gl (canonicity §9.1), with the relative Ran in Gl^J. Gl has the finite limits this needs.
  - last structures: they exist by presentability of the fibre over G(U_syn) in Fun(J, C) (canonicity §§10.4, 10.6, 12). Restriction to faces and projections needs Lan_j, a finite copower, which the syntax has as a coproduct.
  - (nat): H4′(b) in Gl^J, **in the weak form of §5.0** (preserved by end faces and projections, and pointwise along Λ at points constant along Λ). Limits and linear sources are pointwise by the same adjoints, all finite. Nested last expressions with a varying object source, such as K\X, are not pointwise at vertices in Gl^J either, and are not needed to be *(Z-1 of `reviews/e11-open-readings-2026-12-31.md`, the H-1 write-in carried to Gl)*.
  - Core, Img, (full): K1 at each vertex (canonicity §2.2 and line 418). (fill), which replaced (cells): canonicity §§13, 13.1 and `reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §§2–3, read (`kernel-coverage.md`, (fill) row).
  - descent: the descent rows D1–D3 in Gl (read), and the two finite map operations (canonicity §15, argued, **unread**).
  - the coherence rule: the span translation and O §§1–4 (check owned by "Prove the whole kernel sound").
- **T5 is written:** `kernel-soundness.md` §62 (PR 3188), row by row in Gl^{(J)} = C^{(J)} ↓ G^{(J)}, in the form above. So conservativity has no unwritten input. §62 needs a reader other than its author and this thread. Its three thinnest points are listed at its end: j_! lifting to structures, the universal property of the gluing residual, and naturality in J of the mixed leg.
- With opaque definitions, the corollary of `kernel-soundness.md` §33 unfolds first, so it also inherits the repair of item 1.

### S.6′ If the core becomes the last groupoid (`what-could-still-go.md` §§1.2–1.3) [checked here 2026-12-23; argued]

The proposal is Core(Y) := ∀(e : X → Y; the datum Inv(ev_k) on the carrier), with |W| no longer a source, and linear sources reduced to X and N ×_P X. **Theorem R goes through, with one clause added to the lemma on last structures.**
- *The issue.* The datum's entries are cells of type ≡ between maps [⟦D¹⟧, X] → X, or [⟦Dᵏ⟧, X] → X. Their source is a cotensor, which is not linear. The lemma on last structures (P1 notes) used linearity three times: for existence (colimits on carriers), at end faces (a linear source is ∅ at ∅), and at projections (S(colim M) ≃ colim S(M)).
- *The clause.* The datum is a **property** of the carrier, because Inv is a proposition. So Str(Δ) is the full subcategory of Str(Δ₀), with Δ₀ the operations alone, on the structures whose carrier is a k-groupoid. k-groupoids are coreflective in 𝒱 (the k-core), so they are closed under colimits, ∅ included. That holds in 𝒱^J pointwise, and in D as well, since the core of a complete object is complete. So Str(Δ) is closed under the colimits of Str(Δ₀), and it is accessible. All three uses go through: existence by presentability, end faces by extension by ∅ (∅ is a groupoid), and projections by colim (a colimit of groupoids is a groupoid).
- *State it as:* a last signature may carry, besides its linear operations, the datum Inv(ev_k) on a carrier, or more generally ≡-entries that state a property of the carrier closed under colimits. Without such a condition a non-linear cell source would break existence.
- *(nat), (nat-β).* H4′ asks for no linearity. [⟦Dᵏ⟧, X] is a `lim` expression, so it is pointwise, and src, tgt and ev are terms. So Lemma 4.6′ and Corollary 5.0 apply unchanged. The cells of a morphism at the datum's entries lie in a proposition, so they are unique, and the determination lemma is unaffected.
- *First side.* |W| := μ(Y; η : W → Y; the datum) is a first structure whose cell entries have `lim` targets. That is P4, with H5 because groupoids are closed under limits too.
- *Cell(X)* becomes ∀(W; datum; q : W → ℕ, e : W ×_ℕ D → X), whose sources are X and N ×_P X with N = D over P = ℕ. P8′'s argument is unchanged: Cell(X) ≃ Core[D, X]_ℕ, computed pointwise.
- *H4′(b)'s list* loses |X|. The nested case loses nothing that a wanted row uses.
- *Nothing else in S.3 changes.*

### S.7 Open, with owners

| Item | Owner |
|---|---|
| ~~A reading of S.3's unread rows~~: done (`reviews/theorem-r-remaining-rows-check-2026-12-23.md`). H-1 (H4′(b) is too strong for nested last expressions with a varying object source; the weaker form used holds), H-2 to H-4: **written in** (§§4.1, 4.8, 5.0). (DESC-maps) is derived and needs no package | this thread, for the write-ins |
| ~~H2(b) written out beyond the sketch~~: **written** (2026-12-28, `diagram-models.md`), with a correction to H2(a), and **read, holds** (`reviews/diagram-models-independent-reading-2026-12-28.md`) | done |
| ~~`multimap-presentation.md`, with the gluing for lists of inputs (§7)~~: **read, holds** (`reviews/multimap-presentation-reading-2026-12-28.md`) | done |
| A reading of T5, `kernel-soundness.md` §62 | a thread other than "Prove the whole kernel sound" and this one |
| The opaque unfolding with transports at morphisms (S.6, item 1) | written and read (§4.5); (nat) at cells in the sheet: the sheet's thread |

---

*The working record follows. Its §0 is revision 4's statement for the kernel with BREP.*

*2026-12-22, thread "Review the conservativity reduction proof", ledger E11. The split was agreed with "Prove the whole kernel sound": this file proves the theorem, and that thread updates `kernel-soundness.md` §§14–21, §46.4 and the E11 row.*

*This replaces the sketches of `kernel-soundness.md` §14, §18 and §§20–21, which were checked by `reviews/theorem-r-2026-12-22.md` and `archive/reviews/theorem-r-second-reading-2026-12-22.md`. All their corrections are included: 𝒥 is a cube category; FULL tests marks on j/J; Lemma P goes along the telescope; DESC is used at every level; (F) is dropped.*

*Revision 3 (after the line-by-line check `reviews/theorem-r-proof-check-2026-12-22.md`, PR 2284). It applies repairs T1–T4, T6 and T7, and the wording points of the check's §1. T5 (the gluing Gl) is owned by "Prove the whole kernel sound", and §0 states what is relative to it.*
- *T1:* the legs of BREP at a general Φ are defined through graphs, not through a functor Φ.
- *T2:* reading constant data is prescribed by the relative Lemma S, and packages may take values in Y_{J×Λ}.
- *T3:* the boundary loop for cell bodies is filled.
- *T4:* P10 for (CYL-ind), and the remaining heads.
- *T6:* H6 is split, so (Core_J) holds in C without restriction.
- *T7:* relative Ran.
- *Everything is now over the cube category with 𝔼 factors from the start.*

*Status: argued, by hand. Nothing is machine-checked. Second reading of revision 3: `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1 (PR 2344). It found §4.5 right and two steps wrong, the composite graph and ι of §4.7, and P10. Revision 4 applies its repairs (Gr_n, ι from the constant model, w by coherence, P10a/P10b, P6′ in stages), each checked by this thread before it was applied.*

> **The packages added on 2026-12-23 have been read** (`reviews/theorem-r-new-packages-check-2026-12-23.md`). The claims hold, with repairs to write in: P9 needs sections over J and not a limit of spaces; the general form of the coherence rule is P10 and not P1; last structures are not pointwise at varying parameters, but restrict to faces by an extension by ∅; (nat) needs a package, given there.

## 0. Statement, scope, hypotheses

**What is proved.**
- Theorem R (§5), at every cube shape and at every cell dimension k of a body (Λ on cells). It covers BREP with any finite cone diagram Φ, whose objects are `lim` over Δ and whose arrows are arbitrary terms over Γ, Δ, and an open body c over Γ, Δ.
- (BREP-β), (BREP-leg), (BREP-cone) at Φ = X_i, the cells u and w at general Φ, η, and (C1)–(C4).
- (Core_J) for BREP (§7), in the form of `kernel-soundness.md` §46.3, in every model, C included (T6).
- Every head of the kernel has a package or a stated reduction to one (§4.10, T4, and §4.11 for chapter 8 and the remaining kernel-coverage cases).

**Scope.** 𝒱 is C or the coinductively complete model. *For the gluing Gl*, the proof applies once H3 and H5 hold for Gl^J. Gl is not presentable, so these are not covered here (check T5). They are owned by "Prove the whole kernel sound", following `kernel-soundness.md` §§26.2, 34.7–34.10. Everything that reads Theorem R in Gl inherits this: (CYL-ind) with tower evidence, C5⁺, and conservativity. *In Gl, Theorem R holds in a relative form* (`reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §2.4):
- the syntactic component is the span translation of the term, with its cells κ_t;
- (E) and (S) are strict, but (I) holds only up to a chosen path (Lemma C of the rectification check, PR 1595);
- the displayed part is given by the packages below, over that translation.

For values in C itself, (I) is strict as written.

**Conventions.**
- *Space* means Kan complex, or ∞-groupoid when the presentation does not matter.
- A *contractible space of solutions* is always a space of the form fixed in §3: path components of a fibre of mapping spaces, cut out by an equivalence-invariant predicate. **When a solution is an object or a cell "together with an identification", the identification is part of the solution** (check T1, T2). A bare predicate such as "is of the form Φ(p)·λ" or "is a span equivalent to g" does not give a contractible space in general.

**Hypotheses.**
- **H1** (presentation). 𝒱 is presented by an algebraically fibrant object Y of 𝓜_or. Theorem L interprets the coherence fragment in S_L(Y) for every algebraically fibrant Y, functorially along maps preserving the chosen fillers (`models-comparison-extensions.md` §B.3; second reading §2, step 3).
- **H2** (the model category).
  - (a) 𝓜_or is the left Bousfield localisation of the injective model structure on simplicial presheaves on Θ^or that presents **oriented categories**, i.e. categories enriched in ∞Cat with the lax Gray tensor (`models-comparison-extensions.md` §B.2). It is combinatorial, left proper and simplicial (Lurie, HTT Prop. A.3.7.3), and its cofibrations are the monomorphisms.
  - *Completeness.* Fibrant objects are nerves of complete oriented categories. *[Corrected 2026-12-28: this needs the further localisation of `diagram-models.md` §1. The definition in §B.2 of the comparison note gives categories that need not be univalent, and there it is false.]* So for fibrant B, a path in Map(R, B) is the same as an equivalence of R-shaped tuples in B (check §1).
  - (b) J ↦ 𝒱^{(J)}, J-diagrams with strong naturality, is an ∞-functor on the shapes of §1, with 𝒱^{(J×K)} ≃ (𝒱^{(J)})^{(K)}.
    - ***Proved in `diagram-models.md`, Theorem 5** (2026-12-28, read): 𝒱^{(J)} is the exponential by J, presented by Y^{NJ}.* The sketch it replaces (check §1): for an ordinary category J, let C ⊠ J be the oriented category with objects Ob C × Ob J and homs C(a, a′) × J(j, j′). It is defined because spaces act centrally on (∞Cat, Gray). It preserves colimits in C, so it has a right adjoint 𝒱 ↦ 𝒱^{(J)}, functorial in J. (C ⊠ K) ⊠ J ≃ C ⊠ (J × K) gives the product law. A map D ⊠ [1] → 𝒱 is a pseudo-natural transformation, because the arrow of J commutes strictly with the cells of D.
    - *Not to be confused with:* the marked-nerve power of PR 2273, which presents diagrams with every arrow inverted. For Λ that is a path object, not spans. Marking is right for 𝔼 and wrong for Λ.
- **H3** (formers in 𝒱^J). 𝒱^J is presentable, and the formers exist in it:
  - limits, colimits, ⊗ and the residuals;
  - INIT under row 11's corrected hypotheses;
  - the full image Img and (full) (§4.8′; FULL and SUB are no longer rules; the core and the k-cores are terms, so they need no case);
  - descent: gluing along a cell of type ≡ or →, at every level, as an equivalence natural in base change (row 12, restated in §4.9).
- **H4** (Lemma P along the telescope; first review §4, second reading §4). For an admitted positive Δ, every source and target is a functor of the model built so far, on strong morphisms. Along a factor Λ or 𝔼 with constant parameters it is pointwise. Targets preserve limits and are accessible.
  - *Cell entries:* their boundaries are terms built from earlier entries, by the spec's clause for cell entries (spec §9.3). So they act on strong morphisms along the telescope as well (check T7).
  - *Not assumed:* that a cone target Φ is a functor. Its arrows are arbitrary terms (check T1).
- **H5** (INIT). Initial models exist in Mod_J(Δ) (strong morphisms) for every shape J and every admitted Δ, and Map_Mod(μΔ, σ) is contractible.
- **H6a** (interval). There is a contractible oriented category 𝔼 with two objects, and evaluation 𝒱^{(𝔼)} → 𝒱 at either object is an equivalence. This **holds in every model, C included**, because 𝔼 ≃ pt.
- **H6b** (cells as paths). Every `inv` cell of the interpretation, with its inverse data, extends to 𝔼, and the space of extensions is contractible.
  - This holds in the coinductively complete model and in Gl (§46.3 step 1), and in C for cells whose evidence uses no tower.
  - It is used **only** in P10 (ind), in conj (§4.10), and at the variables of type ≡ of the coherence rule's pasting contexts, globular or planar (P1 notes). That is (S-conj)'s scope (check T6).
- **H7** (size). A Grothendieck universe in the metatheory, so that data presheaves are sets. The kernel gets no universe.

## 1. The cube category

**Definition.** □ has objects Λᵐ × 𝔼ⁿ (m, n ≥ 0), where Λ = (e⁻ ← r → e⁺) is the span and 𝔼 is H6a's interval, with objects e⁻ and e⁺. Its maps are generated by:
- *end faces*, inserting e^ε in one coordinate of either kind;
- *projections*, deleting one coordinate.

There are no diagonals, symmetries or connections. Proving everything over this □ from the start serves (Core_J) (§7), u and w (§4.7), ind and (G-abs) (§4.10) at once (check T4).

**Lemma 1.1 (Eilenberg–Zilber).** □ is an EZ Reedy category, with degree m + n. In every presheaf of sets on □, each element is p*y for a unique projection p and a unique non-degenerate y.

*Proof.*
- Every map factors uniquely as a projection followed by a face.
- Projections are split by end faces, and a projection is determined by its deleted coordinates.
- Campion, "Cubical sites as Eilenberg–Zilber categories", arXiv:2303.06206, Thm 7.9 and Cor. 7.10: a cubical site without diagonals is a strongly skeletal generalized Reedy category, hence EZ. With no symmetries or reversals it is regular skeletal Reedy, i.e. ordinary Reedy with trivial automorphisms.
- Two kinds of coordinate change none of this, since the argument is coordinatewise. ∎

**Lemma 1.2 (end faces).** For j ∈ J, the slice j/J is an end face: it is the product of r/Λ = Λ, e/Λ = {e}, and 𝔼 (or {e}) at the 𝔼 coordinates. For an end face U ⊂ J, restriction 𝒱^J → 𝒱^U preserves every former of H3.

*Proof.*
- U is a cosieve in the Λ directions, and in the 𝔼 directions restriction is an equivalence (H6a). So u/J = u/U up to equivalence.
- *Pointwise formers* commute with restriction.
- *Internal homs:* their value at u is a limit over u/J.
- *INIT, relative to bases (check T7).* Restriction has the right adjoint N ↦ Ran_U N ×_{Ran_U(B|_U)} B, for sorts over a base B and targets with parameters. It sends models to models: S(Ran N) → T(Ran N) is the adjunct of S(N) → T(N), because S restricts pointwise and T preserves limits over its base. So restriction preserves initial models.
- *FULL* is defined through j/J (§4.8).
- *DESC:* by naturality in base change. ∎

**Lemma 1.3 (projections).** For a projection p, the constant-diagram functor p* preserves every former of H3.

*Proof.*
- p* has both adjoints (colim and lim along the deleted factor), so it preserves limits and colimits.
- *Internal homs:* at (j, k) the value is a limit over k/Λ, which has an initial object, so it is weakly contractible. Along 𝔼, use H6a.
- *INIT:* lim along the factor is right adjoint to p* and sends models to models; over a base use lim p*B = B. So p* preserves initial models.
- *FULL, SUB and DESC:* pointwise. ∎

## 2. The presentation

*[2026-12-28: Lemma 2.1 is replaced by Theorem 6 of `diagram-models.md`: Y_J := Y^{NJ} is already strict and Reedy fibrant, with Y_pt = Y and Y_{J×K} = (Y_J)^{NK}. No rectification or replacement is needed.]*

**Lemma 2.1 (a strict Reedy fibrant presentation).** There is a strict Reedy fibrant Y_• : □^op → 𝓜_or presenting J ↦ 𝒱^{(J)} (H2(b)), with Y_pt ≃ Y.

*Proof.*
1. Rectify the ∞-functor of H2(b) to a strict diagram (HTT Prop. 4.2.4.4).
2. □ is ordinary Reedy (Lemma 1.1), so the Reedy model structure on Fun(□^op, 𝓜_or) exists (Hovey, *Model Categories*, Thm 5.2.5). Take a fibrant replacement.
3. The matching map Y_J → M_J Y, to the limit over the proper end faces, is a fibration, and M_J Y is a homotopy limit. ∎

**Diagrams over enlarged shapes.** For a fixed shape K, the diagram J ↦ Y_{J×K} is Reedy fibrant over □ in J relative to K-ends (check T2). Its matching map at J is
Y_{J×K} → (the limit over (∂J × K) ∪ (J × ∂K)),
and (∂J × K) ∪ (J × ∂K) is a union of faces of J × K, so this map is a fibration of Y_• itself. Packages may take values in such diagrams.

**Lemma 2.2 (strict fillers).** Fillers for the generators of R_L can be chosen at every Y_J so that every face and projection preserves them. Each S_L(Y_J) is an L-model, and restrictions are strict L-model maps.

*Proof.* Lemma S applied to P1. ∎

**Lemma 2.3 (lifting equivalences along fibrations).** Let q : A → B be a fibration between fibrant objects, i : R₀ ↪ R a monomorphism, x : R → A, and e a path in Map(R, B), constant on R₀, from q x to y. Then there is x′ with q x′ = y and x′|_{R₀} = x|_{R₀}, together with a path x ⇝ x′ over e, constant on R₀.

*Proof.* By SM7, Map(R, A) → Map(R₀, A) ×_{Map(R₀, B)} Map(R, B) is a Kan fibration, and paths lift from their start. A version that needs no simplicial structure is Hirschhorn, Prop. 7.3.11 and Cor. 7.3.12(2), applied under R₀ (check §1). R is any finite cell complex, so this covers every dimension at once. By completeness (H2(a)), a path is an equivalence of tuples. ∎

## 3. The section lemma: the one place contractibility is used

**Definition (package).** A package h consists of the following.
1. *Data:* a presheaf of sets D_h on □.
2. *Target:* a Reedy fibrant diagram Z_• of the kind in §2, i.e. Y_• or J ↦ Y_{J×K}.
3. *Shape:* for each d ∈ D_h(J), a finite cell complex R_h relative to R_h⁰, and a map ⌈d⌉ : R_h⁰ → Z_J, natural in J. Prescribed restrictions, such as a graph's Λ-ends, are part of ⌈d⌉.
4. *Solutions:* Sol_h(J, d) is the union of those path components of the fibre of Map(R_h, Z_J) → Map(R_h⁰, Z_J) over ⌈d⌉ on which an equivalence-invariant predicate holds.
5. *Stability:* (S-face) and (S-deg). Faces and projections send solutions to solutions.

**(S-contr).** Every Sol_h(J, d) is contractible.

**Lemma S (strict sections).** If h satisfies (S-contr), then there is a section s_h : D_h → Sol_h of presheaves on □. Moreover:
- *Relative version.* For a sub-presheaf D′ ⊂ D_h closed under faces and projections, every section on D′ extends.
- *Uniqueness.* Any two sections are joined by an equivalence of sections.

*Proof.* By induction on the degree, over all data at once.
1. *Degenerate d.* Then d = p*e with e non-degenerate (Lemma 1.1). Put s(d) := p* s(e). It is a solution by (S-deg), and well defined by the uniqueness of the root.
2. *Non-degenerate d, not in D′.* The face solutions agree on shared faces, by induction, so they give s_∂ into the matching object.
   - By (S-contr), pick a solution s₀ at d.
   - By (S-face), s₀|_∂ is a boundary solution. The boundary solution space is a homotopy limit (Lemma 2.1) of contractible spaces, so it is contractible. Hence s₀|_∂ ≃ s_∂.
   - By Lemma 2.3 along the matching fibration, there is s′ with s′|_∂ = s_∂ strictly and s′ ≃ s₀. It is a solution, since the predicate is invariant.
3. *Compatibility.* As before: faces of p*e are p′* of faces of e, or e itself.

The relative version starts the induction from D′. Uniqueness is the same induction at the package of equivalences between two sections, whose solution spaces are path spaces of contractible spaces. ∎

## 4. The packages

(S-face) and (S-deg) hold by Lemmas 1.2 and 1.3 for every package below. (S-contr) is argued for each one, and **every use of contractibility in the proof is one of these items.** The order is the second reading's outer order.

### 4.1 P1: coherence fillers
- *Data:* a generator A ↪ B of R_L and a map A → Y_J.
- *Solutions:* extensions B → Y_J.
- *(S-contr):* the fibre of the trivial fibration Map(B, Y_J) → Map(A, Y_J).
- (DES) towers, and evidence towers in general, are chosen level by level as P1 instances (check T7, last point).
- *The one coherence rule* [added 2026-12-23; repaired after `reviews/theorem-r-new-packages-check-2026-12-23.md` §3].
  - *Patterns.* Δ contains cells of type ≡, so A ↪ B is not a generator of R_L. Use instead the **complex of Δ**, for the one rule over a pasting context Δ that is globular or a planar tree T (spec kernel-summary §5). (SLOT-coh) is gone; its complex survives as this one, and the construction is the one recorded in §4.11 with Π := Δ.
    - *Reading of Δ.* At a planar tree the lowest cells of each vertex Θ_v are multimaps, read as maps out of the P2 tensor of their inputs (P11). The value is taken in the pair P_Δ = (𝓜, 𝓔) that Δ presents, with the shapes ⟦Θ_v⟧ in the gaps of the input word w(T). The side condition ⟦s⟧ = ⟦t⟧ is computed there, in the Gray tensor of the shapes. *(H-3)* By (tensor), a rule since PR 3488, each such hom is the free object on the Steiner polygraph of a pasting context, so E_A → R_A below is the globular construction carried out in a hom of P_Δ, and it is a trivial cofibration for the same reason. Before PR 3488 this rested on Campion's theorem directly. A globular Δ is the tree with one input, and then P_Δ is the free ω-category on Δ.
    - *E_A* has the generating cell of each variable of Δ, with an 𝔼-cell for each variable of type ≡, and one generic solution for each term in T(A): P2 for the tensor of an input word, P11 for τ_T and for composites, P1 for an inner coh and for inverse data, R_{A_k} for a head k[τ]. The contraction gives E_A ≃ Δ₀. The side condition gives a cell over Δ₀, and R_A adds h **with an identification** with that cell. Then E_A → R_A is a trivial cofibration. Without the identification, the fillers form a torsor under loops and not a contractible space. Since t ≡ u is a type read as a path, H6b is not used.
  - *The general form,* where Δ contracts to Γ₀ and the type A may contain any former (for example ind at p : x ≡ y, with A(y, p) the type of a map out of an initial model that depends on y). This is **P10**, not P1. The coordinates of Δ over Γ₀ form an iterated based path space. P10a gives a path ê from κ to σ that is constant at κ, and P10b transports the value of the pattern's coherence along it. (coh-β) is comp: at κ the path is constant. H6a is enough, since these cells are paths.
- *First and last structures* (`ad-hoc-primitives.md` §2.3) [repaired after the check, §4]. At parameters constant along J, the structures in 𝒱^{(J)} are Fun(J, Struct), so first and last structures are constant diagrams. **At varying parameters this fails for last structures.** *Example:* Σ = (X, K ⊗ X → A). Its last structure is K\A, and in 𝒱^J its value at j is an end over j/J, not K_j\A_j. What Lemma S needs is less, and it holds:
  > **Lemma.** Let Σ be of direction *last*. Its last structure exists in 𝒱^J at every J-point of the parameters, and restriction to an end face and the constant-diagram functor p* preserve it.
  *Proof.* *Existence:* 𝒱^J is presentable, and linear sources preserve colimits there, since colimits and ⊗ are pointwise. The targets are accessible functors, by the accessibility lemma of `kernel-soundness.md` S.4 (H-2), so the category of structures is presentable. So the colimit argument applies in 𝒱^J itself. *End faces U:* U is closed under arrows out of it, so the left adjoint of restriction extends M by ∅ outside U. That extension is a structure in exactly one way: a linear source is ∅ at ∅, and at u ∈ U the value of T depends only on u/J, which lies in U. So the adjunction lifts to structures, and restriction is a right adjoint there, so it preserves the last structure. Along 𝔼, restriction is an equivalence. *Projections:* p* has the left adjoint colim along the factor. S(colim M) ≃ colim S(M) → colim T(M) → T(colim M) makes colim M a structure, and p* commutes with T by Lemma 1.3. ∎
  So P4 covers both directions, with this lemma for (S-face) and (S-deg). The last structure has to exist **in 𝒱^J**, not only in 𝒱. For the gluing model, which is not presentable, existence is by presentability of the fibre over the syntactic structure, in Fun(J, C) (`canonicity-new-kernel-assembled.md` §§10.4, 10.6). It does not need the tower.

### 4.2 P2: universal objects
- *Data:* a finite diagram D in 𝒱^J.
- *Solutions:* (L, λ), with λ a limit cone.
- *(S-contr):* the space of terminal objects of the ∞-category of cones is empty or contractible (HTT Prop. 1.2.12.9). It is non-empty by H3.
- Colimits, ⊗ and the residuals are the same.

### 4.3 P3: factorisations, at every cell dimension
- *Data:* (L, λ), the apex W ⊗ Dᵏ, a cone ν, prescribed boundary maps b on W ⊗ ∂Dᵏ, and boundary cells λ ∘ b ≅ ν|_∂.
- *Solutions:* (f, χ) with f|_∂ = b and χ : λ ∘ f ≅ ν extending the boundary cells.
- *(S-contr):* Map(–, L) → Cone(–) is an equivalence, naturally in the apex. So the square for ∂Dᵏ ↪ Dᵏ is a homotopy pullback, and the solution space is a fibre of an equivalence.
- k = 0 is (BREP-intro); k ≥ 1 is Λ on cells.

### 4.4 P4: initial models and model-morphism cells
- *Data:* Γ's values and Δ's interpretation at J.
- *Solutions:* an initial object μ of Mod_J(Δ). Contractible, and non-empty by H5.
- *rec:* model morphisms μ → σ form the contractible space Map_Mod(μ, σ).
- *Cells:* model-morphism cells between two such morphisms form a path space of a contractible space, hence contractible. This gives cone_h at Φ = X_i, κ : rec_μ ≅ 1, and J2 at every level.

### 4.5 P5: the BREP object, and its legs through graphs (repair T1)

*Removed 2026-12-23: BREP's binder is gone (S.5). The text is in the history of this file.*

### 4.6 P6 and P6′: graphs and readings (repair T2)

**Lemma 4.6 (graph lemma).** At a point constant along Λ, Mod_{J×Λ}(Δ) ≃ Fun(Λ, Mod_J(Δ)^{str}), naturally in J.

*Proof.* Go along the telescope, using H4 and its clause for cell entries: sources and targets are pointwise along Λ, operations are families with invertible squares (strong naturality), and marks are pointwise. ∎

**P6 (graphs).** Its values are in Z_J := Y_{J×Λ} (§2), with both Λ-ends prescribed.
- *Data:* a strong J-model morphism h : σ → τ.
- *Solutions:* a (J × Λ)-model G with G|_{e⁻} = σ and G|_{e⁺} = τ strictly, together with:
  - an apex G_r;
  - legs l (an equivalence) and ρ;
  - an identification of G with the span (σ ←l– G_r –ρ→ τ) under Lemma 4.6;
  - ω : ρ ≅ h ∘ l.
- *(S-contr):* given the identification, this is the space of (G_r, l, ρ, ω). (ρ, ω) ranges over the paths from h l, a contractible space, and (G_r, l) over the objects with an equivalence to σ, also contractible.

**P6′ (readings).** It is stated by cell dimension: objects first, then maps relative to the readings already chosen for their source and target, and so on. The constant data D′ are compatible with this. Its values are in Y_J, its data are maps g of Y_{J×Λ}, and a solution is an apex g_r, legs, and **an identification of g with the span** (check T2, second point). The end components are the restrictions along the end faces. The apex is not a restriction, since {r} is not a cosieve.
- *(S-contr):* Y_{J×Λ} presents spans in 𝒱^{(J)} (H2(b)). So, given the identification, the solution space is the fibre of an equivalence over the ends, which is contractible.
- **Constant data (repair T2).** Let D′(J) be the data of the form q*V, where q : J × Λ → J deletes the extra Λ. V is determined, as the restriction to an end. D′ is closed under the faces and projections of J. On D′, prescribe the identity span with the identity identification, which is a solution. Extend to all data by the relative version of Lemma S. Then **the reading of a constant diagram is the identity span, by choice**, with ι₋ = ι₊ = 1.
  - The earlier text claimed this followed from the root rule. It does not, because q deletes a factor that is not a direction of P6′'s index.

### 4.7 P7: the cells u and w at general Φ (repair T1) [second reading: `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1; repairs checked and applied]

The kernel writes Φ(h)·κ for cones κ that factor through a leg. Define the **transport along h** T_h := a₊^h ∘ (a₋^h)⁻¹ : Φ_J(σ) → Φ_J(τ), using the graph Gr(h) and the reading of θ's values at it, as in §4.5. Then π_σ = T_{rec_σ} ∘ λ, and Φ(h)·(π_σ ∘ g) := T_h ∘ π_σ ∘ g. Three comparison packages supply the cells.
- **Along paths.** For a path p : h ⇝ h′ in Map_Mod(σ, τ), read p as a (J × 𝔼)-point. Its graph (P6 at J × 𝔼) is a (J × 𝔼 × Λ)-model. The values of θ there give a path T_p : T_h ⇝ T_{h′}.
  - *Solutions:* (p, T_p). Given p, T_p is determined by the sections.
  - *(S-contr):* p ranges over a path space of a contractible space.
- **Composites: the packages Gr_n** (repair of the second reading, `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1.1; checked here).
  - *Why the earlier version failed.* It prescribed only the boundary of a (J × Λ²)-model and took a limit at the centre. The boundary of Λ² is a cycle, so its limit also contains a loop in υ. Example: σ = τ = ⊤, and υ has a point whose loops are ℤ; then the limit is ℤ.
  - *The map m_n.* Order Λ by r ≤ e^±, and put m_n : Λⁿ → [n], m_n(x) := the number of leading coordinates of x equal to e⁺. It is monotone, since moving a coordinate up from r never lowers the count. The face x_i = e⁻ is constant in the later coordinates. The face x_i = e⁺ is m_{n−1} followed by the injection that omits i − 1.
  - *Check at n = 2.* The faces x₁ = e⁻, x₂ = e⁻, x₁ = e⁺ and x₂ = e⁺ give the constant model p*σ₀, Gr(σ₀ → σ₁), Gr(σ₁ → σ₂) and Gr(σ₀ → σ₂) respectively. The centre goes to 0.
  - *Data:* a chain σ₀ → … → σ_n of strong J-model morphisms, with its composites.
  - *Solutions:* a (J × Λⁿ)-model with the prescribed end faces, **together with an identification with m_n*(chain)** that extends the identifications on the faces.
  - *(S-contr):* restriction to the end faces is a fibration, so the pairs that extend given ones form a contractible space. The corners are strict.
  - n = 1 is P6. At n = 2 the values of θ, read on the faces by P6′ (the constant face read as the identity, §4.6), give c_{h,k} : T_h T_k ≅ T_{hk}. Gr_3 gives associativity, and Gr_n gives the higher coherences. So h ↦ T_h is a coherent functor.
- **Identities.** Gr(1_σ) is identified with m₁*(1_σ) = p*σ, by a path of (J × Λ)-models with fixed ends. The values of θ along that path, a (J × Λ × 𝔼)-point, join T_{1_σ} to the reading of the constant model, which is 1 by D′. Call this ι.
  - The earlier text took ι from ω. That is not enough: ω compares the legs only at the sorts, and Φ is not a functor.
  - *Compatibility with c_{1,1}.* Gr_2 of the chain (1_σ, 1_σ) is identified with m₂*(1, 1) = p*σ over J × Λ², by a path that extends the paths on its faces. The values of θ along it join c_{1,1} to the comparison at the constant model, which is the identity by D′. So c_{1,1} = T_1 ι.
  - With associativity, c_{h,1} and c_{1,h} are T_h ι and ι T_h, by the usual argument for units. That argument needs exactly this compatibility.
- *u, w and cone_h* were BREP's cells. *Removed 2026-12-23 (S.5).* T_h, its paths, Gr_n and ι stay: the (nat) package uses them.

### 4.8 P8: FULL and SUB (removed), and P8′: the full image and (full)

*FULL and SUB are no longer rules (ledger E32, spec PR 2294). Their package is kept in the history of this file.*

**P8′** [added 2026-12-23, thread "Review the conservativity reduction proof"; argued, unchecked].
- *Core* (rewritten after H-4). Core(Y) is the last groupoid over Y: ∀(e : X → Y; the datum Inv(ev_k) on the carrier), as in S.6′. In 𝒱^J the groupoids are the pointwise ones, since Inv is pointwise. The coreflection onto them is postcomposition with Core of 𝒱, so Core is pointwise: Core(Y)_j ≃ Core(Y_j). No package is needed beyond P4 with the last-structure lemma.
- *Img(g).* An initial model whose targets are `lim` (with d and d′ one-sided, spec ch. 6 §6.8). This is P4. It is also **pointwise when L, G and g vary with j**, that is, Img(g)_j ≃ Img(g_j). For a vertex j, evaluation at j has a right adjoint N ↦ Ran_j N, a product over the arrows into j. With the relative form of Lemma 1.2 it sends models to models, because every source of Img is made from cotensors by the constant shape ⟦D¹⟧ and so is pointwise. So evaluation preserves the initial model. The argument fails for signatures with an internal hom out of a varying parameter (check §2).
- *D, Cell(X), (img) and (cells)* (`ad-hoc-primitives.md` §2.4) [added 2026-12-23; argued]. All four rows hold in every diagram model 𝒱^{(J)}, given that they hold in 𝒱.
  - *D* is a first structure at constant parameters, so it is the constant diagram on D (P1 notes, first and last structures). So is ℕ.
  - *Cell(X) is pointwise,* although it is a last structure and X varies with j. A last structure fails to be pointwise when a source involves a varying parameter, as in K\A. The sources of Cell are W and D ×_ℕ W (the form N ×_P W with N = D, P = ℕ; formerly |W| and |W| ×_ℕ D), and ℕ and D are constant. So, in 𝒱^J, – ×_ℕ D and |–| are postcomposition with single functors of 𝒱 (or of 𝒱/ℕ), and so are their right adjoints, the relative cotensor [D, –]_ℕ and the inclusion of groupoids. Core, the right adjoint of that inclusion, is postcomposition too. Then a map W → Cell(X) is a map |W| → Core[D, X]_ℕ, that is, a map W → Core[D, X]_ℕ. So Cell(X) ≃ Core[D, X]_ℕ, computed by functors that are all pointwise. Hence Cell(X)_j ≃ Cell(X_j), and Cell(f)_j ≃ Cell(f_j).
  - *(cells).* Data: f and i : Inv(Cell(f)) in 𝒱^J. Inv is pointwise, so i gives Inv(Cell(f_j)) at each j, and (cells) in 𝒱 gives Inv(f_j). A map of 𝒱^J that is an equivalence at each j is one, since maps of 𝒱^J are strongly natural. The solution space is Inv(f), a proposition, now inhabited and so contractible. Faces and projections preserve this, because everything is pointwise.
  - *(img).* Core, G ×_{Core(L)} G and Img(g) are pointwise (P8′ above), so the same argument applies.
  - *(nat) and (nat-β)* at both rules are trivial, since their types are propositions.
- *(full), both directions.* Data: the arity's values at J, and an element of Inv(k), resp. Inv(h). Solutions: an element of Inv(h), resp. Inv(k), with the given ends.
- *(S-contr).* Inv in 𝒱^J is pointwise, because a strong natural transformation is invertible iff its components are. Monics and full faithfulness are pointwise as well. So (full) holds in 𝒱^J by its truth in 𝒱 at each j, and the space of elements of Inv is contractible (Inv is a property, spec ch. 3 §3.3).

### 4.9 P9: descent, gluing along a cell of type ≡ or → [rewritten 2026-12-23 for (DESC) of `descent-and-what-it-gives.md` §1; argued, unchecked]

*The old P9 was for DESC at cocartesian θ over a labelled colimit, and it is replaced.* The rule now glues fibrations over S, the colimit that glues B and C along one cell c : ι_B j ⇒ ι_C k of type T. For T = ≡ this is the pseudo pushout. For T = → it is the lax pushout, and the Gray cylinder S₀ ⊗ ⟦D¹⟧ is a case of it. Fib(X) is the finite context of `kernel-summary.md` §7: an algebra α : p ↓ X → E with α ∘ η ≡ 1 and Inv(α · ρ).

**H3, row 12, restated.** For every shape J:
- (a) the colimit S is formed in 𝒱^J pointwise;
- (b) Fib(–) is pointwise in this sense: the lax comma, the algebra equations and Inv are limits, and Inv is pointwise. [⟦D¹⟧, S] is pointwise because ⟦D¹⟧ is constant and ⊗ is pointwise. So a fibration over S in 𝒱^J is a **section** over J of the fibration of categories with fibres Fib(S_j) and pullbacks u*. That is, a family E_j with maps of fibrations E_j → u*E_{j′}, coherently. It is **not** a limit of the spaces Fib(S_j): at S = ⊤ that limit over Λ is 𝒱, while Fib_J(⊤) = 𝒱^Λ (`reviews/theorem-r-new-packages-check-2026-12-23.md` §1);
- (c) in 𝒱 the comparison R_S : Fib(S) → Desc_T(B, C, A; c) is an equivalence **of categories**: level 0 gives the objects, and level 1, for any two fibrations, gives the morphisms (straightening, Loubaton Thm 4.1.4.2 and Cor. 4.1.4.3; citation level). Here Desc_≡ is (F_B, F_C, e, Inv(e)), and Desc_→ is the same with e arbitrary. A morphism of Desc is (h_B, h_C, σ) with σ of type ≡. A datum in 𝒱^J is a section of these categories. At T = → each e_j is arbitrary, and its square along u : j → j′ is of type ≡ because naturality along J is strong;
- (d) R is natural in base change along maps of gluing data. Restriction to the pieces is base change, and base changes compose. Transport along c commutes with base change (`descent-from-algebras.md` §2.3).

By (c) and (d), the R_{S_j} are equivalences of categories that commute with u*. So they induce an equivalence on sections, and that is R_{S,J}. Maps in Fib_J(S) are ends of the maps in the Fib(S_j), so the levels k ≥ 1 follow. For a directed k-cell take maps into F′^{Dᵏ}: the cotensor by a constant shape is pointwise, and R commutes with it.

**The package, level 0.**
- *Data:* the arity at J, namely B, C, A, j, k, the colimit S with its cell c, F_B, F_C, e, and Inv(e) if T is ≡.
- *Solutions:* glue ∈ Fib_J(S), with Inv maps of fibrations from its restrictions to F_B and F_C, and a cell of type ≡ between its restricted transport along c and e. Following the convention of §0, the identifications are part of the solution. So is a **comma object** C of p with α′ : C → E. The kernel's p ↓ S is a chosen limit that this package cannot know, so the value of α is α′ after the canonical equivalence from the chosen p ↓ S to C, a P3 value. The same applies to every operation whose result is a telescope (check §1).
- *(S-contr):* a point of the fibre of R_{S,J} over (F_B, F_C, e) is a fibration E with a path from R(E) to the datum. By completeness, a path is an equivalence in Desc: h_B and h_C invertible maps of fibrations, and σ : h_C ∘ tr_c(E) ≡ e ∘ h_B. That is the list of solutions. So the solution space is the fibre of an equivalence, which is contractible. ✓

**Maps and cells: two finite operations** [rewritten 2026-12-23 for the finite form, `reviews/descent-maps-finite-form-check-2026-12-23.md`, with D1-a, D1-b and P = all maps over A]. The families at every level are replaced by (DESC-po, maps) and (DESC-lax, maps). Each states Inv of one comparison of map objects, with the parameter on the left:
- Fib(F, F′) := ∀(m : (W, E ▸ E′), s : m ; p′ ≡ pr ; p, c′, r), with (c′, r) the ≡-pair for Inv(c_m) (D1-b), and Map_A(G, G′) is the same cone without (c′, r).
- (DESC-po, maps): Fib(F, F′) → Fib(F_B, F′_B) ×_{Map_A(j*F_B, k*F′_C)} Fib(F_C, F′_C), with the legs given through c_F and c_{F′}.
- (DESC-lax, maps): Fib(F, F′) → {(h₀, h₁, σ)}, with σ an ≡ in Map_S(i₀*F, i₁*F′).

**The package for each.**
- *Data:* F, F′ ∈ Fib_J(S), with their restrictions and transports, all values of the arity at J.
- *Solutions:* an element of Inv(comparison) in 𝒱^J. This is a proposition, so (S-contr) holds once it is inhabited. Faces and projections preserve it, since each is a value.
- *It is inhabited.* By Yoneda, it is enough that the comparison is an equivalence on W-points for every W in 𝒱^J. By D1-a, a W-point of Fib(F, F′) is a map of fibrations F → V_W(F′), where V_W is the right adjoint of W ⊗ –. V_W(F′) is again a fibration, with its algebra given pointwise (check §1). The same holds for the target, piece by piece, because V_W commutes with base change. So on W-points the comparison is the action of R_{S,J} on the hom from F to V_W(F′). R_{S,J} is an equivalence of categories (above), so this action is an equivalence, naturally in W. ✓
- *No pointwise claim is used.* The map objects need not be pointwise in 𝒱^J, since E varies with j and Fib(F, F′) is an internal hom out of it. The argument goes through W-points only.
- *Directed cells* are W = ⟦Dᵏ⟧ points. They need no separate clause, and no prescribed boundary: "Inv of a map of objects" contains uniqueness in every dimension.

**Both variances.** The duality that reverses cells of every dimension keeps the order of ⊗, exchanges the ends of ⟦D¹⟧, and sends Fib to Fib⁻. It acts on 𝒱^J shape by shape, so the package for Fib⁻ is the image of this one.

**(DESC-loc), if it is adopted** (`descent-from-algebras.md` §3.2a). The localisation Y[W⁻¹] is pointwise in 𝒱^J. Fib(Y[W⁻¹]) is the full subcategory of Fib(Y) on the fibrations whose transport along W is invertible, which is an equivalence-invariant predicate, and it is pointwise. So the package is the same: a fibre of an equivalence.

**What is not covered.** Gl (T5), as for every package. And (c) is at citation level in Cat_ω. For C and the coinductively complete model it is H3's obligation, and it is owned by "Prove the whole kernel sound".

### 4.9′ The rules now on the sheet: (universal), (effective), and Fib(X) in the ℓ-form *[2026-12-23: (b) and (c) are superseded by `descent-single-rule-soundness.md` §2 for the present one rule. (a) stands.]* [added 2026-12-23; read (`reviews/theorem-r-universal-effective-check-2026-12-23.md`), R-1 to R-4 applied]

*Sheet §7 has (universal) and (effective) as the rules, and (DESC) and (DESC-maps) are derived (§11). So the packages above, for (DESC) and (DESC-maps), are kept only as a check: those two are now opaque definitions, and their values in 𝒱^J are the values of their bodies (`descent-forms-translation.md` §§1–2, read). Fib(X) is now the ℓ-form, which replaces the algebra form α ∘ η ≡ 1, Inv(α · ρ) assumed in (b) above.*

**(a) Fib(X) in 𝒱^J.** The entries are α : T E → E, o : p ∘ α ≡ cod, ℓ : pr → α, c, and Inv(P), with P : L → Q a map of last structures over T E × E.
- T E = E ×_X [⟦D¹⟧, X] is a limit by a constant shape, so it is pointwise.
- L represents (t, e, v : α t → e), so it is the comma α ↓ E. Q is the object M of (t, e, a, k, r). Both are limits by ⟦D¹⟧ and ⟦D²⟧, so both are pointwise. P is a map between them, so P is pointwise, and Inv(P) holds in 𝒱^J iff it holds at every j.
- So ℓ-data on p in 𝒱^J are ℓ-data on each p_j, natural in j. *(R-4)* This uses that the value of P at j is the P of (α_j, ℓ_j, o_j, c_j). Under the equivalences of last structures L_j ≃ L(F_j) and Q_j ≃ Q(F_j), P_j corresponds to P(F_j), by uniqueness of lifts. Naturality of α says that the transitions preserve transport. *Conversely (R-3)*, take a section. At each transition u the square of α is the comparison c_u : α_{j′} ∘ T(u) → u ∘ α_j. It is invertible because u is a map of fibrations, so (eqv) makes it a cell of type ≡. ℓ is natural because two lifts of one cell are joined (the entry j). The coherence over composites in J holds because Fib is a property, so the comparisons are unique. This is (b) above with the ℓ-form in place of the algebra form, and the conclusion is the same: Fib_J(S) is the category of sections of the Fib(S_j).
- That any two elements are joined is a derivation in the kernel (`fibrations-by-lifts.md` §2), so it needs no package.

**(b) (universal).** *If descent becomes the single rule (effective)⁺ (S115, `descent-is-effectivity.md`), (b) and the case v = − are derived. Then they are checks and not packages. (a) and (c) at v = + stay. (c) uses (universal) only in 𝒱, in R-1 step 1, where it is a theorem about 𝒱 and not a rule, so nothing in (c) changes.* The rule is needed at → only. At ≡ it is derived (`universality-from-last-structures.md`, read), and the argument here is a check. Data: F ∈ Fib_J(S), with its ends E₀, E₁ and transport t = tr_c.
- Each of these is a term built from limits, so each is pointwise. Hence (F_j, t_j) is the datum at j.
- L(t) = μ(X; i₁, m : (E₀, I ▸ X), m|₁ ≡ t ; i₁, Inv of the square) is a first structure. Its parameters stand in sources, and I is constant. So it is the nested first case of H4′(b), with the Inv entry read on the uncurried multimap, as for P(A⃗) in §4.12 (b). Hence L(t)_j ≃ L(t_j).
- The map L(t) → E is the lift of (the lifts, the end 1), so it is pointwise. *(R-2)* This argument takes that map to be a kernel term. Its inverse data for the squares of m at vertical arrows are given by a derivation, since lifts are natural in vertical arrows up to ≡. Then its value at j is the lift for F_j. If the sheet's wording leaves the inverse data free, the claim still holds, because Inv(f) moves along f ≡ f′ by contraction and the space of choices is contractible. The same holds for the maps E_k → ι_k*L(h) in (c).
- Solution: an element of Inv of that map. This is a proposition, contractible once inhabited, and it is inhabited at each j by (universal) in 𝒱. *(R-4)* Moving Inv along L(t)_j ≃ L(t_j) needs the triangle with the two maps to E_j. It commutes because maps out of a first structure are unique, and both maps have the same data.

**(c) (effective).** Data: E₀, E₁ ∈ Fib_J(A), and any h : E₀ → E₁ over A. L(h)_j ≃ L(h_j) as in (b). The outputs, in order:
- *A fibration structure on L(h) → S.* By (a) it is a property, and it exists iff each L(h_j) is a fibration, which is (effective) in 𝒱, and each transition L(h_j) → u*L(h_{j′}) is a map of fibrations. The transition lies over a ⊗ I : S_j → S_{j′}, with a := a_u. The Theorem of `descent-comparison-form.md` §3 is about maps over one base, so it applies only after a base change. *(R-1)* The argument has four steps, and each uses only rules that are sound in 𝒱.
  1. (a ⊗ I)*L(h_{j′}) has ends a*E_{k,j′}, and its transport is a*tr_c. That transport is ≡ to a*h_{j′} by the third output of (effective) in 𝒱, because base change preserves lifts. So by (universal) in 𝒱 the fibration is L(a*h_{j′}).
  2. The transitions of E₀ and E₁ are maps of fibrations over a, so they are vertical maps of fibrations u_k : E_{k,j} → a*E_{k,j′}. Take σ to be the naturality square of h, of type ≡. The Theorem applies to (u₀, u₁, σ) over S_j and gives the map of fibrations Φ(u₀, u₁, σ).
  3. The transition L(u₀, u₁, σ) agrees with Φ(u₀, u₁, σ) on i₁ and on m, since Φ preserves lifts. Maps out of a first structure are unique, so the two are ≡.
  4. Composing with the cartesian map (a ⊗ I)*L(h_{j′}) → L(h_{j′}) shows that the transition is a map of fibrations over a ⊗ I.
At ≡ the same argument works with the pushout in place of the cylinder.
- *Inv of the ends E_k → ι_k*L(h), and Inv of the comparison tr_c ⇒ h.* These are propositions. Both maps are pointwise, so they are invertible because they are invertible at each j by (effective) in 𝒱. *(R-4)* The comparison is built from the fibration structure on L(h) in 𝒱^J. Its restriction to j is a fibration structure on L(h_j), not necessarily the one that (effective) in 𝒱 gives. The two are joined because Fib is a property, and the comparison is natural in the structure, so its invertibility moves along the join. The comparison's type also uses the inverse of E₁ → ι₁*L(h), and that inverse is pointwise by the same argument.

So each solution space is a proposition and is inhabited, which gives (S-contr). (S-face) and (S-deg) hold because faces and projections are values.

**(c′) The glued object as the sheet now writes it** [added 2026-12-23, after the single rule of sheet §7; argued, unread]. The sheet's (effective) uses G_≡(h) := E_B ⊔_{j*E_B} E_C and G_→(h) := (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁ in place of L(h). Its last clause says that the arrows e → h(e) are lifts, Inv(P_m), instead of the comparison tr_c ⇒ h being invertible. Neither change matters here.
- *Pointwise directly.* G_T(h) is a finite limit followed by a pushout, so it is pointwise in 𝒱^J, and the step "L(h)_j ≃ L(h_j)" becomes literal.
- *Uniqueness out of G_T(h).* The steps that used uniqueness out of L (R-1 step 3, R-4) use instead uniqueness out of the pushout and the description of maps out of (A ⊗ I) ×_A E₀ as multimaps (E₀, I ▸ Z) with inverted vertical squares (`descent-comparison-form.md` §1 (a), derived on the sheet).
- *The last clause.* Inv(P_m) holds iff the comparison tr_c ⇒ h is invertible, by the Yoneda argument of `fibrations-by-lifts.md` §2. Inv(P_m) is also a proposition of the same kind: P_m is a map of comma objects, so it is pointwise.

So (c) holds for the sheet's form with G_T(h) for L(h), and the R-steps are unchanged.
- *The two-clause form (PR 3395).* The sheet's (effective) now has only two clauses: the fibration structure and Inv of the ends. That the transport is h is a theorem (sheet §11). This removes the third output of (c), and with it its R-4 paragraph. R-1 step 1 used the third output only as a fact in 𝒱, where it is still true, being a theorem there. The plain pushout is the G_T(h) above. So §4.9′ covers the sheet as it stands, with one case fewer.

**(c″) Superseded for the present rule** (2026-12-23). For (effective) with a plain pushout and two clauses, the package is `descent-single-rule-soundness.md` §2 (read: `reviews/descent-single-rule-soundness-check-2026-12-23.md`, P-1 and P-2). That package is shorter: G_T(h) is pointwise, the transitions are Φ(u₀, u₁, σ) by Proposition 9 step 1 of `descent-is-effectivity.md`, and Proposition E identifies the pushout with a realising fibration without descent. (b), (c) and (c′) above are kept as the record. (a) is unchanged.

**(d) What changes above.** At level 0, P9 is now the value of the body of glue, which is the pushout of total objects at ≡ and L(e) at →. The two computations agree, since both are fibres of R_{S,J}. The finite form for maps is the theorem of `descent-comparison-form.md` §3 read in 𝒱^J. Its input, maps out of L(h), is P4. So the check through W-points above is no longer needed, but it remains correct.

### 4.10 P10 and the remaining heads (repair T4) [P10 repaired after the second reading, §1.3; checked and applied]

**P10: (CYL-ind)** (repair of the second reading §1.3, checked here).
- *Why the earlier version failed.* A lives over Γ, E_δ, where E_δ := (δ′, c, q), and not over Π, since A may mention c and q. So ⟦A⟧ cannot be evaluated at a path ĉ in Π. Also, comp needs the path to be literally constant at o := (δ, 1, refl).
- **P10a.**
  - *Data:* δ and a J-point e of E_δ.
  - *Solutions:* a (J × 𝔼)-point ê of E_δ with ends o and e.
  - *(S-contr):* E_δ(J) is a based path space, contractible by H6b for c and for the q's. The solution space is a path space in it.
  - *Supplied q* (spec §3.9, X4 of PR 2356). At an entry with a property certificate, q is not a coordinate of E_δ: it is the certificate's instance at (conj(c; e), e′). E_δ(J) stays contractible, because the certificate makes the evidence for one cell contractible at every shape (it is a term, so it is natural in J), so forgetting the supplied q is an equivalence onto the based path space of the remaining coordinates. Free q's (at `trunc n`, `linv_p`, gap marks, uncertified schemes) are as before. *(Added by "Prove the whole kernel sound", G1 of `kernel-coverage.md`.)*
  - *Prescribed:* on the data with e = o, which are closed under faces and projections, ê is the constant point. Extend by the relative Lemma S.
  - **H6b is used here, in conj, and at the variables of type ≡ of the coherence rule's pasting contexts (P1 notes).**
- **P10b.**
  - *Data:* ê, the family of values of A over all shapes, and d.
  - *Solutions:* a section a of ⟦A⟧(ê) over J × 𝔼 with a = d at the first end.
  - *(S-contr):* by H6a.
- *The value.* ind is a at the second end.
- *comp:* at e = o, ê is constant, so ⟦A⟧(ê) is constant by (I), and a is a path from d to ind.
- *Marks:* `inv` and `ps` are invariant along 𝔼, so ind has the marks of d.
- This contains the diagram case of ind (§46.3 step 5).

*2026-12-23: (CYL-ind) and ind are gone. P10a and P10b are now the package of the general form of the coherence rule (P1 notes), with d the pattern's coherence. conj, the evidence forms, certificates, (G-abs), (LOC-fib), (FIB-tr), the Trunc fillers and (GRPD-intro-rel) are gone. **Opaque definitions** are interpreted by their bodies.*

### 4.11 Chapter 8, (EQ-pt), (MIX-intro) and FULL at certified schemes (kernel-coverage G3) [packages agreed with "Prove the whole kernel sound", `kernel-soundness.md` §52]

Chapter 8 has no judgmental planar substitution. The slot action ⟪L, –, R⟫ is a term former, and its laws (nest, unit, swap) are cells, given by (SLOT-coh) (spec §8.1; `slot-coherence.md` §0). So no case below needs a strictly associative model.

**P11: multimaps and the slot action.**
- *Reading.* A multimap t : (X₁, …, Xₙ ▸ Z) at shape J is a map ⊗ᵢ Xᵢ → Z in 𝒱^{(J)}, where ⊗ is the Gray tensor chosen by P2 at each shape. The empty list reads as I.
- *Data:* the values of t, of s, and of the list (L, R) around the slot.
- *Solutions:* a map ⊗L ⊗ (⊗ of s's inputs) ⊗ ⊗R → Z, together with an identification with t ∘ (1_L ⊗ s ⊗ 1_R).
- *(S-contr):* composites with their identification form a contractible space, by Segal completeness of 𝒱^{(J)}.
- *Strictness.* (E), (I) and (S) hold for P11 because its data are values. The laws of the slot action are *not* made strict here. They are cells, and their interpretation is the next item.
- *⊗ and I* are P2 instances (universal objects) at every shape, computed vertexwise. *\ and /* are P2 instances whose solution at shape j is the finite end over j/J (Lemma 1.2), not a vertexwise residual. By Lemmas 1.2 and 1.3, restriction and the constant-diagram functor preserve all four.
- *Shape inputs and the multimap judgment's universal multimaps (the rows of §8.1):* also P2. Each row is the representing object of a contractible space of universal multimaps.

**(A1), (C1′).** Their types are Inv of a canonical map, a proposition, and Inv is pointwise. So the solution space is contractible once inhabited, and soundness in 𝒱 inhabits it.

*Removed 2026-12-23 (S.5): the (SLOT-coh) and (SLOT-coh⊗) package (its complex survives as the complex of Δ, P1 notes), the marks and evidence, (a′), P12 for (EQ-pt) and (MIX-intro), and P8 at a certified scheme. The texts are in the history of this file.*

### 4.12 Structures in multimaps, (prod) at every n, and descent with the sign v [added 2026-12-23; read, `reviews/theorem-r-4-12-check-2026-12-23.md`, W-1 and W-2 applied]

*For the sheet after PRs 3201, 3203 and 3204. These were the three gaps that `kernel-soundness.md` S.4 listed for Theorem R's packages.*

**(a) Structures in multimaps.** Since S121 and S123 the inputs beside the carrier on the sheet are (arrow) and the residuals on lists, and (shape) is derived. This paragraph is the residual case; the arrow case is the (arrow) row of S.3, and the general structures in multimaps reduce to these. A structure in the multimaps (A, –, B ▸ T) is, by currying, a structure in maps into A\T/B. In 𝒱^J the residuals are P2 values: at a vertex j, an end over j/J (§4.11, P11). Currying is the adjunction ⊗ ⊣ \, /, which holds in 𝒱^J by P2's definition, naturally in J. So the solution space of (lift) for the multimap structure is equivalent to that of the curried structure, which is P4 for first and P3 with the last-structure lemma for last. The equivalence is natural in faces and projections, by Lemmas 1.2 and 1.3. So (S-face), (S-deg) and (S-contr) transfer. (unit) likewise. *The cone on a list* W₁, …, Wₙ (W-1 of `reviews/theorem-r-4-12-check-2026-12-23.md`) is a structure on W₁ ⊗ … ⊗ Wₙ, and ⊗ is vertexwise by P2, so the same argument applies.
- *(nat) at such structures.* The residual is not vertexwise in 𝒱^J, so H4′(b) does not hold literally. What Lemma 4.6′ uses along a factor Λ, at points constant along Λ, is commutation with p* and with the end faces, and residuals have it by Lemmas 1.2 and 1.3. So the graph lemma, and with it Corollary 5.0, holds for these sources and targets. H4′(b) should be read in that form: "commutes with restriction to end faces and with projections".

**(b) (prod) at every n.** The type is Inv(P(A₁, …, Aₙ) → A₁ × … × Aₙ).
- *P is pointwise.* P(A⃗) = μ(X, m : (A₁, …, Aₙ ▸ X), mix at every cut) is a first structure whose parameters, the Aᵢ, stand only in sources. Its mix entries are Inv-data, a property. They go through residuals, which are not vertexwise in 𝒱^J. So read them on the uncurried multimap (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), and use that a cell of Fun^str(J, 𝒱) is invertible iff it is invertible at every vertex (W-2 of the check). So it is the nested first case of H4′(b): evaluation at j has the right adjoint Ran_j, and the Gray tensor of the inputs is vertexwise (P2). So P(A⃗)_j ≃ P(A⃗_j). × is a limit, so it is pointwise, and the canonical map is the lift of the projections, so it is pointwise too.
- *The package.* Data: the Aᵢ. Solution: an element of Inv of the canonical map, a proposition, so contractible once inhabited. It is inhabited because the map is invertible at each j by (prod) in 𝒱 (`kernel-soundness.md` S.2, row (prod); read in `reviews/kernel-soundness-prod-and-pullback-check-2026-12-23.md`), and maps of 𝒱^J are strongly natural.
- (nat) and (nat-β) are trivial here, since the type is a proposition.

**(c) Descent with the sign v.** At v = +, P9. At v = −, the sheet defines the rule as the image of v = + under the total dual D (S.3 of `kernel-soundness.md`). D is an automorphism of 𝒱, covariant on maps. It acts on 𝒱^J by postcomposition, so it commutes with faces and projections, and it keeps strong naturality squares. The package at v = − is P9 conjugated by D: data D(datum), solutions D(solutions). D is an equivalence of the solution spaces, so (S-contr) transfers, and so does the finite form for maps. The parameter W stays on the left, because D keeps the order of ⊗.

### 4.13 (lift) and (unit) at k-cells of cones (`cells-of-structures.md` §5) [rewritten 2026-12-23 for the rule of PR 3267; argued, unread]

*If the sheet adopts (pairs) (`arrows-into-limits-as-shapes.md`), this is replaced by `shape-form-metatheory.md`.*

**The rule now** (sheet §6, "Arrows into a limit"; `cells-of-structures.md` §5 after PR 3267). It no longer speaks of operations. A k-cell into a limit at an operation entry is the value of the entry at S(W ⊗ ⟦Dᵏ⟧). That follows from the rule for maps, applied at the apex W ⊗ ⟦Dᵏ⟧, together with (shape). The only new clause concerns the last entry r of a cone, a cell of dimension j whose source is X: an arrow (or k-cell) f → f′ into ∀(Δ₀, r) is a given κ : f ; p → f′ ; p together with a cell of type ∂(κ, r). A cell entry with another source is curried first, so that it has source X.

**The package for the clause.**
- *Data:* f, f′, κ and the cell θ of type ∂(κ, r). Here κ is an **argument**, a value, and not a lift chosen by an earlier package.
- *Solutions:* a k-cell [κ, θ] : f → f′ into U, with identifications of its Φ₀-part with κ and of its r-part with θ.
- *(S-contr):* by (shape), a k-cell into U is a map W ⊗ ⟦Dᵏ⟧ → U, and U represents cones in the apex (P3 at apex W ⊗ Dᵏ, §4.3). At the entry r, the component of a cone on the cylinder is a map (W ⊗ ⟦Dᵏ⟧) ⊗ ⟦Dʲ⟧ → A over its boundary. The type ∂(κ, r) describes the same thing through ⟦Dᵏ ⊗ Dʲ⟧ ≃ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧, Campion's polygraph with one top cell, which is constant along J. So the solutions form the fibre of an equivalence, which is contractible. ✓
- *(S):* the data are values, so substitution is strict. ✓ *(nat):* unchanged.
- *Operations:* nothing to add, since P3 at the apex W ⊗ ⟦Dᵏ⟧ is the rule for maps. That covers A × X and N ×_P X, so the counterexample below no longer applies to the rule.
- *Coinductive objects* are not covered by the clause, and they need nothing: k-cells into them are maps out of the cylinder, by (shape) and the rule for maps.

**On (c), the move along λ.** It goes, as the author expected, because κ is an argument. One move of a weaker kind stays. Precomposing with g : V → W gives g ▹ κ : g ; (f ; p) → g ; (f′ ; p), while the clause at V asks for (g ; f) ; p → (g ; f′) ; p. These are joined by the associativity coherence, and ∂(g ▹ κ, r) is joined to the type at V in the same way. So c ∘ g moves along **coherences only** (mv over associators). That is a pasting, with no use of (unit) or (lift).

*The text below is the version for the earlier definition, kept as the record of the counterexample.*


*This tests the corrected definition, as the coordinator asked. The definition: a k-cell of cones of Φ = (Φ₀, e) is a k-cell k₀ of Φ₀ together with k_e, of the type of the interchange cell e ⊗ κ, where κ := [k₀].*

**The package, by recursion along Φ.**
- *Data:* a k-cell of cones (k₀, k_e) at J. That includes the values of κ = [k₀] and of its identification υ₀ ∘ κ ≡ k₀, because the type of k_e contains them. So the datum of the package at Φ contains the **solution** of the package at Φ₀. Lemma S chooses the sections along the telescope, so this is an earlier choice, as for any head whose arguments contain a term built by another head.
- *Solutions:* a k-cell [c] : W → U with an identification υ ∘ [c] ≡ c, componentwise: its Φ₀-part is identified with κ, and its e-part with k_e.
- *(S-contr), at cell entries and at operations with source X or a ⊗-list (see the counterexample below for the other sources):* U is the pullback of U₀ and [⟦Dʲ⟧, A] over [⟦∂Dʲ⟧, A], and these are pointwise in 𝒱^J. A k-cell W → U over κ is an extension of a multimap along (W, ⟦Dᵏ⟧ ⊗ ⟦∂Dʲ⟧ ∪ ⟦∂Dᵏ⟧ ⊗ ⟦Dʲ⟧) → (W, ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧). That is one cell of dimension j + k attached along its boundary (§5.6 there), and the shapes are constant, so this is pointwise too. So, given κ with its identification, the solutions are the fibre of an equivalence over k_e, which is contractible. By induction along Φ, the whole space is contractible. ✓
- *(S):* the type of k_e uses [k₀], and [k₀][σ] is literally [k₀[σ]], because data are values. So substitution in Γ needs no move. ✓
- *(nat), (nat-β)* for terms built with these lifts: Corollary 5.0 applies unchanged, since H4′ is about sources and targets, and (nat) speaks of any term.

**A counterexample at operations whose source is not X: the row "operation | any | a k-cell between the values" is unsound.**
- *The instance.* The cartesian cotensor A\ᵐC := ∀(e : A × W → C) is a cone (sheet §6, instances). Take W = ⊤ and k = 1. A 1-cell of cones from f to g, for f, g : A → C, is by the table "a 1-cell between the values". That is a multimap (A, ⟦D¹⟧ ▸ C), a **lax** transformation A ⊗ ⟦D¹⟧ → C.
- *What (lift) gives.* A 1-cell between points of A\ᵐC, that is, a map ⟦D¹⟧ → [A, C]_×, which is A × ⟦D¹⟧ → C, a **strong** transformation. υ ∘ [c] ≡ c then says that every lax transformation is ≡ to the restriction of a strong one along A ⊗ ⟦D¹⟧ → A × ⟦D¹⟧. So its naturality squares are invertible.
- *In C this is false:* take A := ⟦D¹⟧, C := ⟦D¹⟧ ⊗ ⟦D¹⟧, and the identity transformation, whose square is a non-invertible 2-cell. So (lift) at k = 1 is unsound for A\ᵐC as the table reads it.
- *Why.* For a source S(X) other than X, the cell e ⊗ κ is e ∘ S(κ), and S(κ) = A × κ factors through A × (W ⊗ ⟦Dᵏ⟧). The canonical map (A × W) ⊗ ⟦Dᵏ⟧ → A × (W ⊗ ⟦Dᵏ⟧) is not invertible. So the cells of that form are not all k-cells between the values. For the sources X and the ⊗-lists (A, X), (X, A) there is no problem, because A ⊗ (W ⊗ ⟦Dᵏ⟧) = (A ⊗ W) ⊗ ⟦Dᵏ⟧.
- *Repair, for A × X.* At such an entry, k_e is a multimap (A, W, ⟦Dᵏ⟧ ▸ C) with mix(A | W, ⟦Dᵏ⟧). By (prod) with blocks, that is a map out of A × (W ⊗ ⟦Dᵏ⟧). At k = 0 this is the present entry.
- *For N ×_P X* the analogous k_e is a map out of N ×_P (W ⊗ ⟦Dᵏ⟧). That differs from (N ×_P W) ⊗ ⟦Dᵏ⟧ already at P = ⊤, where it is N × (W ⊗ ⟦Dᵏ⟧). It needs a way to write it, and I have none yet. **Open.** Owner: the note's author, with this thread.
- *Last structures with these sources* meet the same point. Tensoring structures by K needs S(K ⊗ W) ≃ K ⊗ S(W), which fails for S = A × X: at W = ⊤ it is A × K against K ⊗ A. So the k-cells of a coinductive object with source A × X must be read the same way.

**The repair, as defined in `fibrations-from-cells.md` §1 (PR 3260):** at an entry whose linear source is N ×_P X, the component of a k-cell is the value of the entry at the apex (W, ⟦Dᵏ⟧): a term with source N ×_P (W ⊗ ⟦Dᵏ⟧), over κ, with the given ends. At source X it is as in `cells-of-structures.md` §5.1. This is the same as the coordinator's "cell over S(W ⊗ ⟦Dᵏ⟧)", and A × X is the case P = ⊤. **This file uses that definition.** Tested 2026-12-23 [argued]. **It is right, and it closes both open points above.**
- *The counterexample.* At A\ᵐC with W = ⊤ and k = 1, the cell is a map A × ⟦D¹⟧ → C, a strong transformation, which is exactly a 1-cell of [A, C]_×. ✓
- *N ×_P X.* Here W ⊗ ⟦Dᵏ⟧ needs a map to P. It is the component of k₀ at the earlier entry x : X → P, a k-cell between x_c and x_{c′}, curried to W ⊗ ⟦Dᵏ⟧ → P. Then N ×_P (W ⊗ ⟦Dᵏ⟧) is the pullback along it. Its ends restrict to N ×_P W along x_c and x_{c′}, so the faces are c_e and c′_e. ✓
- *Soundness.* At an operation, the repaired datum is a cone on the cylinder W ⊗ ⟦Dᵏ⟧, with the given ends. By (shape), a k-cell W → U is a map W ⊗ ⟦Dᵏ⟧ → U, and U represents cones naturally in the apex. So the k-cells of cones are the k-cells into U, for every linear source. In Theorem R this is **P3 at apex W ⊗ Dᵏ** (§4.3) unchanged, and N ×_P – is a pullback, so it is pointwise.
- *Cell entries with such sources* need the same reading: r : u → v of dimension j between maps S(X) → T gives a cell over S(W ⊗ ⟦Dᵏ⟧) ⊗ ⟦Dʲ⟧ with the interchange boundary. For S = X this is the note's componentwise type, by ⟦Dᵏ ⊗ Dʲ⟧ ≃ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧.
- *Coinductive objects. [Corrected 2026-12-23, `reviews/cells-and-fib-soundness-check-2026-12-23.md`: the claim that follows is sound only as a one-way lift, which is (lift) at k = 0 on the cylinder. It is not an equivalence, because maps into a coinductive object are not structures on their source (streams: a point of A^ℕ is not a structure on ⊤). The clause is for cones only.]* *Coinductive objects.* Read the same way, a k-cell of structures is a structure on the cylinder, with S(W ⊗ ⟦Dᵏ⟧) → T(W ⊗ ⟦Dᵏ⟧) and the given ends. Then k-cells into U are maps W ⊗ ⟦Dᵏ⟧ → U, which correspond to structures on the cylinder by (∞,1)-terminality alone. So **no (∞,ω)-terminality and no tensoring of structures is needed**, and the open point for last structures closes. The same holds in Gl: §62's (P, U_syn, x) at the cylinder.
- *What stays.* The move along e ⊗ λ under precomposition (below), now read as a move along S applied to λ's cylinder. And T5's row "(lift) at k-cells", now just "the rule at apex W ⊗ ⟦Dᵏ⟧ in Gl", which §62's rows give once (shape) holds in Gl.

**Where the definition needs a sentence: transport of a k-cell of cones along a map or a morphism.** This is the place the coordinator asked about, where a map meets a term built by the rule.
- *Precomposition.* For f : V → W, c ∘ f has Φ₀-part k₀ ∘ f, so the type of its e-component contains [k₀ ∘ f], while k_e ∘ f has the type with [k₀] ∘ f. These are different terms, joined by a cell λ : [k₀ ∘ f] ≡ [k₀] ∘ f. That cell comes from (unit) and (lift) at Φ₀: [k₀ ∘ f] ≡ [υ₀ ∘ [k₀] ∘ f] ≡ [k₀] ∘ f. So **c ∘ f is defined only after moving k_e ∘ f along e ⊗ λ**, which is a coherence move (mv, §6 of the sheet). Without the move, c ∘ f is not a k-cell of cones as typed. At k = 0 the issue does not arise, because there is no κ in the type.
- *Morphisms.* T(h) at ∀Φ moves a structure along h. At k-cells it has to move k_e along the same kind of cell, between [T₀(h) ∘ k₀] and T₀(h) ∘ [k₀].
- *Semantically* the move is forced: in 𝒱^J the two lifts are different chosen values, joined by a P3 path. So the definition should state the move, and it is well founded, since λ lives at Φ₀.
- **Write-in for `cells-of-structures.md` §5.1:** "c ∘ f and T(h) on k-cells of cones move the last component along e ⊗ λ, with λ : [k₀ ∘ f] ≡ [k₀] ∘ f from (unit) and (lift) at Φ₀."

**Last structures other than cones.** §5.1 defines k-cells for cones, where every target is over Γ. If the rule is meant for coinductive objects as well, two things are missing.
- *The definition.* k_e then has the type of e ⊗ κ with T(κ) in it, so it needs the action of a covariant T on k-cells. That is (lift) at k-cells for the nested structures, which is well founded by nesting. It should be stated.
- *Soundness in C.* Presentability gives a terminal object of the (∞,1)-category of structures. (lift) at k-cells needs terminality in the (∞,ω)-category of structures. The standard route is to tensor structures by ⟦Dᵏ⟧, which needs S(K ⊗ W) ≃ K ⊗ S(W) for linear sources S. This holds for S = X. For S = N ×_P X and S = A × X it fails (see the counterexample above). So the k-cells of such structures have to be read through S(W ⊗ ⟦Dᵏ⟧). **Open**, with the item above.

**What T5 (`kernel-soundness.md` §62) needs for this.**
- *Cones and first structures:* the rule at k-cells in Gl. That is the comparison ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ in Gl, whose syntactic part is the rule itself and whose C-part is Campion's polygraph. It also needs cotensors by disks in Gl, which are glued limits. §62 has the cotensors. It does not have the comparison, so it needs **one row, "(lift) at k-cells"**, which is the row for Λ on cells that `cells-of-structures.md` §5.6 asks to restore.
- *Last structures in Gl:* §62's (P, U_syn, x) is terminal in an (∞,1)-category. At k-cells it needs the same upgrade as in C, with the same open point for N ×_P X.

## 5. Theorem R

**Theorem R.** Fix the sections s_h of Lemma S for the packages of §4, in that order. By structural recursion on terms, every term t over Γ has an interpretation ⟦t⟧, a map of presheaves on □ from points of Γ to values in Y_•. In particular:
- **(E)** ⟦t⟧ commutes strictly with every end face;
- **(I)** ⟦t⟧ commutes strictly with every projection;
- **(S)** ⟦t[σ]⟧ = ⟦t⟧ ∘ ⟦σ⟧ strictly;
- **(B)** for every BREP instance with body c, and every J-point γ and J-model σ, β_σ : π_σ ∘ Λ_Δ c ≅ c(γ, σ) is a value of ⟦–⟧. The same holds for cell bodies at every k, with β strict on the boundary.

*Proof.*

**Definition, (E), (I), (S).** A head is interpreted by s_h at the datum built from its arguments. A binder's datum contains the body family (f : J′ → J, δ over f*γ) ↦ ⟦c⟧(f*γ, δ), over all shapes J′ → J, 𝔼 factors included. This is defined by the induction hypothesis, since c is a proper subterm, and so are the arrows of Φ, FULL's bodies and ind's A.
- (E) and (I): s_h and the data are presheaf maps.
- (S): the datum of t[σ] at γ is literally that of t at ⟦σ⟧γ, because data contain only values.

*(B) and its cell-body repair T3 are removed 2026-12-23 with BREP (S.5). The clause about open terms is now (nat), §5.0.*

### 5.0 (nat) and (nat-β) for any signature whose entries act on maps [added 2026-12-23, thread "Review the conservativity reduction proof"; argued, unchecked]

*Asked by "Prove SUB's binder laws" (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.3). (nat) is needed at signatures with no universal structure, such as Σ_σ for a last-type Σ. Their sources include A ⊗ X, X ⊗ A, A × X, X ×_K E over a groupoid K, and |X|, which are not `lim`.*

**Hypothesis H4′, for a signature Σ that need not have a universal structure.** Each source and target of an entry of Σ:
- (a) is a functor of the structure built so far, on strong morphisms;
- (b) is preserved by restriction to end faces and by projections, and is pointwise along Λ at points constant along Λ, in 𝒱^{(J)} for every shape J. *(Restated after H-1 of `reviews/theorem-r-remaining-rows-check-2026-12-23.md`. The earlier form, "pointwise in 𝒱^{(J)}", meaning that ev_j preserves it, is false for a nested last expression whose object source varies, such as K\X. Lemma 4.6′, Corollary 5.0 and the relative Lemma S use only this weaker form.)* Most expressions are pointwise at every vertex as well, and the list below says which.

Limit-preservation and accessibility are **not** assumed. H4 asks for them only so that H5 holds, that is, so that a universal structure exists. (nat) does not need one.

**(b) holds for every source and target the kernel admits.** At points constant along Λ, only p* along the Λ-factor is needed, and p* preserves every former (Lemma 1.3). Restriction to end faces and projections preserve every former by Lemmas 1.2 and 1.3 and the lemma on last structures (§4.1). The list says more: which expressions are also pointwise at every vertex.
- `lim` expressions: limits in 𝒱^{(J)} are pointwise.
- A ⊗ X, X ⊗ A, A × X, with A a point of Γ: 𝒱^{(J)} = Fun^{str}(J, 𝒱) (H2(b)), and ⊗ and × are functors on strong maps. So post-composition gives these pointwise, and they are H3's ⊗ and × in 𝒱^{(J)} for a factor that comes from Γ.
- X ×_K E over a groupoid K, with the map to K an earlier entry: a pullback, so pointwise.
- |X|: the localisation of X at all its cells, a colimit, so pointwise.
- A constant source A, as in Σ_σ's entry h : A → X: trivially pointwise.
- *Nested first and last structures* (spec, the first-or-last rule; ledger S111) [added 2026-12-23; argued]. These are μΔ′ with X only in the sources of a first Δ′, and ∀Δ′ (last) with X only in the targets of a last Δ′. Both satisfy (b). They are also pointwise at every vertex when the object sources of Δ′ are constant along J, as follows.
  - *Last Δ′, X in targets.* Evaluation ev_j has a left adjoint Lan_j, with (Lan_j N)_k the copower of N by J(j, k). The sources of Δ′ are linear, so they preserve colimits and are pointwise, and they commute with Lan_j when their other factors are constant (A ⊗ –, – ×_K E over a constant groupoid, |–|). A Δ′-structure N over X_j gives one on Lan_j N: a map Lan_j S(N) → T(X, Lan_j N) is the adjunct of S(N) → T(X_j, N) → T(X_j, (Lan_j N)_j). This uses only that T is covariant and pointwise in its arguments, so X and other parameters may vary in the targets. The adjunction lifts to structures, so ev_j is a right adjoint there and preserves the last structure.
  - *First Δ′, X in sources.* Dually, ev_j has the right adjoint Ran_j, with (Ran_j N)_k the cotensor of N by J(k, j). A structure on N over X_j gives one on Ran_j N by the adjunct of S(X, Ran_j N)_j = S(X_j, (Ran_j N)_j) → S(X_j, N) → T(N). The sources are pointwise and covariant in the carrier, so they may contain X. A target is a `lim` expression, and Ran_j preserves limits. A target with a constant factor c, such as "over ℕ", is handled by the relative right adjoint N ↦ c ×_{Ran_j c} Ran_j N on the slice, as in the relative Lemma 1.2. So ev_j is a left adjoint on structures and preserves the first structure.
  - *Where pointwise at vertices fails* (corrected after H-1). A last Δ′ with a **varying** object source, as in K\X = ∀(W; e : (K, W ▸ X)) with K varying in J: (Lan_j(K_j ⊗ N))_k = J(j, k) · (K_j ⊗ N), which is not K_k ⊗ (J(j, k) · N). The grammar allows this, and its value at j is an end over j/J (§4.1, §4.12). It still satisfies (b): end faces and projections preserve it by the lemma on last structures, whose extension by ∅ works with any object source since K ⊗ ∅ = ∅, and p* preserves it. Dually for a first Δ′ with a varying object factor in a target that Ran_j does not reach.
  - By induction on the nesting, every covariant expression of the rule satisfies (b).

**Lemma 4.6′ (graph lemma for Σ).** Under H4′, Str_{J×Λ}(Σ) ≃ Fun(Λ, Str_J(Σ)^{str}) at points constant along Λ, naturally in J. *Proof.* The proof of Lemma 4.6, entry by entry along the telescope. It uses only (a) and (b) of H4′, together with the clause for cell entries. ∎

**Corollary 5.0 ((nat) is sound).** Let c : S ▸ T be a term over Γ, Σ, and h : σ → τ a strong J-morphism of Σ-structures. Let G be the graph of h (P6, which uses Lemma 4.6′ in place of 4.6).
- ⟦c⟧ at (p*γ, G) is a map S(G) → T(G) in Y_{J×Λ}.
- By (b), S(G) and T(G) are the spans of values. Read them by P6′.
- By (E), the two ends are c[σ] and c[τ]. With l⁻¹ and ω, the reading gives the cell nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ], as a value of ⟦–⟧.
- For a cell c at k ≥ 1, the same holds at J × Λ × Dᵏ, with the boundary corrected as in "Cell bodies" above. ∎

**The package for (nat)** (`reviews/theorem-r-new-packages-check-2026-12-23.md` §5). (nat) is a head, so it needs a package.
- *Data:* h : σ → τ, the values of c over all shapes, and the values of S(h) and T(h).
- *Comparison of T.* The reading of T at Gr(h) gives a transport T_h = a₊ a₋⁻¹ (§4.7). The kernel's T(h) is built by the morphism program from the h_d and from (nat) for the terms inside T. By recursion on T the two are identified: at a carrier by ω, and at a limit by P3 from the identifications of the legs. The same holds for S.
- *Solutions:* a cell c[σ] ; T(h) ≡ S(h) ; c[τ], with an identification with the reading of c at Gr(h). *(S-contr):* this is the space of cells with a path from a given one.
- *One level up:* the same at W ⊗ Dᵏ, with the correction T3 of §5 on the boundary.

**(nat-β) at every identity.** It does **not** follow from (S-deg) alone, because Gr(1_σ) is a chosen solution and not a degenerate datum: only its ends are equal. So prescribe Gr(1_σ) := p*σ with the identity identification. Such data are closed under faces and projections, so the relative Lemma S extends the choice. The reading of a constant model is the identity (§4.6), so nat_c(1_σ) is the degenerate cell. ✓

**What is not needed.** The category of Σ-structures need be neither presentable nor complete. Existence of a universal structure is a separate question, asked only of signatures that are of first or last type: H5 for the first, and §4.1's note on first and last structures for the last. Σ_σ is of neither type, and nothing asks it to have a universal structure.

*Corollary 5.1 (the BREP rules) is removed 2026-12-23 (S.5). (lift) and (unit) are P4 and P3, (nat) and (nat-β) are Corollary 5.0.*

## 6. Every dimension, and general Φ: what is used where

| Generality | Where it enters | Handled by |
|---|---|---|
| shape dimension (Λ and 𝔼 factors) | the section induction | Lemma S at every degree; Lemmas 2.1 and 2.3 |
| cell dimension k of a body | Λ on cells, β at cells, (C4) | P3 at k; §5, repair T3 |
| dimension of Δ's operations | the graph lemma | the telescope, with the clause for cell entries (H4) |
| coherence above 2-cells in J-diagrams | DESC and models | strong naturality; the two finite operations for maps (P9) |
| general finite Φ, with arbitrary arrows | legs, β, u, w | graphs (§4.5), transports and their comparisons (§4.7); no functoriality of Φ |
| nested binders | inner BREP, FULL, ind | recursion on terms, at all shapes at once |
| marks | (BREP-mark), (LAM-inv) | pointwise marks |

## 7. (Core_J) for every head

**Statement (§46.3).** For every J, the interpretation in J-diagrams is natural on the core of its parameters, evidence and binder bodies included, compatibly with (E) and (I).

**Theorem 7.1.** (Core_J) holds for every head with a package in §4, BREP with an open body included, in every model where Theorem R holds, **C included**.

*Proof.* A path in the core of the parameters at J is a (J × 𝔼)-point, and a higher path is a (J × 𝔼ⁿ)-point. Theorem R is proved over □ with 𝔼 factors, so ⟦t⟧ is defined at these points, and by (E) it restricts at the two 𝔼-ends to the given values. So ⟦t⟧ at the path is its action along the path, compatibly with all faces and projections.
- *Body.* The body family is indexed over all shapes, which is the induction hypothesis.
- *Evidence.* Evidence is read as (J × 𝔼)-points, matching the comparison e ≈_c e′ (§46.3 step 2).
- *β and the moved Δ.* β moves with the rest, since it is a value at J × 𝔼 × Λ. μΔ moves because P4 is chosen at J × 𝔼.
- *Hypotheses.* Only H6a is used, and it holds in every model. ∎

**Where H6b enters.** Not in (Core_J). It enters where an `inv` cylinder is *read as* a path: in P10 (ind), in conj, and at the variables of type ≡ of a pasting context of the coherence rule (formerly the `inv` entries of a (SLOT-coh) context). So in C these rules hold for `inv` evidence without a tower. By `kernel-soundness.md` §53.2 (unchecked) no other `inv` evidence is left in the kernel. (Core_J) itself has no restriction.

## 8. Where the proof needs more than the earlier sketches stated

1. *Strictification in Lemma S:* Lemma 2.3, plus contractibility of the boundary solution space. No extra assumption.
2. *Readings and graphs* are packages with values in Y_{J×Λ}, and their identifications are part of the solution (T2). Constant data are read as identities by prescription and the relative Lemma S.
3. *General Φ:* legs and transports through graphs (T1). Composites need the models Gr_n over Λⁿ with an identification with m_n*(chain), shapes already in □. A centre chosen as a limit of the boundary is wrong, because the boundary of Λ² is a cycle. Neither Segal shapes nor (F) is needed.
4. *Cell bodies:* the boundary loop is null by contractibility of Map_Mod (T3).
5. *INIT at non-constant parameters:* H5 in 𝒱^J, with the relative Ran of Lemma 1.2 (T7).
6. *FULL and SUB bodies* have row 10's status.
7. *Gl:* H3 and H5 for Gl^J are not covered (T5, owned by "Prove the whole kernel sound").
8. *Nothing failed.*

## 9. Summary of status (revision 4; superseded by S.3 and S.7)

| Item | Status |
|---|---|
| Theorem R, (E), (I), (S), (B), every shape and every k, general Φ | **argued**, relative to H1–H5, H6a and H7 |
| P5's legs and P7's u, w at general Φ (T1) | argued. Second reading done: §4.5 right; §4.7 repaired with Gr_n |
| P10, (CYL-ind) | argued, relative to H6b. Repaired after the second reading (P10a, P10b) |
| (Core_J) | argued in every model where Theorem R holds, C included (T6) |
| FULL/SUB bodies | relative to row 10's (E_FULL)/(E_SUB) |
| Gl | relative to H3 and H5 for Gl^J (T5) |
| Kernel-coverage cases of §4.11 (P11, P12, (SLOT-coh), FULL at a certified scheme) | argued; R1–R3 of `reviews/kernel-soundness-51-52-check-2026-12-22.md` applied (FULL tested over j/J; conj at □_t); the (SLOT-coh) package replaced, `reviews/slot-coh-package-second-reading-2026-12-23.md` with `reviews/slot-coh-package-third-reading-2026-12-23.md` |
| H2(b) | sketched (the ⊠J right adjoint, from the check §1) |

**Owners.**
- H3 and H5 for Gl^J: "Prove the whole kernel sound".
- Updating `kernel-soundness.md` §§14–21, §46.4 and E11: "Prove the whole kernel sound".
