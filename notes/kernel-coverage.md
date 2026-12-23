# Coverage of the kernel on the sheet: soundness, Theorem R and canonicity, rule by rule

*2026-12-23, by "Prove the whole kernel sound" (ledger E11). It is redone from `kernel-soundness.md` S.2 for `spec/kernel-summary.md` after PRs 3389 and 3395 (descent as one rule). Updated for the sheet of PR 3488: (tensor), (nat) by contraction, and inputs beside the carrier in two cases. Updated again for PRs 3626, 3632 and 3634 (S122 to S124): the table of places, Core by X ⊗ I, (arrow), and Fib(X) by a cocartesian arrow. One row per rule on the sheet, and the derived rules in one row. The table for the kernel with marks is archived as `archive/kernel-coverage-with-marks-2026-12-22.md`, and older notes that cite "kernel-coverage" rows mean that file. This file is a map of where each proof is and who read it. It adds no proof.*

**The model.**
- **Soundness** is stated in the inductive model C (Loubaton's (∞,ω)-categories, with the Gray tensor). Strictness of substitution comes from the strict-substitution model (Theorem L, `kernel-soundness.md` §0).
- The coinductive model D is a second model, for the rules that S.2 marks D, with descent by §61.3.
- **Canonicity** is in the gluing Gl = C ↓ G over the inductive C, because K1 needs finite depth (`canonicity-new-kernel-assembled.md` §0.4).
- **Theorem R** is the relative form in 𝒱^J and Gl^J.
- So the reference model is **C**. D is used only where a rule is about coinductive objects. The choice is the one S.1 and the canonicity note already make, and here it is written in one place.

**Columns.**
- `KS` is `kernel-soundness.md`, `TR` is `theorem-r-proof.md`, `CN` is `canonicity-new-kernel-assembled.md`, and `rv/` is `reviews/`.
- *Read* is the reading state of the soundness argument. The Theorem R and canonicity columns carry their own state.

| Sheet | Rule | Soundness in C | Theorem R | Canonicity in Gl | Read |
|---|---|---|---|---|---|
| §1 | structural rules, substitution, (op) | interpretation by induction on derivations; substitution lemma | §5: data are values | R1 | yes |
| §2 | (coh′), globular, without ≡-cells | BFM; Campion's Gray tensor on Steiner shapes; `pseudo-vs-gray.md` Thm 2 | P1 | R1, O §3 | yes |
| §4 | (coh′) with ≡-cells, contracted; (coh-β) | Lemmas V and W | the complex of Δ; comp of P10 | O §3, step 3; T1 (`coh-beta-span-translation.md`) | yes, two readers. TR's planar Δ read (H-3) |
| §4 | (eqv), (eqv°), two inverses; entry forms (i)–(iii) | completeness of C; HoTT Thm 4.3.2; monicity of d_C | proposition, pointwise | K Lemma 2 | yes |
| §10 | opaque definitions | their bodies | their bodies | their bodies | — |
| §6 | first structures, by the table of places (S122): entries end in a carrier; carriers over an object, with entries over terms w | limits on carriers (the comparison theorem's limit row); accessibility gives an initial object. The base t is computed from the w's | P4, H5 by the relative Ran | §§9.1, 10 | yes (`rv/first-and-last-comparison-check-2026-12-23`; the base: `rv/signature-places-check-2026-12-23` §4) |
| §6 | last structures, by the table of places (S122): entries start from X or X.N with fixed objects beside, targets open; no `grpd_k` clause | colimits on carriers. X.N is N ↓ X or X ↓ N along any map (S126), with r in either gap (S125-G; the first gap in all four columns by Theorem M of `KS` S.6). It is ≃ (N ↓ P) ×_P X, so all four columns follow from the former row for N ×_P X at the free fibration N ↓ P → P (`extension-by-comma.md` §2; `rv/extension-by-comma-check-2026-12-23` §1): N ×_P – by Loubaton Thm 3.2.3.15, steps (a), (b). `trunc n` refused in every form, by closure under colimits | P4 with the last-structure lemma; P3 at cells | §§9.1, 10.4, 12 (no K2) | yes (PR 3243; `rv/signature-places-check-2026-12-23` §2). TR lemma read (H-2) |
| §6 | (nat), (nat-β) by contraction (PR 3488) | Yoneda in σ/Str_Δ (`rv/morphisms-by-contraction-soundness-2026-12-23`) | `contraction-nat-metatheory.md` §2 | same note §4: Yoneda in Gl, syntactic part by determination (`rv/contraction-nat-metatheory-check-2026-12-23`, K-1 to K-3) | yes
| §6 | (unit), (unit-β) by contraction (S117) | M(τ) contractible in C and D (`contraction-unit-metatheory.md` §1) | same note §2: P10 over M_{J′}(τ) | same note §4; M_Gl contractible by U-3 | yes (`rv/contraction-unit-metatheory-check-2026-12-23`) |
| §6 | (arrow) (S123): a j-cell with the input I is a cylinder, j ≥ 0; with the residuals on lists. (tensor) and (shape) at disks are derived | (shape) at Dʲ with (tensor) at (Dʲ, D¹): Steiner 2004; Campion. (shape) and (tensor) give (arrow) (`conjectures/answered/free-arrow-proof-2026-12-23.md` §5) | that of (tensor), `shape-form-metatheory.md` §2; the residual case §4.12 (a) | CN §17.3 at (j, 1), read as `shape-form-metatheory.md` §4; residuals §9.2 | yes (`rv/free-arrow-check-2026-12-23`; `rv/shape-form-metatheory-check-2026-12-23`). The residual case in TR: argued |
| §8 | Core(Y) by X ⊗ I → X × I (S122), and \|W\| | instances of the last and first rows; that it is the groupoid core is (core-grpd), derived from (effective) at → | the last row; pointwise by P8′, since it is the old Core in 𝒱^J | the last-structure argument, §§9.1, 10.4, 12; the old §16 for the old form | soundness yes (`rv/signature-places-check-2026-12-23` §1). TR and CN for the new form: written out in `KS` S.5, **unread** |
| §§6, 8 | (arrow), the one condition, carriers over B, Core (S122, S123) | Theorem S at (Dʲ, D¹); algebras and coalgebras | `s122-s123-metatheory.md` §§1–4 | same note: (arrow) in Gl a pullback of three restrictions; Core componentwise by K1 | argued, read (`reviews/s122-s123-metatheory-check-2026-12-23.md`) |
| §8 | Img with d, d′; (full), (img), (gen) | the (L, R)-factorisation; Loubaton's eso + fully faithful | P4, P8′ | §11.5 | yes, two readers |
| §8 | Q, Cube, (cubes) (S131): equivalent to (cells), derived now (`cubes-in-place-of-disks.md` §§3, 4, argued, unread). The columns are those of (cells), with Q for D | Θ-presheaves detect equivalences (Loubaton arXiv:2307.11931), and each globe is a retract of a cube (note Prop. 5), so cubes detect them. *Independent:* in 𝒩 (`cells-and-ghost-disks.md` §2.7) the cubes have the least marks, since least marks are closed under ⊗, so Cube(f) is invertible for f : I → I^t, which is not (`KS` S.4, S131 row) | P8′ (PR 3115), read (H-4) | §§13, 13.1 | yes, two readers (`rv/cells-soundness-and-q0-prime-check-2026-12-23`) |
| §7 | Fib(X) by a cocartesian arrow (S124): j is Inv(χ(ℓ)); maps of fibrations | equivalent to the ℓ-form (`fib-by-a-cocartesian-arrow.md`), so Gepner–Heine cocartesian fibrations; `cells-and-fib-soundness.md` §4 Thm 2 | §4.9′ (a), with χ(ℓ) pointwise as P was | §62.2 row Fib; Row 2 | the equivalence: **read once** (`rv/fib-by-a-cocartesian-arrow-check-2026-12-23`). TR for χ(ℓ): written out in `KS` S.5, **unread** |
| §7 | **(effective)**, cocartesian, at ≡ and →, G_T(h) a plain pushout; at either side w (S125-G), w = ▷ in all four columns by Theorem M of `KS` S.6 | `descent-single-rule-soundness.md` §1, Prop. E with straightening (Loubaton Thm 4.1.4.2; Prop. 4.1.3.28, Cor. 4.1.3.30); D by §61.3 | same note §2 | same note §4 (replaces CN §15) | yes (`reviews/descent-single-rule-soundness-check-2026-12-23.md`) |
| §5 | planar trees in (coh′), composition of multimaps | Steiner, Campion; *Higher Algebra* §2.1; (higher) | P11, P2 | §9.2 | yes; (higher) once (PR 3215) |
| §6 | (prod) at every n, (A1), (C1′) | Campion at n = 0, 2; induction (PR 3243) | §4.12 (b), read (PR 3251) | R9a | yes |
| §§6, 9 | trunc n, grpd_k (in first signatures only) | data, no rule | — | — | — |
| §11 | derived: (tensor), (shape), (lift→), arrows into a limit (S123); (core-grpd), (k-core) (S122); (ext), entries from N ×_P X for a fibration (S126, `extension-by-comma.md` §2, read); (lift) and (unit) at k-cells of cones, structures in multimaps, the old nat cells and h_u (determination) | their bodies | their bodies | their bodies | the derivations: `arrows-into-limits-as-shapes.md` §3, `free-arrow-proof` (read), `signature-places.md` §3 (read), `k-core-by-classifier.md` (read twice; P-1 to P-3 of the second reading), `morphisms-by-contraction.md` §§3, 7 |
| §11 | derived: (universal), (glue-tr), (C2), the cartesian rule, (DESC), (DESC-maps), Prop. B, (arr) | their bodies | their bodies (`descent-forms-translation.md`, read) | their bodies; CN §15 is a check of (DESC-maps) | the derivations: read (sheet §11) |
| — | the total dual D | S.3: (A ⊗ B)° ≅ A° ⊗ B°; the image of (effective) is a derived term | — | — | yes (PR 3160; the derived-term clause: `reviews/descent-single-rule-soundness-check-2026-12-23.md`) |
| — | T5: H3 and H5 for Gl^J (conservativity) | `KS` §62 | — | — | yes (PR 3206; the (effective) row: `reviews/descent-single-rule-soundness-check-2026-12-23.md`) |

## What still needs a reader

| Item | Owner |
|---|---|
| TR write-ins H-1 to H-4 (`rv/theorem-r-remaining-rows-check-2026-12-23`) | "Review the conservativity reduction proof" |
| Core by X ⊗ I (S122) in Theorem R and canonicity, written out in `KS` S.5 | a reader: "Review the conservativity reduction proof" |
| Fib(X) by a cocartesian arrow (S124): a second reading of the equivalence, and the TR line of `KS` S.5 that χ(ℓ) is pointwise | a second reader |
| `s122-s123-metatheory.md` §5, items 1–3: the reduction of (arrow) to (Dʲ, D¹) and its Gl row (the main item); Theorem R for first structures with the weak H4′(b); K1 under the new Core. KS S.5 and these are two write-ups of overlapping rows | a reader, as that note asks |
| The residual case of inputs beside the carrier in TR (§4.12 (a)) | "Review the conservativity reduction proof" |
| Total dual D on the S122–S124 changes (KS S.3, argued) | a reader |
| Lifting an invertible θ given by inverse data, in (higher) | **read 2026-12-23** (`reviews/invertible-lift-check-2026-12-23.md`): holds. Two lines are to be added to `higher-from-lemma-u.md` §2.1 by "Encode BREP β on cells and telescopes": H-1, the gluing via A\ᵐ– and R-cot⁺; H-2, Inv by (eqv). There is a shorter route, H-3 |
