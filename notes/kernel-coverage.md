# Coverage of the kernel on the sheet: soundness, Theorem R and canonicity, rule by rule

*2026-12-23, by "Prove the whole kernel sound" (ledger E11). It is redone from `kernel-soundness.md` S.2 for `spec/kernel-summary.md` after PRs 3389 and 3395 (descent as one rule). Updated for the sheet of PR 3488: (tensor), (nat) by contraction, and inputs beside the carrier in two cases. One row per rule on the sheet, and the derived rules in one row. The table for the kernel with marks is archived as `archive/kernel-coverage-with-marks-2026-12-22.md`, and older notes that cite "kernel-coverage" rows mean that file. This file is a map of where each proof is and who read it. It adds no proof.*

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
| §5 | opaque definitions | their bodies | their bodies | their bodies | — |
| §6 | first structures: (form), (lift), (unit) | inserters and equifiers; accessibility gives an initial object | P4, H5 by the relative Ran | §§9.1, 10 | yes |
| §6 | last structures, sources X and N ×_P X, grpd_k on the carrier | colimits on carriers; N ×_P – by Loubaton Thm 3.2.3.15, steps (a), (b) | P4 with the last-structure lemma; P3 at cells | §§9.1, 10.4, 12 (no K2) | yes (PR 3243). TR lemma read (H-2) |
| §6 | (nat), (nat-β) by contraction (PR 3488) | Yoneda in σ/Str_Δ (`rv/morphisms-by-contraction-soundness-2026-12-23`) | `contraction-nat-metatheory.md` §2 | same note §4: Yoneda in Gl, syntactic part by determination (`rv/contraction-nat-metatheory-check-2026-12-23`, K-1 to K-3) | yes
| §6 | (unit), (unit-β) by contraction (S117) | M(τ) contractible in C and D (`contraction-unit-metatheory.md` §1) | same note §2: P10 over M_{J′}(τ) | same note §4; M_Gl contractible by U-3 | yes (`rv/contraction-unit-metatheory-check-2026-12-23`) |
| §6 | (unit), (unit-β) by contraction (S117) | a family over the contractible space of morphisms | `contraction-unit-metatheory.md` §2 | same note §4: transport in Gl along [τ] ⇝ h, syntactic part by determination; the algorithm's evaluation is a pointer | argued, unread |
| §6 | (arrow), the one condition, carriers over B, Core (S122, S123) | Theorem S at (Dʲ, D¹); algebras and coalgebras | `s122-s123-metatheory.md` §§1–4 | same note: (arrow) in Gl a pullback of three restrictions; Core componentwise by K1 | argued, unread |
| §8 | (tensor) for pasting contexts (PR 3488) | Steiner 2004; Campion | `shape-form-metatheory.md` §2 | CN §17.3 for (k, j), read as `shape-form-metatheory.md` §4 | yes (`rv/shape-form-metatheory-check-2026-12-23`)
| §6 | inputs beside the carrier: disks in a gap, and cones of operations on a list (PR 3488) | one currying each; general structures in multimaps derived (`morphisms-by-contraction.md` §7) | §4.12 (a) | §9.2 | argued
| §6 | \|W\|, Core(Y) as the last groupoid | groupoids reflective and coreflective | P4, P8′ | §16 | yes |
| §6 | Img with d, d′; (full), (img), (gen) | the (L, R)-factorisation; Loubaton's eso + fully faithful | P4, P8′ | §11.5 | yes, two readers |
| §6 | D, Cell, (cells) | Θ-presheaves detect equivalences (Loubaton arXiv:2307.11931) | P8′ (PR 3115), read (H-4) | §§13, 13.1 | yes, two readers (`rv/cells-soundness-and-q0-prime-check-2026-12-23`) |
| §7 | Fib(X), ℓ-form; maps of fibrations | Gepner–Heine cocartesian fibrations; `cells-and-fib-soundness.md` §4 Thm 2 | §4.9′ (a) | §62.2 row Fib; Row 2 | yes (PR 3306) |
| §7 | **(effective)**, cocartesian, at ≡ and →, G_T(h) a plain pushout | `descent-single-rule-soundness.md` §1, Prop. E with straightening (Loubaton Thm 4.1.4.2; Prop. 4.1.3.28, Cor. 4.1.3.30); D by §61.3 | same note §2 | same note §4 (replaces CN §15) | yes (`reviews/descent-single-rule-soundness-check-2026-12-23.md`) |
| §8 | planar trees in (coh′), composition of multimaps | Steiner, Campion; *Higher Algebra* §2.1; (higher) | P11, P2 | §9.2 | yes; (higher) once (PR 3215) |
| §8 | (prod) at every n, (A1), (C1′) | Campion at n = 0, 2; induction (PR 3243) | §4.12 (b), read (PR 3251) | R9a | yes |
| §9 | trunc n, grpd_k | data, no rule | — | — | — |
| §11 | derived: arrows into a limit, (lift) and (unit) at k-cells of cones, structures in multimaps, the old nat cells and h_u (determination) | their bodies | their bodies | their bodies | the derivations: `arrows-into-limits-as-shapes.md` §3, `morphisms-by-contraction.md` §§3, 7 |
| §11 | derived: (universal), (glue-tr), (C2), the cartesian rule, (DESC), (DESC-maps), Prop. B, (arr) | their bodies | their bodies (`descent-forms-translation.md`, read) | their bodies; CN §15 is a check of (DESC-maps) | the derivations: read (sheet §11) |
| — | the total dual D | S.3: (A ⊗ B)° ≅ A° ⊗ B°; the image of (effective) is a derived term | — | — | yes (PR 3160; the derived-term clause: `reviews/descent-single-rule-soundness-check-2026-12-23.md`) |
| — | T5: H3 and H5 for Gl^J (conservativity) | `KS` §62 | — | — | yes (PR 3206; the (effective) row: `reviews/descent-single-rule-soundness-check-2026-12-23.md`) |

## What still needs a reader

| Item | Owner |
|---|---|
| TR write-ins H-1 to H-4 (`rv/theorem-r-remaining-rows-check-2026-12-23`) | "Review the conservativity reduction proof" |
| Lifting an invertible θ given by inverse data, in (higher) | **read 2026-12-23** (`reviews/invertible-lift-check-2026-12-23.md`): holds. Two lines are to be added to `higher-from-lemma-u.md` §2.1 by "Encode BREP β on cells and telescopes": H-1, the gluing via A\ᵐ– and R-cot⁺; H-2, Inv by (eqv). There is a shorter route, H-3 |
