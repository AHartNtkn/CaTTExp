# Whole-kernel soundness (ledger E11; C5⁺)

*Thread "Re-derive DJ and its consequences over L", 2026-12-22. It owns E11 (whole-kernel soundness), the DESC and INIT row, and C5⁺ (spec §8.5). Starting point: `limits-free-soundness.md` §3 (the existence table) and §§10.1, 12.3 (Proposition C′).*

## The statement, for the kernel as it now stands (2026-12-23) [argument level; supersedes §0 and the table of §60 for the current rules]

*By "Prove the whole kernel sound", at the coordinator's request. This section is the statement. §§0–61 below are the working record, kept because other notes cite them by number. A row of the record whose rule is gone is not part of the statement. The gone rules are BREP's binder, INIT as a separate rule, refl/ind/path, the witnesses, FULL, (G-abs), (GLB), (EQ-pt), (INV-pt), (SLOT-coh), (CEN), marks and their schemes, (FIB-tr), (LOC-fib), DESC₀ and DESC_k, and since S122 to S124 the `grpd_k` clause on last carriers, the displayed base t of a first signature, (tensor) as an assumption, the disk case of inputs beside the carrier, and the ℓ-form's Inv(P) as the definition.*

### S.1 The kernel and the model

**Kernel.** `spec/kernel-summary.md` §§1–10 as of 2026-12-28, with nine assumptions:

| | Assumption | Rows of S.2 |
|---|---|---|
| 1 | (coh), side condition "exactly one cell" | (coh); (coh′) over globular contexts; contexts with ≡-cells; planar trees (operation, coherence, objects) |
| 2, 3 | (con), (con-β) | at (≡); (unit), (unit-β) for (lift); (nat), (nat-β) for (mor) |
| 4 | (eqv) | (eqv), (eqv°) |
| 5 | first structures | first; over ⋆; full over a base; (arrow) |
| 6 | last structures | last; residuals on lists |
| 7 | (prod) at no factors and at two | (prod) |
| 8 | (img) | Img, (img) |
| 9 | (fill) | (fill) |

Everything else is a definition or is derived (sheet §11), descent included. The rows for derived rules are kept, marked *derived*, as direct checks. *History: until 2026-12-28 this section was for the sheet after PRs 3201 to 3634, with eleven assumptions, and with descent, as (effective), one of them.*

**Model C.** Loubaton's inductive (∞,ω)-categories (arXiv:2307.11931). The reading is as follows:
- an object is an (∞,ω)-category and a map is a functor;
- a cell between maps is a lax transformation, a map out of – ⊗ ⟦Dᵏ⟧ with the Gray tensor on the side the sheet gives;
- t ≡ u is an invertible cell.

**Facts about C that are used throughout.**
- C is presentable (with Goldthorpe, arXiv:2307.00442) and cartesian closed.
- C is Gray-biclosed, with the strict tensor on Steiner shapes (Campion, arXiv:2311.00205), and its unit is the point. That the tensor passes from flagged categories to C, and from C to D and to Cat_n, is his Corollary 3.15. His proof goes through Theorem 3.14, which is false as stated; the corollary is proved in `gray-tensor-and-localisations.md` §4, and the case of D as Ozornova–Rovelli–Walde define it in its §5 (both read).
- C is complete, and invertibility is decided at a finite level.
- Straightening holds (Loubaton arXiv:2406.05425 Thm 4.1.4.2; Gepner–Heine arXiv:2608.02592).
- The total dual D is a monoidal automorphism (S.3).

**Gaps (2026-12-23, after S127).** Every cell between multimaps is interpreted with its gap, and no step below identifies two gaps. This is the convention that every row uses; where a row says "the Gray tensor", it means this word in this order.
- *Cells.* A k-cell between multimaps (X₁, …, Xₙ ▸ Y) in gap g, 0 ≤ g ≤ n, is a map X₁ ⊗ … ⊗ X_g ⊗ ⟦Dᵏ⟧ ⊗ X_{g+1} ⊗ … ⊗ Xₙ → Y with the given boundary. The gap is part of the type. Cells in different gaps live in different objects, and ⊗ is not symmetric, so these objects are not equivalent in general. *Example:* for one input X, a cell in gap 1 is a lax transformation (X ⊗ ⟦D¹⟧), and one in gap 0 an oplax one (⟦D¹⟧ ⊗ X).
- *Words.* A tree's input word w(T) (sheet §5) is interpreted as the tensor of its letters **in the order of the word**, each shape ⟦Θ_v⟧ at its gap. The boundary of τ_T is that of the total cell of Θ₁ ⊗ … ⊗ Θ_m in this order (Campion's strict tensor on Steiner shapes).
- *Interchange.* For cells α at gap i and β at gap j with i < j, the interchange cell is the generating 2-cell of ⟦Dᵃ⟧ ⊗ ⟦Dᵇ⟧ with the factor at gap i first. Its type is read off from i < j, as the sheet's §2 says for the two gaps of an object. The reverse type has no interpretation: ⟦D¹⟧ ⊗ ⟦D¹⟧ is gaunt and has no 2-cell in the other direction. So a kernel in which cells forget their gaps types a square that C does not have. This is the defect S127 found in the Rocq table; the sheet and these rows record the gap.
- *Where it is used:* the rows for (coh′) and planar trees (the word), (eqv) (the naturality cells of t at gap g along a cell at gap l are interchange cells, ordered by l and g), (arrow) (the total cell c[i] of c and i, in the order of their gaps), the cell entries of (ext) (u and r stand in neighbouring gaps, u's first: the square of ⟦D¹⟧ ⊗ ⟦Dʲ⟧), and S.6 (M sends gap g of n inputs to gap n − g).

> **Theorem S.** Every rule of the kernel has an interpretation in C under which it is sound, strictly compatible with substitution. In particular the kernel is consistent: there is no closed map ⊤ → ∅, for ∅ := μ(X).

Strictness of substitution is by the strict-substitution model of §0 (Theorem L), read at a presentation of **C**. (Theorem K in the working record, §0 below, names the coinductive model in this place. Theorem L holds for any algebraically fibrant object, so nothing changes but the name. C is the model of record, and D is the second one.) The presentation is the corrected one of `diagram-models.md` §1, where the diagram models of Theorem R are also built. The proof below for (nat) uses them. The same holds in the coinductive model D, for the rules marked D below. Canonicity is a separate theorem in the gluing Gl (`canonicity-new-kernel-assembled.md` §§1–11). Its inputs are K1, S105 (f), the gluing over C, and (B2), and it is read in `reviews/canonicity-first-last-structures-check-2026-12-23.md`.

### S.2 Each rule, with its citation or proof

| Sheet | Rule | Published | Ours, and its readers |
|---|---|---|---|
| §1 | structural rules, (op) | interpretation of a dependent theory in a category with families, by induction on derivations | the substitution lemma, as for CaTT (Benjamin–Finster–Mimram) |
| §2, §4 | (coh′) over globular contexts without ≡-cells | BFM: CaTT is sound in weak ω-categories. Pasting diagrams are gaunt objects of C, free on Θ (Loubaton). Directed side condition: Campion's Gray tensor on strongly loop-free Steiner complexes | `pseudo-vs-gray.md` Thm 2; Lemma P_𝒞 (§10.14). Read |
| §4 | (coh′) over contexts with ≡-cells, contracted | based path spaces are contractible, and families are invariant under paths | Lemmas V and W. **Two readers** |
| §§2, 4, 5 | **(coh)** as on the sheet (S149): there is a term iff 𝔉(Δ₀) has exactly one cell of the type | the free oriented category on a pasting context is 𝔉(Δ), with discrete spaces of cells (Campion's strict tensor on Steiner shapes) | that one cell is sent to C by the diagram. It need not be total or use every variable (`three-simplifications.md` §1.2). No new type is inhabited (Prop. 1 there), so the rows for (coh′) without other formers give the same. Read (`reviews/three-simplifications-check-2026-12-28.md`) |
| §4 | **(con), (con-β) at (≡)** (S149) | based path spaces are contractible | y with c : u ≡ y is a point of a based path space, since C is complete (Fact 1 of `kernel-without-marks-soundness.md`). A family over it has a section with value p at (u, refl_u) (`three-simplifications.md` §5). Read (same review). The general form of (coh′), and (coh-β), are *derived* from it |
| §4 | *derived:* (coh-β) | the same | **two readers** |
| §4 | (eqv), (eqv°), two inverses | completeness of C. Bi-invertibility is a proposition (HoTT book Thm 4.3.2) | S3 of the s6 check. Read *Gap:* t stands in a named gap g, and its naturality cells along cells at gap l are the interchange cells of the order of l and g (S.1, Gaps). |
| §4 | entry forms (i)–(iii) | (i), (ii): propositions. (iii): a monic has at most one section | the monicity of d_C (`collage-rule.md` §5, Prop. 3) and of δ_n. Read |
| §10 | opaque definitions | none needed: interpreted by their body, and no rule reads it | — |
| §6 | (form), (lift), (unit): **first**, by the table of places (S122, PR 3626): every entry ends in a carrier; a target that is a limit is notation for its legs; a carrier may be declared over an object B, with its entries over terms w | structures have limits computed on carriers (the limit row of the comparison theorem), and the category is accessible (inserters and equifiers of accessible functors: Adámek–Rosický 2.72, HTT 5.4.6.6). Accessible and complete gives an initial object (Nguyen–Raptis–Schrade arXiv:1803.01664 Prop. 2.3.2; `accessible-with-limits.md`) | The class is a subset of the former `lim` class, by transposition, so INIT's row (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2) applies unchanged. The stated reason, the comparison theorem (`conjectures/answered/first-and-last-proofs-2026-12-23.md`), is read (`reviews/first-and-last-comparison-check-2026-12-23.md` §1). **Carriers over an object** replace the displayed base t: t is computed from the terms w and is terminal, so structures over the w's are the structures over t (`signature-places.md` §2; read in `reviews/signature-places-check-2026-12-23.md` §4, with B-1, the definition of w_u, now on the sheet). The false case (X, z : ⊤ → X, p : X → A) stays refused. Read |
| §6 | (form), (lift), (unit): **last**, by the table of places (S122): *[2026-12-28: with ⋆ as middle the cell r is an arrow, and that case was always covered. Cone cells of dimension ≥ 2 in ⋆ with lax values were not inconsistent, but "read ⋆ as V" did not cover them. The repair of PR 4263 restricts their ends, and then the row holds (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* every entry starts from one carrier X or X.N, with fixed objects beside it, and its target is open. There is no exception for `grpd_k` | linear sources preserve colimits, so structures have colimits computed on carriers, for every covariant target. The sources are now X and X.N, where X.N is N ↓ X or X ↓ N along any map n : N → P (S126, PR 3679). N ↓ X ≃ (N ↓ P) ×_P X, so it is pullback along the free cocartesian fibration cod : N ↓ P → P, whose data are fixed terms; X ↓ N likewise with dom (`extension-by-comma.md` §1, read: `reviews/initial-functors-and-quillen-check-2026-12-23.md` §3). So the argument for N ×_P X below is used at that fibration only. With r in the first gap (S125-G) it is the mirror, by S.6. For N ×_P X this is pullback along a fibration N → P, which preserves colimits: Loubaton arXiv:2406.05425 Thm 3.2.3.15, read at citation level (PR 3243), with two steps. (a) The theorem is about marked slices; pass to unmarked ones by (–)♭ and U, which has both adjoints. (b) Mark N by its cocartesian cells. Then it is left cartesian over P♯ and classified trivially (Loubaton Cor. 3.2.2.26, against Gepner–Heine Prop. 3.2.12), in the direction X ⊗ {0}, with the parameter on the left. At v = −, use the total dual, or Loubaton Prop. 3.2.5.9 for the right-handed case. For N → ⊤ it is cartesian closure. *Since S122 there is no `grpd_k` clause on the carrier.* Every property that a last signature states is closed under colimits computed on carriers, so `trunc n` is refused in every form, and every "φ invertible" entry that the table admits is sound (`reviews/signature-places-check-2026-12-23.md` §§2.2–2.3). The category is accessible, as for *first*. Accessible and cocomplete gives a terminal object | `reviews/section-6-and-last-structures-check-2026-12-23.md` §4, one lemma for both directions, nested structures included. The same argument in the gluing: `canonicity-new-kernel-assembled.md` §§10.4, 10.6. **Read twice** (second reading: `reviews/accessibility-lemma-second-reading-2026-12-23.md`). (The tower ⊤ ← F⊤ ← … is not used: its limit need not be preserved by a nested first structure) (unit): see its own row. |
| §6 | first structures **over ⋆** (S139), a carrier X with a family El, values fixed. *[2026-12-28: until the repair of PR 4263 this row did not cover directed entries of dimension ≥ 2, whose values made the sheet inconsistent; with the repair it holds (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* *[2026-12-28, S157: the second form U(Ψ) → Core(Z) is fixed only if Ψ is a signature in the objects over Core(Z), as the sheet now says (PR 4299). The proofs used that condition, and the old text did not state it (`reviews/core-base-fibrewise-soundness-reading-2026-12-28.md`).]* Descent, as (lift) into ⋆, and universes are instances | the classifier V of the small families is an object of C, by straightening: Loubaton arXiv:2406.05425 Thm 4.1.4.2, Prop. 4.1.3.28, Cor. 4.1.3.30. So the published input that the row (effective) had is now used here | the first structure with base V is first among all structures, of any size: for (Y, F), the part Y′ of the y with small F_y is closed under the entries, and every morphism from X lands in it (`structures-over-the-sort.md` §4). Read (`reviews/structures-over-the-sort-check-2026-12-27.md`; existence and strength: `reviews/structures-over-the-sort-strength-reading-2026-12-27.md`, E-1, E-2). *Metatheory:* a small part of ⋆ closed under the values. ZFC gives it for most lists. `fun` with `sum` needs an inaccessible cardinal, and each nesting one step more (there, §§2, 3). Objects over Γ that vary along J: `structures-over-the-sort-canonicity.md` §3, read |
| §8 | **full over B**, for B an object or ⋆: entries d over g and e over κ; so Img, and universes | none beyond the rows of first structures | d, e with their cells are half adjoint inverse data for [⟦D¹⟧, X] → X ↓ X, so they are a property: "the arrows of X are those of B" (`structures-over-a-base.md` §2). For B = ⋆ the arrows of V are the maps between fibres. Read (`reviews/structures-over-a-base-check-2026-12-28.md` §1, `reviews/full-over-a-base-entry-e-check-2026-12-28.md`) |
| §§4, 6 | **(con) at (mor)**, that is (nat), (nat-β) in the contraction form (sheet after PR 3488): p : C[σ, 1_σ] ⟹ p⟨h⟩ : C, with sources over Γ and a covariant target; morphisms with h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e | the Yoneda lemma in the coslice σ/Str_Δ, where 1_σ is initial. The type is a left fibration because the sources are fixed, the target is covariant, and the nat cells of the ends are ≡ | `reviews/morphisms-by-contraction-soundness-2026-12-23.md` (PR 3469), with counterexamples for lax morphisms and for a residual by a carrier; `contraction-nat-metatheory.md` §§1–2, read (`reviews/contraction-nat-metatheory-check-2026-12-23.md`). *The old row (identity naturality cells; morphisms as structures in C^{[1]}) is history.* **Covariance test** (S122): C is a last entry without its carrier. Its sources are over Γ, and at every depth a carrier of Δ stands only in an open place: in the sources of a first Δ′ or the targets of a last Δ′. There is no base any more. Step 2 of the proof needs exactly that the accepted T is a functor on strong morphisms, which is the "act" pass of the comparison theorem (`reviews/first-and-last-comparison-check-2026-12-23.md` §1.2). B\A, (B\A)\A and μ(Y; B\Y ▸ Y) have B in a fixed place, so they are refused. *The four-case polarity table of PR 3507 is history.*  *[2026-12-28, S157: the clause for a cell ≡ between terms of ⋆ is sound for the text of PR 4299. Under the old text, the example of `structures-over-a-base.md` §4a gives ⊤ ≡ Core(⊤ ⊔ ⊤) (`reviews/core-base-fibrewise-soundness-reading-2026-12-28.md`).]* |
| §§4, 6 | **(con) at (lift)**, that is (unit), (unit-β) in the contraction form (sheet §6, S117): p : C[[τ]] ⟹ p⦃h⦄ : C for the generic morphism h between υ and τ, any C, also with inputs beside the carrier | the space M(τ) of strong morphisms is contractible (υ initial or terminal), and a family of any variance over a contractible base has a section with a given value at [τ], unique up to a contractible choice | `contraction-unit-metatheory.md` §§1–4, read (`reviews/contraction-unit-metatheory-check-2026-12-23.md`, U-1 to U-3) |
| §6 | (arrow) (S123, PR 3632): a j-cell between multimaps with the input I is a cylinder [p, q, r], j ≥ 0; with the residuals on lists, the two cases of inputs beside the carrier | (arrow) at j is (shape) at Dʲ together with (tensor) at (Dʲ, D¹). The Gray tensor of Steiner complexes with strongly loop-free bases is free on the pairs of atoms (Steiner 2004). C's tensor is Campion's strict one on Steiner shapes (arXiv:2311.00205); the case n ≥ 3 is by associativity | (shape) and (tensor) give (arrow) with its comparison (`conjectures/answered/free-arrow-proof-2026-12-23.md` §5), read (`reviews/free-arrow-check-2026-12-23.md`); no case j ≥ 1 is redundant (§4 there). So the rows of (tensor) are the rows of (arrow): `shape-form-metatheory.md` (read, P-1 to P-3), for disks (k, j). Pasting contexts in general: the same citation, since a pasting context is a Steiner shape. *The old row (`cells-and-fib-soundness.md` §§1–2) is history; its §1 is now a derivation.* *Read (`reviews/tensor-and-inputs-rows-check-2026-12-23.md`, PR 3509), with these write-ins.* **T-a, n factors:** Steiner's product theorem is binary. The n-fold atom basis is the iterated binary one, (Θ₁ ⊗ … ⊗ Θₙ₋₁) ⊗ Θₙ, and its atoms are the n-tuples of atoms. So the case n is the case 2 applied n − 1 times, and associativity (strict on Steiner shapes, Campion) is used only to identify the bracketings. **T-b, a displayed Ξ cannot be wrong:** Ξ has exactly one entry e_a⃗ for each tuple, and the condition that the cells [a₁ ⊗ … ⊗ aₙ] form a structure of Ξ is checked by SC in 𝔉, whose homs are Gray tensors of the shapes. So each entry's boundary in Ξ has the value of the Steiner boundary of a⃗, up to ≡. Then ⟦Ξ⟧ is equivalent to the free object on the Steiner polygraph, and a user-written Ξ that passes the check is that polygraph up to ≡. One that does not pass is refused. **T-d, the gluing comparison for n factors:** canonicity §17.3 uses Lemma L's m : G X ⊗ G Y → G(X ⊗ Y). For n factors, m_n : G X₁ ⊗ … ⊗ G Xₙ → G(X₁ ⊗ … ⊗ Xₙ) is the iterate m ∘ (m_{n−1} ⊗ 1). On labelled tuples it is (x₁ ⊗ … ⊗ xₙ) ∘ c_{P⃗}, because c is associative on Steiner shapes. Condition (a) of `canonicity-algorithm.md` §7.6 is then needed for the n-ary universal multimap. T-c is for the sheet. *(tensor), (shape) at disks and arrows into a limit are now derived (§11). The residual case: a cone of operations on a list is one on W₁ ⊗ … ⊗ Wₙ, since its linear source is X; one currying (read, PR 3509).* *Gap:* c is in the gap before I, so c[i] is the total cell of ⟦Dʲ⟧ ⊗ ⟦D¹⟧ in this order; the other side of I is the sheet's reduction (§6, *The other side of I*), not a symmetry (S.1, Gaps). |
| §§6, 8 (S122, S123) | (arrow) as a rule; one condition on signatures; carriers over an object; Core as a last structure with can invertible | (arrow): Theorem S at (Dʲ, D¹) after currying into the residual. First: algebras of any covariant S, limits created. Last: colimit-preserving sources. Over B: the slice. Core: (core-grpd) | `s122-s123-metatheory.md` §§1–4, read (`reviews/s122-s123-metatheory-check-2026-12-23.md`), M-1 to M-3 written in |
| §6 | limits, cotensors, commas, residuals, ⊗ as μ, colimits | completeness, cocompleteness, cartesian closure, Gray-biclosure | — |
| §8 | Core(Y) := ∀(X; ι; k, k′ : X × I → X ⊗ I; k ; can ≡ 1, can ; k′ ≡ 1) and \|W\| (S122) | instances of the last and first rows: Core's sources are X, X × I = X.N with N = I over ⊤, and (X, I); \|W\|'s entries end in X. In C, ∞-groupoids are reflective and coreflective | That this Core is the groupoid core is (core-grpd), derived from (effective) at → (`signature-places.md` §3; read in `reviews/signature-places-check-2026-12-23.md` §1, T-1 to T-5). The k-cores for k ≥ 2 are the derived (k-core) (`k-core-by-classifier.md`, **read twice**: `reviews/k-core-by-classifier-check-2026-12-23.md`, `reviews/k-core-by-classifier-second-reading-2026-12-23.md` with P-1 to P-3). *The old input, closure of groupoids under colimits (`reviews/core-as-last-groupoid-soundness-2026-12-23.md`), is now a consequence and not an assumption.* |
| §8 | Img(g), full over L (until 2026-12-28 stated with d, d′, two one-sided inverses; the data are equivalent) | the full image is the (L, R)-factorisation generated by W ⊗ ∂I → W ⊗ I, W in Θ, in presentable C | **two readers** |
| §8 | (full), both directions, so (img) and (gen) | Loubaton's characterisation of equivalences as eso and fully faithful at every level. The core of the full image of a monic family is the family | Img's d gives full faithfulness at every level. **Two readers** |
| §8 | **(fill)** (S137, PRs 4012, 4018): Inv(Im(gap(Cube f)) → Lifts(Cube f)) ⟹ Inv(f), with S the spheres over ℕ, Lifts a last structure with source S ↓ W, and Im a first structure. It is sound in C, because C's groupoids are spaces, which satisfy Whitehead, and cubes detect (below). It is sound in D because complete objects with all cells invertible are spaces (`reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §§1, 5, R-1 to R-3). (cubes) and Whitehead for groupoids are derived (§11). *History:* **(cubes)** (S131): Inv(Cube(f)) ⟹ Inv(f), with Q₀ = ⊤, Q_{k+1} = Q_k ⊗ I and Cube(X) := Core([Q, X]). It replaces (cells), which is derived (§11), at both sides | in C, Q over k is the k-cube I^{⊗k}. The globes detect equivalences (C is Segal and complete presheaves on Θ, Loubaton arXiv:2307.11931), and each globe ⟦Dᵏ⟧ is a retract of Q_k (`cubes-in-place-of-disks.md` Prop. 5; directly in Cat_ω). A retract of an equivalence is one, so the cubes detect equivalences. Q ↓ W = Q ×_ℕ W, since ℕ is a groupoid, so Cube is a last structure with the sources of the old Cell, and D ⊂ C full is not needed. *The row for (cells) below is now history; its proof is the row for derived (cells) through Theorem 4 of the note, and its soundness is also direct as before.* (cells): Inv(Cell(f)) ⟹ Inv(f), with D and Cell of `ad-hoc-primitives.md` §2.4 | the globes detect equivalences: C is Segal and complete presheaves on Θ (Loubaton arXiv:2307.11931). D's fibres are the globes. D ⊂ C is full | `reviews/cells-rule-soundness-2026-12-23.md`. **Two readers** (the second: `reviews/cells-soundness-and-q0-prime-check-2026-12-23.md` §1) |
| §7 | Fib(X) (S124, PR 3634): E, p, α, o, ℓ : pr → α, c, and j : ℓ is cocartesian, Inv(χ(ℓ)) with χ between two last structures at a generic apex | the data exist exactly on the cocartesian fibrations of Gepner–Heine arXiv:2607.18418 Def. 3.2.9 (Def. 3.2.2 (1) for lifts), and they form a contractible object. The algebra form is `cocart-as-comma-algebras.md` §3 | The new form is equivalent to the ℓ-form with Inv(P), over the same (α, o, ℓ, c), in every dimension (`fib-by-a-cocartesian-arrow.md`; **read once**: `reviews/fib-by-a-cocartesian-arrow-check-2026-12-23.md`, with `rocq/Core/CocartesianForm.v` read as text and not run). So the row of the ℓ-form carries over: `cells-and-fib-soundness.md` §4, Theorem 2: **read** (`reviews/fib-l-form-soundness-check-2026-12-23.md`, PR 3306), true, with repairs T-1 (Yoneda at the parameter T E), T-2 (via Inv(α · ρ)) and T-3 (cotensor W\E) applied. Inv(P) is needed: see the test over I there. Kock and Abellán–Blom do not apply, because the cells are lax |
| §7 | *derived since S139* from (lift) into ⋆ (`structures-over-a-base.md` §7a, read: `reviews/lift-into-the-sort-derived-check-2026-12-28.md`). This row is a direct check. (effective) at T = ≡ and →, for cocartesian families, with G_T(h) a plain pushout (PRs 3389, 3395); at either side w (S125-G): w = ▷ by S.6 | straightening, which gives (Glue_T): at ≡ Loubaton arXiv:2406.05425 Thm 4.1.4.2 with Fun(–, Cat) sending colimits to limits, at → Prop. 4.1.3.28 and Cor. 4.1.3.30 (arbitrary maps over A) | `descent-single-rule-soundness.md` §1, Proposition E: in any model of the other rules, (effective) is equivalent to (Glue_T), since the identification of G_T(h) with the total object is a derivation (`descent-is-effectivity.md` Prop. 2). In D by §61.3. read (`reviews/descent-single-rule-soundness-check-2026-12-23.md`, P-1 and P-2) |
| §11 | (universal), (glue-tr), (C2), the cartesian rule, (DESC), (DESC-maps); (tensor), (shape), (lift→) and arrows into a limit (S123); (core-grpd) and (k-core) (S122); (ext), entries from N ×_P X for a fibration (S126); (cells) and (img) at both sides, from (cubes) (S131, `cubes-in-place-of-disks.md` §§3–5, argued, unread); (cubes) and Whitehead for groupoids, from (fill) (S137) | none needed: derived terms, interpreted by their bodies | sheet §11 and the notes it cites, read; (k-core) read twice; (ext): `extension-by-comma.md` §2, read (`reviews/extension-by-comma-check-2026-12-23.md` §2) |
| §5 | planar trees in (coh′): operation case | Steiner's tensor of loop-free complexes. Campion's strict Gray tensor of shapes | — *Gap:* the tensor of the input word in its order (S.1, Gaps). |
| §5 | … coherence case without cells | composites along a tree in a monoidal ∞-category are contractible (*Higher Algebra* §2.1) | — |
| §5 | … coherence case with cells | the ordinary rule | Prop. 1 and Lemma 2 of `one-pasting-rule.md`, with (higher) and (shape). (higher): `higher-from-lemma-u.md` (PR 3215), read once, from Lemma U (read in both directions) |
| §5 | … c : x ≡ y between objects, contracted (spec ch. 3, PR 3097) | completeness of C | — |
| §6 | (prod): on the sheet at n = 0 and n = 2 only (S149); other n are derived (`what-could-still-go.md` §3a). Every n: Inv(P(A₁, …, Aₙ) → A₁ × … × Aₙ) | n = 0, (A1): the unit of the Gray tensor is the point (Campion). n = 2, (C1′): A × W is the localisation of A ⊗ W at the mixed cells (Campion's cube density; `gray-cartesian-locality-classes` Thm 1.1) | n = 2: §40, row 42, read. General n: read (`reviews/kernel-soundness-prod-and-pullback-check-2026-12-23.md`, PR 3243), in this order. (i) Campion's n = 2 at (A₁, B), with B arbitrary. (ii) A₁ × – is cocontinuous (cartesian closure). (iii) Invertibility in the cartesian exponent [A₁, Z] is detected at objects (only there: in a lax hom it fails, R-2 of `kernel-combination-attack.md` §9), so only x ⊗ w with x an object of A₁ has to be inverted, and that is a cut mixed cell. Then induct on n. *(My first order, which localised inside A₂, …, Aₙ first, skipped a step: cocontinuity of A₁ ⊗ – inverts a ⊗ w for every cell a, and those are not obviously cut mixed cells)* |
| §§6, 9 | `trunc n`, `grpd_k` | none: they are data, and no rule. Neither may stand on a last carrier as a clause | — |

**In D.** The rows of §§1–6 and §8 transfer by the reflection Q, as in §§22 and 55–57. §7 holds in D by §61.3, which includes Q0′ (proof in `reviews/kernel-soundness-61-check-2026-12-23.md` §3, read in `reviews/cells-soundness-and-q0-prime-check-2026-12-23.md` §2).

### S.3 The syntax is self-dual under the total dual

*This answers the coordinator's question. It also corrects my Q1 (`reviews/canonicity-first-last-structures-check-2026-12-23.md` §4b), which said that the duality exchanges first and last structures. It does not.*

**The duality.** Let D act on the syntax as follows:
- it keeps object variables, maps and multimaps, with the order of inputs;
- it reverses every cell type t →_A u, t ≡_B u at every dimension above maps: D(t →_A u) := D(u) →_{DA} D(t);
- it reverses composites of cells and sends ⟦Θ⟧ to ⟦Θ°⟧ (so ⟦Dᵏ⟧ to ⟦Dᵏ⟧ with its ends exchanged);
- it exchanges the comma p ↓ X with X ↓ p.

Semantically it is X ↦ X°, the dual of (∞,ω)-categories that reverses cells of every dimension. It is **covariant on maps**, so it sends limits to limits and colimits to colimits. In particular it keeps first structures first and last structures last. My Q1 had D reverse the maps as well. That would be C ↦ C^op, which is not realised by any operation on C.

*Read 2026-12-23 (`reviews/self-duality-check-2026-12-23.md`, PR 3160): holds in the form "D-images of derivations are derivations", with these write-ins.*
- **D1.** The strict input is Ara–Maltsiniotis Prop. A.20, (K ⊗ L)° ≅ K° ⊗ L°, quoted in Loubaton arXiv:2307.11931 eq. (1.2.2.3). It replaces the route through op and co below. The step to C is density over gaunt Steiner shapes, since ⊗ on C is the cocontinuous extension of the strict tensor (Campion).
- **D2.** D reverses ≡-cells, so the images of (eqv), eqv°, (coh-β), Inv data and cell entries use the derived inverses, in the cell case of (eqv) as well. So D is an involution **up to ≡**, not literally.
- **D3.** Pasting contexts have to be reordered: (x, y, f : y → x) is not ⊢ps as written. The contraction display chooses its orders again.
- **D4.** Named objects go to variants up to a canonical equivalence: f ×_C g to Dg ×_C Df, and Img, |W| and Core to their forms with reversed ≡-entries. Opaque definitions go to new opaque definitions. "Closed under D" means closed up to these comparisons.
- *[Updated 2026-12-23, PRs 3389, 3395.]* The sheet now has one descent rule, (effective) for cocartesian families. Its D-image is a derived term (§7 bullet below).

> **Theorem (self-duality, argued).** For every rule of the kernel, the D-image of each instance is an instance of a rule of the kernel, or of a term derived from rules, and D is an involution. So the D-image of every derivation is a derivation.

*Proof, rule by rule.*
- *Semantic input.* (A ⊗ B)° ≅ A° ⊗ B°, with the order kept.
  - Ara–Maltsiniotis Prop. A.20, quoted in Loubaton eq. (1.2.2.3), for the strict tensor. For C: density over gaunt Steiner shapes, with ⊗ the cocontinuous extension (Campion) (D1).
  - Checked by hand on ⟦D¹⟧ ⊗ ⟦D¹⟧: (i, j) ↦ (1 − i, 1 − j) carries the dual square's 2-cell to the original one.
- *(coh′), globular.* Pasting contexts are closed under the total dual. Maps are kept, so the wedge ΣΘ₁ ∨ … ∨ ΣΘₙ goes to ΣΘ₁° ∨ … ∨ ΣΘₙ° in the same order. 𝔉's homs go to ν(λΘ₁° ⊗ … ⊗ λΘⱼ°) ≅ (that hom)°. The coherence case of SC is symmetric. The operation case exchanges ∂⁻ and ∂⁺ together with the ends of the type. *The interchanger, checked:* D of (f◁β);(α▷g′) → (α▷g);(f′◁β) is (f′◁Dβ);(Dα▷g) → (Dα▷g′);(f◁Dβ). That is the same rule at Dα : f′ ⇒ f and Dβ : g′ ⇒ g. So directed coherences go to directed coherences, and the reverse interchanger stays refused.
- *Contraction, (coh-β).* Contraction is allowed at either end of c, so it is closed under reversing c.
- *(eqv).* For t between cells, l and r go to r-form and l-form at Dt: two separate inverses are symmetric under D. For t a map, only the ≡-cells l and r are reversed, which is a derived inverse.
- *§6.* Covariant, `lim` and linear expressions are closed under D:
  - A\C and C/A go to DA\DC and DC/DA;
  - f ↓ g goes to Dg ↓ Df;
  - ⊗ keeps its order;
  - N ×_P S is allowed for fibrations of either variance, which D exchanges.

  So D(μΣ) = μ(DΣ) and D(∀Σ) = ∀(DΣ). *Since S122:* D keeps maps between objects, so it keeps the places of the table: an entry that ends in a carrier goes to one that ends in it, and the same for starting from one. Core goes to Core, since (X ⊗ I)° ≅ X° ⊗ I° and I° ≅ I with its ends exchanged. (arrow) goes to (arrow) with p and q exchanged (argued here). *Read (`reviews/self-duality-new-rules-check-2026-12-23.md`): s and t are exchanged too, through I° ≅ I; the other side of I is derived from (arrow), not from D (A2).* (nat) and (nat-β) are stated for directed cells of every dimension, so they are closed under D. Core, |W|, Img with d, d′, and (full) are all closed: Inv is self-dual, and [⟦D¹⟧, –] goes to itself with its ends exchanged.
- *§7.* Fib goes to Fib⁻, and since S124 a cocartesian arrow goes to a cartesian one. **The D-image of an instance of (effective) is a derived term and not a rule instance**: it is the cartesian rule of `descent-is-effectivity.md` §5 (Theorem 7, Corollary 8), with P⁻(h) glued at the end 0 and B and C exchanged. So this case falls under the clause "or of a term derived from rules". The image of a derivation is a derivation once each image of (effective) is replaced by that term, and it is no longer about as long as the original (`descent-single-rule-soundness.md` §5).
- *§6, the base ⋆^v.* D sends ⋆⁺ to ⋆⁻ and back, with El kept and each o_d reversed (D2). Each clause of a signature over ⋆^v goes to the same clause over ⋆^{−v} (`duality-over-the-sort.md` §3, argued). *Before signed places (2026-12-28) this case was not covered (S153 (b)).*
- *§8.* Trees, words and gaps are kept, and shapes go to their duals in the same gap. (A1) and (C1′) are closed: mix(A|W) is Inv of a Gray cell.
- *The rules changed since 2026-12-28 (argued 2026-12-31, Z-3 of `reviews/e11-open-readings-2026-12-31.md`; read, holds, `reviews/unit-inputs-and-late-duals-reading-2026-12-31.md`, with V-3 to V-6 written in).*
  - *(coh) with exactly one cell of 𝔉(Δ₀).* D on contexts is the reordering of D3, and 𝔉(DΔ₀) ≅ 𝔉(Δ₀)°, since 𝔉 is free on the pasting context. A hom with exactly one cell goes to one with exactly one cell.
  - *(con) at (≡).* A based path space goes to a based path space with the path reversed (D2). Contraction is allowed at either end, as above.
  - *(con) at (lift), (unit), with the inputs beside the carrier.* D keeps first structures first, so the space of morphisms goes to that of DΔ, which is contractible too. At (arrow), (c, κ₀, κ₁, κᵢ) goes to (Dc, Dκ₁, Dκ₀, Dκᵢ), since D exchanges p with q and s with t (A2), and D(mv) is the mv of the image, a coherence. At residuals, (f, κ) goes to (Df, Dκ) for DA\DC. *The cells of type ≡ are reversed (V-3):* Dκ : Dσ ≡ Df ; υ, where the rule wants a cell from Df ; υ. The same holds for κ₀, κ₁, κᵢ, for the cells h_e of a morphism at (lift) and at (mor), and for the cells of (lift). So the image is the instance at the inverse cells, for the family C′ := DC with the inverses put in for its variables, and with the value moved along (x⁻¹)⁻¹ ≡ x. This is D2, and it makes the image of (unit) and (nat) a derived term, not a literal instance.
  - *Full over B (§8).* The condition is that [⟦D¹⟧, X] → H is invertible, a property. D sends [⟦D¹⟧, X] to [⟦D¹⟧, DX] with its ends exchanged and H to the same comma for DB with a and b exchanged (V-4), since Dd goes from b to a over Dg, and Inv is self-dual. The entries d, e, o_d, o_e go to their images with the ≡-cells reversed (D2, D4).
  - *(fill).* Q_k° ≅ Q_k, by I° ≅ I in each factor and D1, so Cube(Df) is D(Cube f) up to this reflection. The spheres S_j are suspensions by ≡-cells and go to suspensions by the reversed cells, ≅ S_j, by exchanging n and s in the signature of S (V-5). Im, gap and Lifts are built from commas, Core and Img, which D keeps up to D4. Inv(f) goes to Inv(Df). So an instance goes to an instance at Df, after the D4 comparisons.
  - *Terms of ⋆ of the second form, U(Ψ) (V-6).* Core(Z)° ≅ Core(Z°) (A3 of `reviews/self-duality-new-rules-check-2026-12-23.md`). D keeps maps, products and fibre products, so an object over Core(Z) goes to one over Core(DZ), and Ψ goes to a signature DΨ in the objects over Core(DZ), first if Ψ is first. A cell of Ψ over a cell w of Core(Z) goes to one over Dw. U(Ψ) goes to U(DΨ), as a family over ⋆⁻ where U(Ψ) was one over ⋆⁺. Over the groupoid Core(DZ) the two are the same notion, since every arrow is invertible, so U(DΨ) is a value at either sign.
- *§9.* δ_n goes to δ_n, with the identities reversed. ∎

**What it gives.**
- The cartesian forms need no soundness argument of their own. They are derived terms, so they are sound when their bodies are.
- The sheet can state them in one sentence, "the kernel is closed under D", in place of two operations. *Recommendation:* keep them as operation symbols, because the checker needs their arities, and derive their soundness rows from D. That is how S.2 has it.
- Every derived result has its dual for free. Examples: the cartesian half of encode–decode (H6); X ↓ p in place of p ↓ X; oplax-comma statements; and the dual readings of Img and the core.

**Where the syntax is one-sided: the mirror.** The other two dualities that are compatible with ⊗ are op (odd dimensions) and co (even dimensions). Each **reverses** the order of ⊗, so on the syntax it reflects input words and moves cells from the last gap to the first.
- *(coh′) over trees, (A1), (C1′), cones and residuals.* Closed under the mirror: the rule speaks about every gap, and A\– is exchanged with –/A. For (coh′) and (coh-β) this is proved in `reviews/coherence-rule-mirror-check-2026-12-23.md`.
- *(full).* Closed. Full faithfulness at every level is the same property for either lax cotensor.
- ***Descent* is where it breaks.** (DESC-lax) glues over S ⊗ ⟦D¹⟧ with S on the left, and Fib uses the lax comma E ×_X [⟦D¹⟧, X] built from that side. The mirror image is gluing over ⟦D¹⟧ ⊗ S for fibrations with respect to the other comma. That is not a rule, and no derivation of it is known. *[Since 2026-12-23 it is: the sheet states (effective) and the extended carrier for both sides, `descent-two-sides-judged.md`. So the kernel is closed under the mirror too, and the recommendation at the end of this section is replaced.]*
- *Tensor orientation.* So the tensor's orientation is invisible to D, and it is fixed only by descent.

**The test: is anything wanted lost on the other side?** (At the coordinator's request.)

1. *Families of every variance.* A family over X is a functor X^J → Cat_ω, where J is the set of dimensions it reverses. Composing with an automorphism of Cat_ω moves J:
   - A ↦ A° moves it by {≥ 2};
   - A ↦ A^op by the even dimensions;
   - A ↦ A^co by the odd dimensions ≥ 3.

   Hence two orbits. The orbit of ∅ contains even. The orbit of "all" contains {1}, odd, and {1} ∪ even. The kernel's Fib is ∅ and its D-image is "all", so both orbits are in the kernel.
   - The mirror images, op and co, give odd and even, so **no new variance**.
   - *[Amended 2026-12-23 by `descent-four-variances.md` §1: op and co reverse ⊗, so they exchange lax and oplax cells and are not automorphisms of Cat_ω with lax cells. Over a 2-category the conclusion holds in the model through fibrewise °, which is not a kernel construction. Over bases of dimension ≥ 3 the mirror families are a new variance.]*
   - *Families contravariant in arrows and covariant in 2-cells,* such as c ↦ Hom(c, x), are J = {1}: D-type families with their fibres dualised. When the fibres lie in a small family, the dualisation is itself available, by the classifier (`wanted-rows-second-batch.md` §4, Cᵒᵖ). So presheaves with their own fibres are there.
2. *Colimits lax in the other direction.* ⟦D¹⟧ ⊗ S and the oplax colimits built from it exist: ⊗ is a first structure, with pushouts. Their maps out are those of a colimit.
   - What is missing is **descent along them**: a family over ⟦D¹⟧ ⊗ S as two families with an oplax transformation.
   - An oplax transformation between cocartesian families is not a map of their total spaces. Lax ones are arbitrary maps over S (Loubaton 4.1.3.28). Oplax ones are maps of the mirror unstraightenings, so they are not a kernel notion that a wanted result could state. D does not help, since it keeps the side.
   - In `wanted-results.md` I find no row that needs them. The Grothendieck construction (total = lax colimit), Yoneda, Cᵒᵖ, Kan extensions, mates and the collages of families all use the lax side or its D-image.
3. ***Inner gaps: here something may be lost.*** With one pasting rule there are cells in every gap, and (DESC-lax) glues along the last gap only.
   - A cell (L, ⟦D¹⟧, R ▸ S) in an inner gap is a map out of L ⊗ ⟦D¹⟧ ⊗ R.
   - Gluing along such cells is how the join of two ω-categories is presented (Ara–Maltsiniotis, with the Gray tensor). The join is the example of a wanted row ("lax, oplax and marked limits and colimits; homs of a collage", whose example is the join).
   - The join exists as an object. Families over it, and its homs by encode–decode, need descent over L ⊗ ⟦D¹⟧ ⊗ R. I see no derivation from the last-gap rule: currying R away needs a classifier of families over R, which is a universe.

*[Amended 2026-12-23 after `descent-in-any-gap.md` (PR 3184) and its second reading (`reviews/descent-in-any-gap-second-reading-2026-12-23.md`). The datum below is wrong. A map of total spaces over L ⊗ R is lax in both factors, so it presents the last-gap cell over (L ⊗ R) ⊗ ⟦D¹⟧, while the middle-gap cell is oplax in R. For cellular R the gap rule is derived from the present (DESC), cell by cell. For a variable R no finite datum is known, and that case is the same question as the mirror. Recommendation there: do not adopt, and keep the general question (a finite description of functors L ⊗ ⟦D¹⟧ ⊗ R → Cat_ω) ready for the outbox. The join's families are derived for cellular B.]*

~~**So a rule that treats every gap alike is the candidate,** and it is one rule:~~
```
(DESC-gap g)   gluing along a cell c of type → in gap g, a map L ⊗ ⟦D¹⟧ ⊗ R → S:
               a family over the cylinder is two families over L ⊗ R and a map between them over L ⊗ R,
               lax in the factors on L's side and oplax in those on R's side
```
- R = ⊤ is (DESC-lax), and L = ⊤ is its mirror. The D-image keeps g. So this rule is closed under all four dualities, as the pasting rule is.
- *Soundness in C:* at R = ⊤ it is Loubaton's citation, and at L = ⊤ that citation under op. For both nonempty it is **not at citation level**. The datum is a functor L ⊗ ⟦D¹⟧ ⊗ R → Cat, read through Gray-closedness on both sides at once, and the description of the gluing datum as a map of total spaces has to be proved. That is the reading to do.
- *By standard 14* it must give a wanted result. Its candidate is families over joins and the homs of the join, which needs confirming. The join is presented with the shape in the middle, and the row in `wanted-results.md` is "Derived" for the object only.

**The choice, with the evidence (before the test above).**
- *Leave descent one-sided.* Then the kernel's symmetry group is ℤ/2, generated by D.
- *Add the mirror pair, (DESC-lax)ᵐ and (DESC-po)ᵐ.* Then the group is ℤ/2 × ℤ/2 = {1, D, op, co}. The mirror pair is sound in C, because op is an automorphism of C that reverses ⊗, and straightening holds for either orientation. *[Precisely, 2026-12-23: op and co are equivalences C ≃ C^M, with the reversed tensor, and not automorphisms of C with lax cells; that is what soundness of the mirror needs. Now on the sheet; see S.6.]*
  - What it gives: gluing over oplax cylinders and the Grothendieck construction for oplax functors. With them the dual argument is free for every result, and not only for those that use D.
  - By standard 14, it must give a wanted result. I have not found one in `wanted-results.md` that needs the oplax side and cannot get it by D.
- *Recommendation:* do not add it. The kernel is self-dual under D as it stands. Record the mirror as the one asymmetry and the reason the orientation of ⊗ is a choice. Owner of reopening it: whoever finds a wanted result on the oplax side.

**After the test.** The first-gap rule alone is not wanted: (1) and (2) above. The recommendation not to add the mirror pair stands. The inner gaps of (3) are open, and they are the real question. If the join's families are wanted, the right addition is (DESC-gap g) for every g, not the mirror pair.
- Owner of the soundness and of the wanted-result check: this thread.
- Owner of the rule text, if adopted: "Make the kernel uniform in CaTT style".

### S.4 Inputs still unread

| Input | Where | Owner of the reading |
|---|---|---|
| (DESC) in C for general A, and in D with Q0′ | §61 | read: `reviews/kernel-soundness-61-check-2026-12-23.md`. Its proof of Q0′ is read in `reviews/cells-soundness-and-q0-prime-check-2026-12-23.md` §2 |
| (higher) | `higher-from-lemma-u.md` (PR 3215), which replaces `brep-without-higher-cells.md` §2 | **read once** (CORRECT WITH FIXES, applied). It derives Λθ for k-cells of cones of every dimension, directed or ≡, from (lift), (shape) and Lemma U. Lemma U is read in both directions (`ad-hoc-primitives.md` §2.3 item 5; its "[argued, unchecked]" tag at the statement is stale). This covers (c), the use in Prop. 1 step 2 of `one-pasting-rule.md`, since A\– and –/A are cones. *Left:* lifting an invertible θ given by inverse data (θ ≡ \|c\| is covered). Owner: "Encode BREP β on cells and telescopes" |
| The last structure as a tower | — | **withdrawn**: replaced by accessibility, `reviews/section-6-and-last-structures-check-2026-12-23.md` §4. The transposition and the cell entries were right. The preservation of the limit fails for some targets ; the accessibility lemma that replaces it is read twice (`reviews/accessibility-lemma-second-reading-2026-12-23.md`). The ∞-version of Adámek–Rosický 2.47, for the first direction, is **pinned and proved** (2026-12-28, `accessible-with-limits.md`, unread) |
| Theorem R's packages for descent, the full image, (full), the planar coherence rule and first-or-last structures | **written** (`theorem-r-proof.md`, PRs 3036, 3089, 3107, 3115), and read by "Find unbiased rules for the kernel" | current for the rules they name. Structures in multimaps, (prod) at every n, and descent at v = − are covered in `theorem-r-proof.md` §4.12 (PR 3246), **read** (`reviews/theorem-r-4-12-check-2026-12-23.md`): holds, with write-ins W-1 (the cone-on-a-list case) and W-2 (mix read on the uncurried multimap) for its author |
| (A ⊗ B)° ≅ A° ⊗ B° in C, as a citation | S.3, D1 | pinned: Ara–Maltsiniotis Prop. A.20 via Loubaton (1.2.2.3), with density |
| T5: H3 and H5 for Gl^J, the input of conservativity | §62 | **read** (PR 3206); G-1 and G-2 applied |
| The self-duality theorem | S.3 | read (PR 3160), D1–D4 written in. Current: since PRs 3389 and 3395 the §7 clause says that the image of (effective) is a derived term (S.3, §7 bullet). The mirror's soundness needed the op formula, which is in Ara–Maltsiniotis and not in Loubaton. *Since S125-G:* the co formula in C is argued by density in S.6 (b), read (`reviews/mirror-transfer-and-b15-check-2026-12-23.md`) |
| **Sheet of S137 (PRs 4012, 4018):** (fill) as assumption 10; (cubes) and Whitehead derived | §8 row; §11 row; canonicity row; coverage | **fixed** (2026-12-23). Soundness: C and D, from Whitehead for spaces. Theorem R and canonicity: componentwise, with the clause of the reading's §§3.1 and 3.2. Decidability: the premise is one Inv of a map built by a fixed formula from f, and nothing is searched (`decidability-new-kernel.md` §5.1). Independence: 𝒩 (it fails (cubes), which follows from (fill)); the model of categories in parametrised spectra (it fails Whitehead), as claimed in Anthony's note and not read here |
| **Sheet of S131:** (cubes) in place of (cells); (cells) and (img) derived at both sides | §8 row; §11 row; S.5 Theorem R and canonicity lines (Q for D) | **fixed** (2026-12-23). Soundness: cubes detect, as globes are retracts of cubes. Theorem R: P8′ with Q for D. Canonicity: §13.1 with Q for D. Decidability: the premise i is a term, checked by type, nothing searched. Independence: 𝒩 still separates it, since its cubes have the least marks (`what-could-still-go.md`, row (cells)) |
| **Sheet of S125-G:** (effective) for both sides of ⊗; the arrow of N ↓ X and X ↓ N in either gap | every row, read through M; §6 last row; §7 (effective) row | **fixed** (2026-12-23) by S.6: Theorem M transfers soundness, Theorem R, canonicity and decidability rule by rule, with both sides present at once, given co : X ≃ X^M for each model (S.6 (b), read in `reviews/mirror-transfer-and-b15-check-2026-12-23.md`, X-1 to X-4) |
| The repaired morphism type (history: replaced by the contraction form of (nat), PR 3488) | `archive/sheet-section-6-first-or-last.md` | was read. The program h_u has left the sheet, and the type of a morphism is now an instance of (nat) |


**Checked against the sheet of 2026-12-23** (after PRs 3201, 3203, 3204). One row per change on the sheet:

| Change on the sheet | Row of S.2 | State |
|---|---|---|
| (shape) is (lift) and (unit) with inputs beside the carrier; structures in multimaps | §6 "structures in multimaps" | **fixed**. Two cases, each by currying. Argued here |
| (A1), (C1′) are cases n = 0, 2 of (prod) | §8 (prod) | **fixed**. n = 0 and n = 2 are cited; general n is read (PR 3243) |
| Cartesian descent is the sign v = − | §7, three rows | **superseded** by the next row |
| Descent is one rule, (effective) for cocartesian families at ≡ and →, with a plain pushout (PRs 3389, 3395) | §7 row; S.3 §7 bullet; §62.2 | **fixed** (`descent-single-rule-soundness.md`, unread). The rows for (DESC), (DESC-maps), (universal) and v = − are removed as derived |
| Last signatures: sources X and N ×_P X, `grpd_k` on the carrier | §6 *last* | **fixed**. N ×_P – preserves colimits, by Loubaton Thm 3.2.3.15 with steps (a), (b) of the row. Read (PR 3243) |
| **Sheet of PR 3679 (S126):** X.N is N ↓ X or X ↓ N along any map; entries from N ×_P X for a fibration are the derived (ext) | §6 last row; §11 row; S.5 diagram lines | **fixed** (2026-12-23). N ↓ X ≃ (N ↓ P) ×_P X, the old row at the free fibration; (ext) is interpreted by its body (`extension-by-comma.md` §§1–2, read; `reviews/initial-functors-and-quillen-check-2026-12-23.md` §3) |
| Core is the last groupoid over Y, with Inv(ev₁) on the carrier | §6 \|W\| and Core | **fixed**. Read (PR 3181) |
| grpd_k is Inv(ev_k); relative data are Inv of the vertical cell | §4 notation | current: a datum, and no rule |
| Fib(X) | §7 Fib(X) | **fixed** by S124 (see the last block) |
| (nat), (nat-β) for cells of every dimension; morphism type with h_u | §6 (nat) row; S.4 morphism type | **superseded** by the next block |
| (img), (cells), Img with d, d′ | §6 rows | current |
| **Sheet of PR 3488:** (tensor) for pasting contexts in place of the clause at arrows; (nat) by contraction; inputs beside the carrier in two cases | §6 (nat) row; §8 (tensor) row; §6 inputs row; §62.2, §62.3 | **fixed** (2026-12-23). The rows for the old clause, the old (nat), (shape) and the morphism program are history |
| (coh′), (coh-β), (eqv), contraction, planar trees | §§2, 4, 8 rows | current |
| **Sheet of PRs 3626, 3632, 3634 (S122 to S124):** the table of places; carriers over an object; Core by X ⊗ I with (core-grpd) and (k-core) derived; (arrow); Fib(X) by a cocartesian arrow | §6 first, last, (nat), (unit), (arrow) and Core rows; §7 Fib(X); §11 row; S.3 §§6–7 | **fixed** (2026-12-23). The rows for the clause, the base, (tensor) as an assumption, the disk inputs and the polarity table are history |



### S.5 The Theorem R and canonicity lines for S122 and S124, written out (2026-12-23, argued; read in `reviews/pr-3639-rows-check-2026-12-23.md`: holds, with A-1 to A-3)

**Core by X ⊗ I in 𝒱^J.** A structure of Core's signature on a strong diagram X : J → 𝒱 consists of inverse data for can_X : X ⊗ I → X × I, with I constant, and both sides are computed pointwise. Inverse data are a property, and invertibility in 𝒱^J is pointwise, so a J-structure is a diagram of pointwise structures with any strong transitions. Core is functorial, by the act pass of the comparison theorem, so the pointwise Core(Y_j) form a strong diagram. It is terminal, because a map from a J-structure to Y factors through each Core(Y_j) uniquely up to a contractible choice, and those choices assemble. So the package is P4 with the pointwise carrier, as for the old Core (P8′). Nothing uses (core-grpd) here. It is a derived term and holds in 𝒱^J by soundness.

**Core by X ⊗ I in Gl.** The last-structure argument of `canonicity-new-kernel-assembled.md` §10.4 needs:
- sources that preserve colimits in Gl, here X, X.N with N = I over ⊤, and X ⊗ I with Gl's tensor (§17.3, Lemma L);
- targets that act on maps, here Y, X ⊗ I and X × I.

Both hold, so Core exists in Gl and its rows are those of a last structure. Values: (lift) into Core at a groupoid W needs k, k′ for W. The algorithm evaluates these through the body of Theorem C′ (`groupoid-on-the-left.md`), a derived term, so no new case is needed. **Componentwise** (A-3): the (img) and (cells) rows also need Core to be componentwise in Gl. That is K1 (`canonicity-descent-and-image.md` §2.2): the glued last structure is (P, Core(Y_s), x), and K1 makes P = Core(Y_C) at closed S. K1's proof uses (core-grpd) in 𝒮 and in C only, not in Gl (M-3 of `reviews/s122-s123-metatheory-check-2026-12-23.md`).

**Fib(X) by a cocartesian arrow in 𝒱^J.** L(v) and R(a) are cones with apex W and fixed targets T and E, so they are limits and pointwise. χ(ℓ) is a term between them, so it is pointwise. Inv in 𝒱^J is pointwise. So Fib_J(S) is again the sections of `theorem-r-proof.md` §4.9 (b): pointwise families, with transitions that preserve the chosen cocartesian arrows. In Gl the same holds, because the two forms are equivalent in every model of the other rules (`reviews/fib-by-a-cocartesian-arrow-check-2026-12-23.md` §1, a derivation). So the Gl rows of the ℓ-form carry over.
---

*The working record follows.*

> **Independent check 2026-12-22** (`reviews/kernel-soundness-2026-12-22.md`), of §§1–3, 6 and 8–11. Two claims do not hold as written.
> 1. *C″ (§§3.1, 6).* Pointwise choice is compatible with binders. The real gap is naturality of BREP's bodies along model morphisms, which BREP-β needs and C″ does not supply (an open object term is not a functor of its variable: X\∅). BREP-β has no soundness proof over L yet. The review's §3 proposes a relational repair.
> 2. *C5⁺ (§10).* Theorem K gives only the statement about cells between terms (C5-full). That every derivable cell is connected to a term *by a derivable cell* does not follow from soundness in one model. It needs a gluing argument (review §7).
>
> Corrections to the table, DESC, INIT and §11 are in the review's §§4–6 and 8.

### S.6 The mirror side (S125-G): one transfer theorem in place of a second set of rows (2026-12-23, argued; read in `reviews/mirror-transfer-and-b15-check-2026-12-23.md`: holds, with X-1 to X-4 written in below)

*Since S125-G the sheet states (effective) for either side w ∈ {◁, ▷} of ⊗ and lets the arrow r of the extended carriers N ↓ X and X ↓ N stand in either gap (`descent-two-sides-judged.md`, `descent-four-variances.md` §3). The kernel K is then closed under the mirror M, which reverses the order of ⊗ (it reflects input words and moves cells from the last gap to the first). This section says why every row above, read through M, is the row for the mirror rule, also with both sides present in one derivation. Nothing has to be proved twice. What it needs is §(b) below for each model, and that is where the inputs are.*

**(a) The syntax.** M is a computable involution on raw syntax. On a multimap with n inputs it reverses the input list and sends gap g to gap n − g, so the interchange type for gaps i < j goes to the one for n − j < n − i. That is the type the sheet gives there, because co reverses the order of the factors of ⟦Dᵃ⟧ ⊗ ⟦Dᵇ⟧ and the direction of its 2-cell together. So M preserves typing, directions of interchange included, and never identifies two gaps (S.1, Gaps). It sends each rule of the sheet to a rule of the sheet: (coh′), (A1), (C1′), cones, residuals (A\– ↔ –/A), (full), (img), (cells), (arrow), first and last signatures with the table of places, Fib at ◁ ↔ Fib at ▷, (effective_◁) ↔ (effective_▷), N ↓ X with r after W ↔ r before W. So M sends derivations to derivations, and in particular a mixed derivation, which uses rules of both sides, to a mixed derivation. This is the only place where "both sides at once" enters: every theorem below is proved by induction on derivations, one rule per step, and its induction hypothesis is about the whole of K.

*[2026-12-28: carriers over ⋆ are covered. The sheet's §6 "Bases" reads ⋆ at either side, so the M-image of a carrier over ⋆ at ◁ is a carrier over ⋆ at ▷, which is on the sheet. B-3 of `reviews/duality-over-the-sort-reading-2026-12-28.md` is withdrawn. Only the total dual D needs the cartesian variance, which the sheet does not yet have.]*

**(b) The models.** For each model X used by a row, write X^M for X with the reversed tensor A ⊗^M B := B ⊗ A. By definition, X satisfies the mirror of a rule iff X^M satisfies the rule. So the mirror rows hold in X as soon as there is an equivalence X ≃ X^M that carries the interpretation of K to itself, that is, an equivalence of the underlying ∞-category with colimits that sends ⊗ to the reversed ⊗ and fixes ⊤ and the globes. Every object the interpretation uses is then defined by a universal property in these terms (sheet §§5–9), so it is carried to itself.
- **C.** co : C → C is an involution (Loubaton, arXiv:2203.11845, the co duality), it fixes ⊤ and each ⟦Dⁿ⟧, and it reverses ⊗: co(A ⊗ B) ≃ co(B) ⊗ co(A). *Argument for the last:* both sides are functors C × C → C that preserve colimits in each variable. On Steiner shapes they agree naturally by the strict formula (Ara–Maltsiniotis, arXiv:1607.00668, the duals of the Gray tensor), and C's tensor is the extension of the strict one from these shapes (Campion, arXiv:2311.00205). Two such functors that agree naturally on a dense generating family agree. So co is an equivalence C ≃ C^M. *[X-1: co fixes each ⟦Dⁿ⟧ as an object and exchanges s and t in even dimensions, as M does on the syntax. Precisely, co(Σ_R X) ≃ Σ_L(co X), so co sends the disk family D to the mirror family D^M with its boundaries. X-2: the equivalence is monoidal. Take the dense subcategory of Steiner shapes, which is closed under ⊗. It is gaunt, so it is a 1-category, and there the Ara–Maltsiniotis isomorphism is a strict monoidal equivalence. C's monoidal structure is determined by its restriction there.]* (op works as well. Four-variances §1 is right that neither is an automorphism of C *with lax cells*. That is exactly the statement that they exchange C and C^M, which is what is needed here.) *This replaces the open entry "the mirror's soundness needs the op formula" of S.4.*
- **D.** D is a full subcategory of complete objects of GHF's ambient (§43, "From GHF's ambient to the models"). co on the ambient reverses ⊗ by the same strict formula, and it preserves completeness, since completeness is a condition on invertible cells, which co keeps. So co restricts to D ≃ D^M. *[argued; X-2: D's tensor is the completion of the ambient's, and co commutes with the reflector]* (The coinductive constructions of D are defined by universal properties, so they are carried to themselves.)
- **Gl = C ↓ G with G = E_D(⊤, –) : E_D → C** *(restated by X-3 of the reading; the earlier bullet said "G ∘ co ≃ G", which is mistyped, since co does not act on the term model E_D)*. The two-sided kernel is closed under M, so M_syn : E_D ≃ E_D^M. Then co ∘ G ≃ G ∘ M_syn: a k-cell of G X is a closed map from the syntactic disk to X, no gap is involved since ⊤ is the unit, and M sends the disk to D^M = co of the semantic disk (X-1). The identification is lax monoidal: Lemma L's m on a pair of cells is (x ⊗ y) ∘ c_{P,Q}, and its mirror is co of it by the strict formula (X-2). co preserves the right maps. So (S, X, s) ↦ (co S, M X, co s) is an equivalence Gl ≃ Gl^M.
- **𝒱^J, Gl^J, 𝒮^(J).** ⊗ is computed pointwise and J is a 1-category that M does not touch. So co pointwise is an equivalence. *Theorem R and T5 as before.*

**(c) Theorem M (transfer).** *Let Φ be any of: soundness in C or D (Theorem S), Theorem R, canonicity in Gl, decidability. Suppose its proof for the one-sided kernel is an induction on derivations with one case per rule, whose invariant is defined from the model structure of (b) (for decidability, from the raw syntax by an M-invariant measure). Then Φ holds for the two-sided kernel, and the case for ρ^M is the M-image of the case for ρ.*

*Proof.* Let P be the invariant (the interpretation, the logical relation of Gl, or the specification of the checker). By (b), P(M t) holds iff P(t) does, carried by co. Run the induction over derivations of the two-sided kernel. At a step by ρ the case is the old one. At a step by ρ^M, apply M: the premises go to premises of a step by ρ, which hold by the induction hypothesis and (b), so the old case gives the conclusion for M of the step, and (b) carries it back. ∎

*[X-4: canonicity has one part that goes pair by pair, the clash list of Lemma P_𝒞. A step of one side can overlap with the mirror of another, and that pair is no M-image. It is checked directly: `scripts/lemma-p/critical_pairs.py --mirror` adds a copy of each rule with its side-specific symbols renamed, and all four runs have 0 open pairs (the reading, §1). So the hypothesis is "rule by rule, except the clash list, checked for both sides by the `--mirror` runs".]*

**Each global theorem satisfies the hypothesis.**
- *Soundness (Theorem S):* a row per rule; the interpretation is by universal properties. ✓ Strictness of substitution: M commutes with substitution on raw syntax. ✓
- *Theorem R* (`theorem-r-proof.md`, `conservativity-reduction.md`): its lemmas are per former, and its models are the diagram models of (b). The comparison theorem for Δ^J (M-2, §62.2) is about signatures, and M acts on Δ entry by entry. ✓
- *Canonicity* (`canonicity-new-kernel-assembled.md`): a row per rule in Gl, and the algorithm evaluates by clauses per former. The clause for tmap(N ↓ X, h) has its mirror for r before W, the same clause for a map into a limit. ✓ K1 and the componentwise Core: Core at ▷ is the same object (§3 of `descent-two-sides-judged.md`), so nothing new.
- *Decidability* (`decidability-new-kernel.md`): the checker for the two-sided kernel has, for ρ^M, the case "apply M, check by ρ, apply M", with recursive calls to the whole checker. Termination: the size measure is M-invariant, since M permutes inputs and gaps. ✓

**What is not transferred.** Theorem M gives no derivation of one side from the other, and none is needed for any row. That question is with "Settle the kernel mark judgment" (`descent-four-variances.md` §§4, 6).

| Input of this section | Status | Owner |
|---|---|---|
| co reverses ⊗ in C, by density from the strict formula | **read** (`reviews/mirror-transfer-and-b15-check-2026-12-23.md`), with X-1 and X-2; the citations at the level of the statements | done |
| co restricts to D | **read**, with X-2 | done |
| Theorem M | **read**, with X-3 (Gl) and X-4 (the clash list, by the `--mirror` runs) | done |

## 0. The target theorem

**Theorem K (to prove).** Let 𝒱 = ∞Cat^coind be the oriented category of coinductively complete (∞,ω)-categories with lax homs (Gepner–Heine), and let X = S_L(Y) be the strict-substitution L-model of Theorem L for an algebraically fibrant presentation Y of 𝒱. Then the whole kernel of `spec/kernel-summary.md` has an interpretation in X, strictly compatible with substitution, under which every rule is sound. "Every rule" means §§1–9 of the summary, i.e. every term former, every head, every binding former, every mark clause and the multimap judgment. Each former is read as the universal object of the existence table (§1 below).

The proof has three parts:
1. **(E) Existence:** one existence statement per rule family (§1).
2. **(M) Marks:** soundness of the mark judgment. This is Theorem M of `marks-soundness.md`, at argument level, relative to the formers' rows.
3. **(C) Combination:** an extension of Proposition C′ that assembles (E) and (M) into one interpretation. It needs a well-founded order on the formers, and it must handle formers that C′ does not cover (§3).

## 1. The existence table, brought up to date (2026-12-22)

> **Superseded as the statement of record by §51 (Theorem K for the kernel on main, 2026-12-22).** This table stops at S-row 23 and S-rows 5, 10 and 18 describe SUB. It is kept for its citations; §51 and `kernel-coverage.md` §1 say where each current rule is proved.

Against `kernel-summary.md`. "Owner" is the ledger thread that owns the row's open part. "Status" is the weakest link.

| # | Rule family (summary §) | Interpretation in 𝒱 | Status | Owner of the open part |
|---|---|---|---|---|
| 1 | Structural rules, substitution (§1) | S_L(Y) with strict substitution | **[cited, verified]** Theorem L, (H1)–(H3) | — |
| 2 | (coh), two-tier side condition (§2) | lifts in 𝔉(Δ) → 𝒱 | **[paper]** `pseudo-vs-gray.md` Thm 2, (D)–(F) discharged | — |
| 3 | Contexts as bases (§3) | functors out of Free_∞(Γ) | **[paper]** free-objects-proofs §4.2, B17 closed at argument level | — |
| 4 | Cell marks, DES, (COH) clauses, evidence layer, schemes (§4) | invertible cells, Gray-invertibility reading of `ps` | **[argument]** Theorem M parts 1–3, independently checked | — |
| 5 | Object marks as data: grpd_k, linv_p via SUB (S74, S78) | the k-core datum; agrees with Cat_{k−1} membership | **[argument]** Theorem M §10.3, in ∞Cat^coind | S78: "Derive groupoid marks from the core" |
| 6 | trunc n as a datum (§9) | the filler of the universal parallel pair over P_{n+2}(C) | follows from rows 5 and 8 (finite limit) and INIT for ‖A‖_n (row 11) | this thread (to write out) |
| 7 | Heads: Inv projections, trinit_Δ, trpd_{Γ′} (§5) | as DES; T-init and O-pd witnesses | DES under row 4. (T-init) and (O-pd) are **[paper]** spec §9.1 (F10d) | this thread (check T-init's soundness reference) |
| 8 | BREP: form, leg, cone, intro, β, η, higher (C1)–(C4) (derived except (C2), `chosen-cells.md` §3), mark (§6) | ∀Δ.Φ := Φ evaluated at the initial model μΔ, i.e. the limit over Mod(Δ) of Φ; for Φ = X it is μΔ | Φ = X: **[cited]** Adámek–Rosický, spec §9.3 Semantics. *(Corrected by the check: this covers existence of μΔ only.)* **β for an open body: [sketch, checked twice]** by Theorem R (§21); was open over L (review §§1, 3). General Φ and the higher clauses (C1)–(C4): **[open, to check]** | semantics: this thread. Syntax (S52(b…)): "Encode BREP at general diagrams" |
| 9 | Instances of BREP: lim, colim, ⟦Γ⟧, ⊗, residuals (§6, §8) | lax limits, oriented colimits, free objects, Campion's Gray tensor and its closures | lim: Loubaton's lax completeness + B17 **[paper]**; colim: Theorem A′ **[paper]**; ⟦Γ⟧: free-objects-proofs §4.2; ⊗/\: Campion 2311.00205 **[paper]**. That BREP's reading of each *is* that object is spec §§6–8 at argument level | relative to row 14 for ⊗, I and the residuals (review §4); `couni` and the colimit heads: `limits-free-soundness.md` §12.2 |
| 10 | FULL, SUB (§6, §6.9) | full sub-object on a property of points; wide sub-object by invertibility profile | **[argument]** Theorem M §10, in ∞Cat^coind; in any oriented category with enriched disk tensors, relative to (E_FULL)/(E_SUB) (existence of the representing objects), `marks-soundness.md` §10.6 | existence of (E_FULL)/(E_SUB) in models other than ∞Cat^coind: this thread |
| 11 | INIT (derived from BREP, B.1) | initial models for limit-preserving accessible targets | **[cited]** Adámek–Rosický; Kerodon 9.4.9, 9.5.1–2; spec §9.3. **Correction (2026-12-22, §34.5):** this needs the source of every `inv`-marked operation to satisfy the target condition. Without that, Δ = (X, d : A → X inv, p : ⊤ → X) has no initial model, and the rule is unsound. Repaired in spec §9.3 and the native checker (PR 1483): the source of an `inv` operation satisfies the whole target condition, read over the target's base, and multimap entries are not marked `inv`. Row 11 is stated under this hypothesis. **Second correction (2026-12-22, revised):** sorts over bases are allowed only over fixed bases. The signature is built together with its base model, with one clause per mark (spec §9.3, PR 1532; existence proof in `reviews/signatures-by-construction-2026-12-22.md` §1, independent check requested). The earlier rule (BASE) is withdrawn: its theorem failed for dependent bases and for marks other than inv. In the gluing (§34.10), the base model is the displayed terminal algebra. The displayed version of the gap-mark and `ps` clauses is still to be written (owned here) | this thread (row DESC/INIT) |
| 12 | DESC₀, DESC_{k+1} (cocartesian θ), DESC-univ, DESC-tr (on all maps); heads glue, gp, DESC_k fillers (§7) | gluing of GH cocartesian fibrations over oriented colimits | see §2 below | this thread |
| 13 | CF-L's marked clause (ε^♮ inv) | the counit of the marked adjunction is invertible | **[argument]** Theorem M part 4 relative to row 12 | — |
| 14 | Multimap judgment, planar substitution, GB-cut/dcut (§8) | lax multimaps (Gray tensor of inputs) | **[argument, checked 2026-12-22, `reviews/multimap-interpretation-2026-12-22.md`]**, relative to rows 9 and 11, for the kernel where planar substitution is a term former: interpretation clauses in `chapter8-brep.md` §3.6 (⟨S⟩ as the left-bracketed Gray tensor, multimaps as cells of 𝒱(⊗S, T), GB-cut/dcut derived by Lemma R); ccoh's C′ (a)(b) in `residuals-unary.md` §10 except multi-slot (P2) outputs. A strict rectification would be needed only if planar substitution were judgmental. Gap marks and \ᵐ hold semantically, with their encoding still open | "Settle chapter 8's multimap judgment" (S40) |
| 15 | Chapter 8's inv clauses A1, C1′, (a′); gap marks (§8) | I → ⊤, A ⊗ W → A × W localisation, κ_n | A1, (a′): **[argument]** Theorem M §4; C1′: **[paper]** (Campion cube density, spec §8 Semantics); gap marks wait on S40 | S40 |
| 16 | Opaque definitions (§5) | interpretation of the body | eliminable by unfolding (S76, Agda given mark stability) | S76: "Build one integrated Agda kernel" |
| 17 | (LAM-inv), (BREP-mark) (added after review §4) | marks of Λ-terms and of the generic model | `marks-soundness.md` §§4.1, 4.4, relative to row 8 | this thread |
| 18 | BREP's carrier `grpd_k` mark (still primitive, S78(a3)) | μΔ lies in Cat_{k−1} | spec §9.1's per-former fact, relative to row 11 | this thread; S78 |
| 19 | Several sorts, sorts over bases (row 8/11 extension) | initial models in a presentable category of carriers | verified INIT answer (any presentable carriers) | this thread |
| 20 | List apices and multimap entries (E1, E2) | ⊗ of a list | `chapter8-brep.md` §§3.4, 3.6 | S40 |
| 21 | h-level clauses T-unit, T-lim, T-hom, T-hom⁻, O-colim, O-init-g | closure of Cat_{k−1} | spec §9.1 Semantics; `marks-soundness.md` §4.3 **[cited/paper]** | — |
| 22 | (MIX-intro) | the mixed comparison | `marks-soundness.md` §4.6; both halves of the citation supplied (§2 there, F1 and F1⁻) | "Get the groupoid core by comprehension" |
| 23 | (LOC-fib), spec §9.2 (added 2026-12-22, PR 1446) | fibrewise localisation of a cocartesian fibration at a vertical transport-stable 1-cell marking: q_L : Loc_w(G) → C in Fib(C), with the unit a map of Fib(C), and base change along **every** a : X → C commuting with localisation (comparison inv) | **[argument, two checked proofs]**: Theorem LOC (`universe-classifiers-higher.md` §13, via straightening) and the answered Θ-space proof (without straightening). The base-change line along all maps is the strongest clause: in Theorem K it is the cited statement; the coinductive transfer (§22, (P)) applies because localisation is a colimit and base change along any map in 𝒱 preserves the units' ∞-surjectivity | "Extend classifiers and fibration colimits" (rule); this thread (Theorem K, C5⁺) |

**Differences from the old table (`limits-free-soundness.md` §3.3):**
- The old "⟦Γ⟧, lim, colim, ⊗" rows are now *instances* of BREP. Their soundness splits into the soundness of BREP's rules (row 8) and the identification of each instance with the intended universal object (row 9).
- New rows: FULL and SUB (10), the datum forms of grpd_k, linv_p and trunc n (5, 6), DESC-tr on all maps (12), the multimap judgment (14), and opaque definitions (16).
- The old uniform side-condition row (D-gen) is moot under two-tier L, and so is L-×, which is now the gap-marked C1′ (row 15).

## 2. The DESC and INIT rows (this thread)

### 2.1 DESC (row 12)

Read Fib(S) as Gepner–Heine cocartesian fibrations over S (CF-L is their notion, spec §9.2), and Desc^μ(Γ; γ) as the partially lax limit of the Fib(γ(x)), computed from the Gray cylinder.
- **DESC₀ and DESC_{k+1} for cocartesian θ.** Straightening over oriented colimits: Fib(colim^μ_Γ γ) is the partially lax limit of Fib(γ(–)) on cocartesian maps and their cells, at every level. This is round 2, Q3, of the lax-straightening answer (descent for right morphisms with strong cone comparisons), verified and independently checked. Gepner–Heine Col Def. 3.3.6 with Thms 1.8.1–1.8.2 and Cor. 1.8.4 give the mapping objects. (Thm 3.4.6, cited here before, is about the cartesian-weighted lax colimit.) **[cited, verified]**. The restriction to cocartesian θ, with cocartesian components and invertible comparisons, is exactly the spec's clause (R1 of the round-2 check).
- **DESC-univ.** Base change along a cocartesian fibration preserves pseudo colimits. Cocartesian fibrations are exponentiable (Gepner–Heine Col Thm 4.7.3), so pullback is a left adjoint. **[cited]**
- **DESC-tr.** Verified soundness answer, `conjectures/answered/universe-free-descent-and-initial-models-2026-11-21.md` Q1(c), including maps (spec §9.2, S64(a′)). **[cited, verified]**
- **The heads glue^μ_Γ, gp^μ_Γ and the DESC_k fillers.** Under C′ (a), each needs a filler at each point. Take the glued fibration given by straightening, together with its cocartesian structure. CF-1's ℓ^♮ and its unit exist because GH fibrations have marked lifts, and the CF-hom tower exists by GH Def. 3.2.3. The fillers of DESC_{k+1} are the inverse of the equivalence at the given θ. Their declared marks (invertible R_μ comparisons, ε^♮ `inv`) hold because those maps are equivalences. **[argument, from the citations]**
- **What DESC does not claim.** There is no all-map DESC_{k+1} at partially lax μ (false: the Gray square and the triangle). The mixed all-map form is not a rule (`dj-over-l.md` §16.10).

**Status of row 12:** sound at citation level, every source verified or checked. *Remaining:* (i) write out that S_L(Y)'s points over Desc^μ are exactly the 𝒱-points of the partially lax limit. This is the same transfer as for lim (row 9): Desc^μ is a finite limit context computed by chapter 5's cylinder. (ii) For k ≥ 1, the DESC_{k+1} fillers are cells of Fib(S) read componentwise (spec §9.2), and their component on the CF-hom data must be the mate. That is GH's statement that maps of fibrations preserve the lift structure. Both are routine.

### 2.2 INIT (row 11)

INIT is derived from BREP at Φ = X (Prop. B.1), so its soundness is BREP's at Φ = X. **Semantics (spec §9.3):** for a context Δ positive in X, with targets limit-preserving and accessible and sources accessible, the forgetful functor Mod(Δ) → 𝒱 creates limits and is accessible, so Mod(Δ) has an initial object (Adámek–Rosický 1.66/2.48; Kerodon 9.4.9, 9.5.1–2 for ∞-categories), extended to finite contexts with cells. INIT-J1 is existence of the map to each model, and INIT-J2 is uniqueness with cells, i.e. initiality in the lax hom (spec §9.3, Theorem L of `marked-init.md`). **[cited]**

*Remaining:* (i) the citation is for presentable ∞-categories. It needs to be stated for 𝒱 = ∞Cat^coind with lax homs: Mod(Δ) is an (∞,ω)-category, and initiality must hold in the lax hom at every level. `marked-init.md` gives the comma argument for cells, and the higher levels need the same argument iterated. (ii) **The positivity check must imply the semantic hypotheses.** Targets built from X, ⊤, Hom, cotensors by X-free objects and finite limits preserve limits. Sources "any accessible covariant operation" requires every kernel term to define an accessible functor of X, which needs (C) below.

## 3. Combination: Proposition C′ extended (the main new step)

Proposition C′ (`limits-free-soundness.md` §10.1, §12.3) interprets *heads* by pointwise choice of fillers, in a well-founded head order. Since §12.3 the kernel has gained formers that C′ does not cover:

1. **Binding formers (BREP, FULL, SUB).** These bind an object context Δ (or a point x : ⊤ → L) and form an object from the *whole family* of interpretations of Δ's types as the bound variables vary. Pointwise choice is not enough. To form Mod(Δ) and its initial object, the interpretation of an open object term t(X) must be a **functor** of X, i.e. it must act on cells X → X′, coherently. C′'s choices f_op(a), made independently per point a, give no such action. Positivity's "covariant source" is then not even meaningful semantically. **This is the main gap.**
   - *Proposed fix (C″).* Interpret every term over a context Γ by its value at the **generic point** of Γ, i.e. as a map out of the representable y(Γ) in S_L(Y)'s presheaf category. Choose fillers *once, at the generic point of each arity*, and get every other point by substitution. Then a term over (X : ⋆) is a map y(X : ⋆) → X(⋆), and since S_L(Y)(X : ⋆, X′ : ⋆, f : X → X′) contains the generic cell, the action on f is the interpretation over the larger context. With strict substitution this is functorial on the nose for composable strings, because the context (X₀ → X₁ → X₂) restricts to both. Higher coherence comes from the contexts of all pasting shapes in the ⋆-variable: Θ-shaped object contexts give an Θ-indexed family, i.e. a functor out of the free ω-category on the bound sort, read through S_L's nerve. This is how S_L interprets CaTT terms already, and C′'s recursion goes through unchanged if "point" is replaced by "generic point".
   - *What must be checked:* (a) that a filler chosen at the generic point of a head's arity, transported by substitution, is still a filler at every point (yes, by strict substitution, since types are stable); (b) that heads with object outputs (lim, colim, ⟦Γ⟧, glue) give *functorial* object assignments, because the universal object is functorial up to coherent equivalence, and choosing at the generic point of the diagram context makes it strict; (c) that Mod(Δ) built from these functors is the semantic category of models. Owner: this thread.
2. **The multimap judgment (S40).** A fifth judgment form, with planar substitution. C′ needs a multimap version: multimap terms are interpreted as cells of 𝒱(X₁ ⊗ … ⊗ Xₙ, Z), and planar substitution is composition. S40 is owned by "Settle chapter 8's multimap judgment". The theorem needs from it only the interpretation clause and soundness of cut and dcut, plus the gap marks under C′.
3. **DESC.** Now in head form (S41(b) closed: glue^μ, gp^μ and the DESC_k fillers are named heads). Covered by C′ given §2.1.
4. **Opaque definitions.** Interpreted by unfolding (row 16).

**The dependency order.** C′'s rank (§12.3: rank = 1 + the maximal rank of the heads in arity and output type) extends to binders. A binder occurrence ∀Δ.Φ gets rank 1 + the maximal rank of the formers occurring in Δ and Φ. Then:
- BREP's instances (colim := μ(Cocone), ⟦Γ⟧ := μ(Δ_Γ), ⊗ := μ(X, m : (U, V ▸ X))) are BREP terms whose Δ mentions earlier formers only. Cocone(Γ; X) mentions Γ's diagram, and the multimap entry m mentions U and V. So the order stays well founded.
- *One cycle to rule out.* ⊗ is defined by BREP over a multimap context, and the Gray cylinder used by DESC's Desc^μ and by BREP's higher clauses (C1)–(C4) ("Λ on cells via W ⊗ Dᵏ") uses ⊗. So (C1)–(C4) at a term of rank r use ⊗ applied to W and Dᵏ, where W has rank ≤ r and Dᵏ = ⟦Dᵏ⟧ has rank 1. ⊗ itself is a BREP instance of fixed small rank (its Δ is (X, m)). There is no cycle, provided (C1)–(C4) use ⊗ only at already-interpreted arguments. They do, by their statement.
- Marks: Theorem M is proved by a simultaneous induction with C′ (marks-soundness §7), so the order includes marks at the same rank.

## 4. C5⁺ (spec §8.5): ownership and next step *(superseded: §10 is withdrawn, see §15)*

C5⁺: for every pasting context Θ, every cell of ⟦Θ⟧ in the whole kernel is the image of an L-term over Θ, up to invertible cells. Its non-collapse half is proved under L in the strict Gray model 𝔖. Its weak half is C5a's argument (`limits-free-soundness.md` §3.4, Proposition C5w), which needs Theorem K (an interpretation in S_L(∞Cat) with ⟦Θ⟧ := Free_∞(Θ)) plus (U) (verified). The ledger row C5 is closed, and C5a has no open row. So **C5⁺ is unowned, and this thread takes it.** Plan: once §3's fix is in place, re-run Proposition C5w for the whole kernel. Its one extra point is the review check "⟦t[η]⟧ is literally e(t)". Under C″ this holds, because the coherence fragment is interpreted by S_L's own structure at the generic point.

## 5. Open items (all owned)

| Item | Owner |
|---|---|
| §3.1: C″, generic-point interpretation for binders (written out §6; needs check) | this thread |
| §2.1 (i)–(ii), §2.2 (i)–(ii): DESC and INIT routine transfers (written out §8–§9; need check) | this thread |
| Row 8: BREP for general Φ and (C1)–(C4), semantically (§12; Lemma S to write out) | this thread (semantics); "Encode BREP at general diagrams" (syntax) |
| Row 6: trunc n as a datum (§13, argument level) | this thread (check pending) |
| Row 14/15: the multimap judgment under C′ (S1′ done at argument level; multi-slot (P2) outputs and S1 rectification open), gap marks | "Settle chapter 8's multimap judgment" (S40) |
| Row 5: grpd/linv data | "Derive groupoid marks from the core" (S78) |
| Row 16: opaque definitions | "Build one integrated Agda kernel" (S76) |
| C5⁺ (re-run §10; conditional on Theorem K) | this thread |

## 6. C″ written out (sketch, 2026-12-22)

**Setting.** X = S_L(Y) is a presheaf on the category of marked kernel contexts that sends context extensions to (strict) pullbacks, with strict substitution. Write y(Γ) for the representable, ⟦Γ⟧_X := X(Γ) for the points of Γ, and γ_Γ ∈ X(Γ) for the **generic point**, i.e. the point corresponding to the identity of Γ under the interpretation of Γ's variables.

*Caveat on γ_Γ.* X is not the syntactic presheaf, so "generic point" means the following. Interpret the variables of Γ as the universal family over the object X(Γ) of 𝒱-diagrams of shape Γ. That is, X(Γ) is itself (the object space of) an (∞,ω)-category, Fun(Free_∞(Γ), 𝒱) on objects, and the generic point is the tautological diagram over it. Terms over Γ are then interpreted as **cells over X(Γ)**, i.e. as natural families, not as functions on a set of points.

**Definition (C″).** By recursion along the rank order of §3, assign to each head or binder instance h with marked arity (Δ, μ) and output type B a cell ⟦h⟧ of type ⟦B⟧ at the generic point of (Δ, μ), i.e. a section over X(Δ, μ) of the family ⟦B⟧. A term h[σ] over Γ is interpreted as ⟦h⟧ ∘ ⟦σ⟧, where ⟦σ⟧ : X(Γ) → X(Δ, μ) is the substitution map.

**Why this repairs C′ for binders.** An open object term t over (Γ, X : ⋆) is now a functor X(Γ, X : ⋆) → X(⋆) over X(Γ). Since X(Γ, X : ⋆) ≃ X(Γ) × 𝒱 (context extension by an object variable is a pullback), t is a functor 𝒱 → 𝒱 in the bound variable, parametrised over Γ. So "covariant", "accessible" and "limit-preserving" are meaningful, and Mod(Δ) is the 𝒱-category of models built from these functors. BREP's interpretation ∀Δ.Φ := lim over Mod(Δ) of Φ (= Φ(μΔ) when an initial model exists) is then a section over X(Γ), as needed.

**What has to be proved.**
1. *(Sections exist.)* For each head, a section of ⟦B⟧ over X(Δ, μ) with the declared marks. For heads with a universal property (lim, colim, glue, the universal-property fillers), choose the universal object functorially. The universal object is unique up to contractible choice, so a section exists by the usual "contractible fibres admit sections" argument (a trivial fibration has a section). This is where pointwise existence (C′ (a)) is upgraded: **pointwise existence plus contractibility of the space of choices gives a section**. For coherence heads it is S_L's own structure. *Caveat:* fillers that are not unique, such as the DESC_k fillers' choice of inverse, are unique up to contractible choice too (inverses of equivalences). Heads whose fillers are *not* contractible need a section from another source. In the current head table every head's filler is contractible (universal properties and inverses); this should be checked head by head.
2. *(Strict substitution.)* ⟦h[σ][τ]⟧ = ⟦h⟧ ∘ ⟦σ⟧ ∘ ⟦τ⟧ = ⟦h[σ ∘ τ]⟧, on the nose, since composition of maps is associative. This is C′'s argument with "functions on points" replaced by "maps out of X(Γ)".
3. *(Marks.)* Theorem M's readings are properties of cells, so they hold for a section iff they hold pointwise. C′ (b) transfers verbatim.
4. *(Binders.)* Positivity ⇒ the semantic hypotheses (targets limit-preserving, sources accessible), by induction on the positivity derivation, now meaningful because terms are functors. BREP-intro, β and η are the universal property of the limit over Mod(Δ). FULL and SUB are sub-objects defined by properties, so they are sections by step 3.
5. *(The generic point exists.)* X(Γ) as an (∞,ω)-category with the tautological family: for Γ with only object and cell variables, X(Γ) ≃ Fun(Free_∞(Γ), 𝒱)^{core-on-objects}. Since S_L(Y) is algebraically fibrant with strict substitution, this is a strict presentation (Theorem L, B.3).

**Status.** Sketch. Step 1's "contractible choices" has to be checked for every head (task below), and step 5 needs Theorem L's construction to give X(Γ) as an (∞,ω)-category and not only as a set of points. This is the part an independent check should look at first.

**Head-by-head contractibility (step 1), first pass.**
- coh: S_L's structure, no choice.
- Inv projections t⁻ˡ, t⁻ʳ, λ, ρ: **contractible only as a package** (correction from the marks thread, 2026-12-22). With the inverse fixed, the λ cells form an Aut(1)-torsor. Only the whole DES tower is contractible (Map(ℰⁿ, B) ≃ Map(Dⁿ⁻¹, B) on the invertible components, `marks-soundness.md` §2 F1). So the section is chosen once for the whole package, and every projection is read off it. Choosing λ or β separately breaks the induction.
- trinit_Δ, trpd_{Γ′} (T-init, O-pd witnesses): witnesses of truncatedness, i.e. a filler of a parallel pair in a truncated object. The space of such fillers is contractible precisely because of truncatedness.
- colim, cocone components, couni: universal, so contractible.
- LIFT with its β (and likewise every head with β/η witnesses): contractible as the pair (lift, β), not β alone. Chosen jointly, as above.
- **Rule for step 1.** Group the heads into *packages*: a universal datum together with all its witness cells. Choose one section per package. Point-space precision for the core is `marks-soundness.md` §10.5 Lemma R1. There, P(Γ) is built as iterated Kan fibres of Map^r(F Dₙ, Y) → Map^r(F ∂Dₙ, Y), Sol → P(Δ_h) is a trivial fibration, and fillers are vertex values of its sections. Step 5 extends this from the core to Fun(Free_∞(Γ), 𝒱), the non-invertible action that binders need. R1 does not cover that part.
- glue^μ, gp^μ, CF-L structure, DESC_k fillers: equivalences of fibration categories (§2.1), so contractible.
- BREP's comparison cells (β, η, cone): universal, so contractible.
- **Opaque definitions:** no choice, interpreted by their body.
So every current head has contractible fillers. *Owed:* the same check for chapter 8's corollas (S40).

## 7. Confirmations from the BREP syntax thread (2026-12-22)

- **No recursion through BREP at a higher rank in (C1)–(C4).** In `Binder/BrepCoh`, (C1)–(C3) are cells whose arguments are already-formed terms (W, c, g, h, σ, τ and their morphisms), and whose types use only Λ, β, η and the cone at the same Δ and Φ, plus coherences. No ⊗ occurs. (C4) is not encoded. It is the same clauses with W ⊗ Dᵏ in place of W (`binder-representability.md` §B.1 step 5), where W lies over Γ alone and Δ and Φ are unchanged. So §3's dependency order holds.
- **The source forms.** These are sorts X_i, Δ-free types, and (through the SrcO oracle, S77) limits, lists and cotensors or residuals built from sorts. Every one is covariant by construction, and no accessibility rank is fixed. Each of these source forms is accessible in 𝒱: finite limits, cotensors by fixed objects, and lists, which are a countable coproduct of finite products. So §2.2 (ii) holds for the encoded source class, with every source ℵ₁-accessible.

## 8. DESC: the two transfers (§2.1 (i)–(ii), 2026-12-22)

**(i) Points over Desc^μ are the 𝒱-descent data.** Desc^μ(Γ; γ) is a *context*, not an object: the kernel never forms Fib(S) as an object of 𝒱, so no size question arises. Its entries are finitely many per generator of Γ: the cylinder entries of Γ ⊗ D¹ with end γ, the CF-L structure of each p_x (CF-1, the CF-hom tower, CF-wh), and the `inv` marks on the comparisons over marked arrows. By C″ (§6, step 5) and context extension as pullback, a point of Desc^μ(Γ; γ) in X is an iterated pullback in 𝒱, one stage per entry. This is the cell-attachment formula of B17 (`limits-free-soundness.md` §4) with the Gray cylinder Γ ⊗ D¹ in place of the cone shape. B17's inputs 3–4 (Gray templates present Campion's tensor; cylinder lifts are the ∞-cylinders) are exactly what is needed, since the cylinder entries are those templates. So the points are diagrams Γ ⊗ D¹ → 𝒱 with end γ, Gepner–Heine cocartesian structure on each transversal map (CF-L ⇔ GH, row 13), and invertible marked comparisons by Theorem M. That is GH's partially lax descent datum (Def. 3.3.6), and its k-cells are the k-cells of the same pullback at level k, i.e. Gray cylinders, matching spec §9.2's reading. **[argument, from B17 and row 13]**

**(ii) The DESC_{k+1} fillers on the CF-hom data are the mates.** A k-cell of Fib(S) is read componentwise (spec §9.2): a map of total spaces, its CF-1 component and its CF-hom components. For cocartesian θ the components are GH cocartesian functors. GH's cocartesian functors preserve cocartesian lifts up to contractible choice, and the CF-hom tower is determined by the lifts (the fibred hom over a base arrow f is the hom out of the chosen lift of f). So the CF-hom component of the glued map is forced by its total-space component, as the mate of the lift comparison, and it is invertible since θ is cocartesian. The filler chosen in C″ step 1 (the inverse of the R_μ equivalence) therefore has these components automatically. **[argument]**

**Row 12 status:** sound at argument level, from cited and verified sources. Remaining: the independent check.

## 9. INIT: the two transfers (§2.2 (i)–(ii), 2026-12-22)

**(ii) first: positivity implies the semantic hypotheses.** With C″, every open kernel term in a sort variable X is an (∞,ω)-functor 𝒱 → 𝒱 over its parameters.
- *Targets* are built from X, ⊤, Hom between sorts, cotensors by X-free objects and finite limits. Each preserves limits, since limits commute with limits and Hom, cotensors and finite limits are themselves limits. Each is ℵ₀-accessible on objects, and κ-accessible at every hom level for κ = ℵ₁.
- *Sources* are the encoded forms of §7: sorts, X-free types, finite limits, lists and cotensors or residuals of sorts. All are covariant by construction and ℵ₁-accessible (lists are a countable coproduct of finite products).
- 𝒱 = ∞Cat^coind is presentable: it is an accessible localisation of the inductive (∞,ω)-categories, which is presentable (Goldthorpe, arXiv:2307.00442; Loubaton's (∞,ω)-categories, arXiv:2307.11931). **[cited; to confirm the exact statement]**
Then Mod(Δ) is a limit of accessible ∞-categories along accessible functors (one inserter and one equifier per operation and law, exactly as in the 1-categorical construction), so it is accessible (Lurie HTT 5.4.6.6). The forgetful functor to 𝒱^{sorts} creates limits, because targets preserve them. So Mod(Δ) is presentable and has an initial object (Adámek–Rosický 2.48 in its ∞-form, HTT 5.5.2.4 and 5.5.1.1). **[argument from citations]**

**(i) Initiality in the lax hom at every level, under (PW)** (corrected 2026-12-22, §19; INIT-J1/J2 and uniqueness up to invertible cells hold for every positive Δ by the pseudo-limit argument). Let I be initial in the underlying ∞-category of Mod(Δ) and M a model. Show by coinduction that the hom (∞,ω)-category Mod(Δ)(I, M) is contractible.
- *Objects.* Model maps I → M form a contractible space (initiality at level 0).
- *Homs.* For h, h' : I → M, the cells h ⇒ h' are model maps I → M_{h,h'}. Here M_{h,h'} is the comma model (h, h')*[D¹, M] with [D¹, M] the lax cotensor (`marked-init.md`, Theorem L, comma argument). [D¹, M] is a model **only under (PW)** (§19, spec §9.3). Without it the claim fails: for Hom targets with a source mentioning X, Hom_{A/D¹}(cx, cy) has its time reversed relative to [D¹, Hom_A(x, y)], so positive targets do *not* commute with the lax cotensor in general. Sources only need a comparison S([D¹, M]) → [D¹, S(M)], which every (∞,ω)-functor has by acting on cells. That is why C″ (terms are functors, not functions on points) is needed here. M_{h,h'} is a pullback of models along model maps, hence a model.
- So Mod(Δ)(I, M)(h, h') ≃ Mod(Δ)(I, M_{h,h'}), which is again a hom out of I. The coinductive hypothesis applies, and contractibility holds at every level, in the coinductive sense of ∞Cat^coind.
Cells declared *in* Δ may be non-invertible. They live in the models, not in Mod(Δ)'s homs, so they do not affect the argument. **[argument]**

**Row 11 status:** sound at argument level, given C″ and the presentability citation. Remaining: confirm the citation for ∞Cat^coind, and the independent check.

## 10. C5⁺ re-run (2026-12-22)

> *Independent check: the claim does not follow (review §7). What the proof gives is C5-full: if a closed cell t[η] → u[η] is derivable, there is a CaTT term t → u over Θ. The last step proves an equivalence in the model, not a derivable invertible cell.*

**Claim.** Assume Theorem K: every rule of the kernel summary is interpreted in X = S_L(∞Cat^coind) with ⟦Θ⟧ := Free_∞(Θ), by C″. Then for every pasting context Θ, every cell of ⟦Θ⟧ derivable in the whole kernel is, up to an invertible cell, the image of an L-term over Θ. In fact it is the image of a CaTT term.

*Proof.* Proposition C5w's proof (§3.4 and §10.2 of `limits-free-soundness.md`) uses only three things. The first is an interpretation of the derivation in X, and Theorem K gives it for the whole kernel, whatever formers the derivation uses (lim, BREP, DESC, multimaps). The second is ⟦t[η_Θ]⟧ = ẽ(t). Under C″ the coherence fragment is interpreted by S_L's own structure at the generic point, so §10.2's identification holds verbatim. The third is ẽ ∈ W, by (U) and two-out-of-three, and it does not depend on the kernel. Essential surjectivity of ẽ, on 0-cells and then on every hom at prescribed endpoints, gives a CaTT term over Θ whose image is equivalent to the given cell. Under L, CaTT terms are L-terms by restriction along t : 𝕋_L → 𝕋 (r5), so the conclusion holds for L-terms. The non-collapse half is Prop. 5L in 𝔖 (unchanged). ∎

**Status.** [argument], conditional on Theorem K, i.e. on the rows still open in §5. No new hypothesis: C5⁺ adds nothing to E11 beyond Theorem K itself. Spec §8.5's "relative to C5⁺" can therefore read "relative to E11".

## 11. Theorem K: what remains (2026-12-22)

Every row now has an argument-level entry or a named owner. The hypotheses of Theorem K, all owned:
1. C″ (§6), including step 5: S_L(Y) gives X(Γ) as an (∞,ω)-category, not only a set of points (this thread; check requested).
2. FULL and SUB as sections: `marks-soundness.md` §10 ((M3) in families, admissibility is replete; FULL's set S uses R1). Row 5, grpd/linv data (S78 thread). Row 6, trunc n as a datum: argument level (§13).
3. Row 8, BREP for general Φ: argument level (§12), modulo Lemma S written out (this thread). Syntax: "Encode BREP at general diagrams" (confirmed dependency order, §7).
4. Row 14, multimap judgment: S1′ at argument level; multi-slot (P2) outputs and the S1 rectification are open (S40 thread).
5. Row 16, opaque definitions (S76 thread).
6. The presentability citation for ∞Cat^coind (§9).
7. Independent checks of §§1–3 (in progress), §6, §8–§10.

## 12. BREP for general Φ, semantically (row 8, 2026-12-22)

**Interpretation.** Fix Γ, a positive Δ and a cone target Φ = (Θ, θ). By §9, Mod(Δ) has an initial model (μΔ, η_μ), as a section over X(Γ) by C″. Put
  ⟦∀Δ.Φ⟧ := lim_Θ θ[μΔ, η_μ],
the limit of Φ evaluated at the initial model. It exists by row 9 (B17), since θ[μΔ, η_μ] is a finite Θ-diagram in 𝒱.

**Lemma (S, strong naturality of terms).** Let c be a term over Γ, Δ and h : σ → τ a strong model morphism. Then C″ gives a cell c(h) : Φ(h)·c[σ] → c[τ], and it is invertible.
*Proof sketch.* By induction on c. Under C″, c is an (∞,ω)-functor out of X(Γ, Δ), and h is a cell of X(Γ, Δ) whose components at the operations of Δ are invertible ("strong"). Sorts enter c only through Φ(h), which is taken out on the left. Each remaining piece of c(h) is a coherence pasted with h's operation components, hence invertible. The induction uses that every former's action on cells preserves invertibility, which is marks-soundness's Theorem M read in families (the marks thread's §10, (M3) in families). **[sketch]**

**The rules.**
- *BREP-leg.* For a model σ : Δ[A/X], rec_σ : μΔ → A is the unique model map (INIT-J1). Put π_σ := Φ(rec_σ)·ucone. The leg is natural in substitutions of σ, because rec is a section over X(Γ′) by C″.
- *BREP-cone.* For h : σ → τ strong, h ∘ rec_σ and rec_τ are model maps out of μΔ, so they are joined by an invertible cell, unique up to contractible choice (§9 (i)). Applying Φ gives Φ(h)·π_σ ≅ π_τ.
- *BREP-intro.* Given c : Φ(W) over Γ, Δ with W over Γ alone, evaluate at the initial model: c[μΔ, η_μ] is a cone from W over θ[μΔ, η_μ]. Λ_Δ c is its factorisation through the limit.
- *BREP-β.* π_σ ∘ Λc = Φ(rec_σ)·c[μΔ, η_μ] ≅ c[A, σ], by Lemma S at h := rec_σ, which is strong.
- *BREP-η.* Λ(π_{X,Δ} ∘ f) is the factorisation of π_{η_μ} ∘ f. And π_{η_μ} = Φ(rec_{η_μ})·ucone ≅ ucone, because rec_{η_μ} ≅ id (initiality). So the factorisation is f, by uniqueness of factorisations.
- *(C1)–(C4).* Each says the universal property is natural and coherent in W, in the model, and in cells W ⊗ Dᵏ. In 𝒱 the limit represents cones in the lax hom at every level, so 𝒦(W, lim) ≃ Cone(Θ; W) naturally in W (B17 with Loubaton's lax completeness, row 9). The cone cells are J2's cells, which are coherent because Mod(Δ)'s homs out of μΔ are contractible at every level (§9 (i)). The clauses are the components of these two equivalences. As §7 confirms, none of them recurses through BREP at a higher rank.
- *BREP-mark.* At Φ = X_i, the generic model's operations are η_μ's, which carry Δ's marks because η_μ is a model. The object marks of X_i hold of μΔ by (T-init)/(O-init) (row 7).
- *Contractible package (C″ step 1).* The whole datum (limit object, ucone, Λ, β, η, cone cells and (C1)–(C4)) is determined up to contractible choice by (μΔ, η_μ) and the limit. One section is chosen for the package.

**Δ empty** is REP, i.e. row 9 itself. **Θ = D⁰, θ = X_i** is ⟦∀Δ.X_i⟧ = μΔ, i.e. row 11. The schema adds Lemma S and nothing else.

**Row 8 status:** sound at argument level, given C″, §9 and Lemma S. Remaining: write out Lemma S (this thread), and the independent check. Syntax-side coverage stays with "Encode BREP at general diagrams" (BinderLaws, (C4) encoding). Soundness does not need that coverage, because the semantic clauses hold for every Θ.

## 13. trunc n as a datum (row 6, 2026-12-22) [read 2026-12-22, `reviews/kernel-soundness-13-check-2026-12-22.md`: correct with fixes, applied]

Since S74 and S78, `⋆^{≤n}` is notation for the telescope (C, s_C, ε_C, fill_C), with the `grpd_{max(n+1,1)}` datum and a filler, and at n = −2 also a point ctr_C : ⊤ → C (`grpd-datum.md`; `trunc-definable.md` §5). Its soundness splits into three parts.
- *The datum (C, s_C, ε_C^{inv}).* The `grpd_{max(n+1,1)}` cotensor datum: data terms over the lax cotensor, with ε_C marked `inv` (§50, `grpd_k` row). *(Updated 2026-12-22: it was a SUB instance over the k-core in the old kernel.)*
- *fill_C.* A filler of a parallel pair u₀, v₀ over P_{n+2}(C). It is an entry of the telescope, so for a variable C it is given and nothing has to be constructed. The fillers are the sections of r : [⟦D^{n+2}⟧, C] → P_{n+2}(C). If C is n-truncated, r is an equivalence, so their space is contractible, and it stays so over every parameter and every diagram shape. That makes it a contractible package (P1 of `theorem-r-proof.md`). If C is not n-truncated, there is no telescope, by the soundness of (TRUNC-intro) (spec §9.1). So the telescope denotes the property. At n = −2 the same holds for ctr_C, since C ≃ ⊤. Its higher levels are (T-fill), read in `reviews/g11-small-steps-reading-2026-12-22.md` §3.
- *(T-init) and (O-pd)* are lemmas (rows 17 and 18 of §40.3: `truncation-of-initial-models.md`, `rule-replacements.md` Part B, with the SUB steps replaced as in §50).

**Row 6 status:** sound at argument level, relative to rows 4 (marks) and 9 (the limits P_{n+2}(C) and the cotensors) of §1 and the `grpd_k` row of §50. (T-init) uses in addition row 11 and the rows of its own derivation.

## 14. The relational interpretation (after the review, 2026-12-22)

> **Superseded as the statement of record by `theorem-r-proof.md` rev. 3 (PR 2296; checked in PR 2284, repairs T1–T4, T6, T7 applied by its author; T5 by §§47–48 here).** §§14–21 are kept as the history of the argument. Where they differ, the proof file governs:
> - §14.1–14.2 (shapes, models, statement): proof §§0–1. □ is the EZ Reedy category of span cubes, with 𝔼 factors for (Core_J). The diagram objects are Y_J := Y^{NJ} (§48.1, Lemma B), replacing §21 item 3's rectification.
> - §14.3 and §18.2 ((E) and (I) former by former; FULL, SUB, DESC): proof §4, packages P1–P10. In K_A the SUB half of P8 is dropped (§50).
> - §18.3 (DESC in 𝒱^J): P9, with naturality in base change; in Gl, §47 item 2.
> - §18.1 (positivity lemma) and the graph construction: P5 and P6/P6′ with repair T1 (legs through graphs) and T2 (readings).
> - §§18.5–18.6 and §20.1 (strict choices, spines, presentations): proof §3, Lemma S, the single place where contractibility is used, with the strictification step written out.
> - §§20–21 (repairs 1–6; (iii), (v)): absorbed into proof §§4–5; (B) is a composite of chosen cells and (C2) holds by construction.
> - H6 is split (rev. 3): H6a, the interval 𝔼, holds in every model, C included, so **(Core_J) holds in C without restriction**. H6b, extension of `inv` cells to 𝔼, is used only in (CYL-ind) and `conj`, which is §46's scope.
> - Scope in Gl: H3 and H5 for Gl^J are §47. The presentation is §48 with §48.1's repairs (marked gluing, Lemma A, Lemma B, one universe).

This replaces C″ (§§3.1, 6) as the route to BREP-β, following review §3. What survives from §6: contractible packages give sections (one section per package), and marks hold pointwise. Choices are keyed to **semantic data** (review §1). A binder's interpretation at γ is a function of its parameters' values at γ and of the family δ ↦ ⟦c⟧(γ, δ). Strict substitution is then immediate by structural recursion, and no rank on instances is needed.

### 14.1 Shapes and models

Let 𝒥 be the category whose objects are finite products J = K₁ × … × K_m of **spines** K_n = (0 ← r₁ → 1 ← r₂ → … → n), n ≥ 1. Its maps are generated by the end inclusions J → J × K at an end of K. 𝒱^J is Fun(J, 𝒱) with strong (pseudo) naturality, and its homs are limits of homs of 𝒱, so they are coinductively complete. The ends E(J) are the objects with no non-identity arrow out of them.

Three facts, each a short computation **[proved here, sketch]**:
1. **Evaluation at an end** e preserves every former pointwise: limits, colimits, ⊗, the internal homs (no arrow leaves e, so the end over J(e, –) is the value at e), and initial models. The last holds because ev_e has a right adjoint on models, Ran_e, and Ran_e(M) is a model because positive targets preserve ⊤ and limits (`parametricity.md` §6.2).
2. **Identity extension.** The constant functor c : 𝒱 → 𝒱^J preserves limits, colimits and internal homs. For the homs, \[cA, cB](j) is the limit of [A, B] over j/J, and j/J has the initial object id_j, so it is connected and the limit is [A, B]. This holds for every J ∈ 𝒥, spines included. c also preserves initial models, since lim : 𝒱^J → 𝒱 is right adjoint to c and sends models to models (targets preserve limits; sources have the comparison S(lim M) → lim S(M)).
3. **Reynolds' arrow.** At a non-end j, the internal hom of non-constant diagrams is the limit of [A_j, B_j] → ∏_{j→j'} [A_j, B_{j'}] ← ∏ [A_{j'}, B_{j'}], which is a finite limit of kernel formers.

**Presentations.** Choose algebraically fibrant presentations Y_J with maps ∂_J : Y_J → lim_{J' ⊂ ∂J} Y_{J'} that are fibrations and preserve the chosen fillers strictly. Here ∂J is the diagram of proper end faces of J. Proceed by Reedy induction on the number of spine factors. A filler package at J over given choices on ∂J exists, because the space of packages over fixed boundary choices is the fibre of a map between contractible spaces, hence contractible. Theorem L then interprets the coherence fragment in each S_L(Y_J), with strict restriction to faces. **[sketch; to write out: the Reedy structure on 𝒥 and the matching maps, item (v) below]**

### 14.2 The statement

**Theorem R (target).** By structural recursion on terms, every term t over Γ has an interpretation ⟦t⟧_J at every J-point of Γ, for every J ∈ 𝒥, such that:
- **(E) strict at the ends:** restricting ⟦t⟧_J to an end face gives ⟦t⟧_{J'} on the nose;
- **(I) identity extension:** at a point constant along a spine factor K, ⟦t⟧_{J×K} ≃ c_K ⟦t⟧_J, over the ends;
- **(B) BREP-β at J:** for every binder instance whose body c lies over Γ, Δ, and every J-model σ, Φ(rec_σ) ∘ ⟦c⟧_J(μΔ_J) ≅ ⟦c⟧_J(σ).

*Proof of (B) from (E) and (I) at J × Λ.* Here Λ = K₁ is the span. The graph Gr(rec_σ) = (μΔ_J ←1– μΔ_J –rec_σ→ σ) is a (J × Λ)-point of Δ, because rec_σ is strong and the sources act pointwise on spans with constant parameters (the positivity lemma, item (iv)). Γ's point is constant along Λ, and W lies over Γ alone, so by (I) ⟦W⟧_{J×Λ} ≃ c_Λ ⟦W⟧_J. So ⟦c⟧_{J×Λ}(Gr) is a cone from the constant diagram on W to Φ_{J×Λ}(Gr), whose legs are Φ(1) and Φ(rec_σ). Its apex component c_r : W → Φ(μΔ_J) comes with leg cells c_r ≅ ⟦c⟧_J(μΔ_J) and Φ(rec_σ) ∘ c_r ≅ ⟦c⟧_J(σ), by (E). Composing gives (B). The body c is a proper subterm of the binder, so the recursion is on terms and well founded. The shape grows from J to J × Λ, but no induction on shapes is used, which is why every J is handled at once. ∎

### 14.3 Former by former, for (E) and (I)

| Former | ⟦–⟧_J | (E) | (I) |
|---|---|---|---|
| coh | S_L(Y_J)'s structure | strict by the presentations of §14.1 | c is a map of CaTT models |
| lim, colim (any marking) | pointwise | fact 1 | fact 2 |
| ⟦Γ⟧, η, ⟨–⟩ | c(Free_∞(Γ)) | trivial | trivial |
| DES, inverses | pointwise | fact 1 | fact 2 |
| ⊗ (and the multimap judgment, row 14) | pointwise | fact 1 | fact 2 |
| \, / | the internal hom of 𝒱^J (Reynolds' arrow at non-ends) | fact 1 | fact 2 |
| INIT, μΔ (several sorts, over bases) | the initial model in 𝒱^J; over a non-constant parameter point the apex is INIT over a base (`parametricity.md` §6.4) | fact 1 | fact 2 |
| BREP: ∀Δ.Φ, π, Λ, β, η, cone, (C1)–(C4) | lim Φ_J(μΔ_J), legs Φ(rec), Λ by factorisation, β by (B) | facts 1 and limits | facts 2 and limits |
| FULL, SUB | **over the ends** (review §3): Full's apex is the full sub-object of L_j on the points x with c_j(x) marked, and SUB likewise with the profile at j | evaluation preserves marks | at a constant point the apex is Full itself |
| DESC₀, DESC_{k+1}, DESC-univ, DESC-tr | pointwise. A fibration in 𝒱^J is a J-diagram of GH cocartesian fibrations with cocartesian transition functors; gluing is pointwise DESC₀, and gluing the transition functors is DESC₁ at cocartesian θ | fact 1 | the constant diagram of a glued fibration glues the constant data |
| opaque definitions | their bodies | — | — |

**Not covered by this table:** the head-local reification lemma (HR) of `parametricity.md` §6.2 is *not* needed. That lemma is for the syntactic R-translation. Here coherences are interpreted at every j by S_L(Y_J), and the legs are strict restrictions (E), so no track type is needed.

### 14.4 To do (owned here)

- (i) Identity extension, former by former: the table above at sketch level; FULL, SUB and DESC need writing out.
- (ii) DESC in 𝒱^J: that pointwise gluing with cocartesian transitions is DESC in 𝒱^J, at every level.
- (iii) Spines: the coherence of β with composition, as in (C1) and (C3). This is (B) over K₂ for a composable pair rec_τ ∘ h, compared with the graph of the composite.
- (iv) **Positivity lemma.** Every admitted source and target (the spec's grammar, which includes colimits and ⊗ with X, as well as §7's encoded forms) is a functor on strong J-model morphisms. It is accessible, targets also preserve limits, and its values are the chosen interpretations. Only the grammars matter, not arbitrary terms (X\∅ is not a source).
- (v) The Reedy presentations of §14.1.

**Status of row 8:** BREP-β over L is **open**, reduced to Theorem R, with the proof of (B) written above. Everything else in row 8 needs only μΔ and limits.

## 15. C5⁺ after the review: withdrawn as a corollary; gluing plan

§10 is withdrawn (review §7). What Theorem K gives is **C5-full**: a derivable closed cell between CaTT terms t[η], u[η] yields a CaTT term t → u. This holds for the whole kernel, including its non-collapse half, since soundness in X with ⟦Θ⟧ = Free_∞(Θ) is enough. The review's counterexample to the inference rules out anything more from soundness alone. Adding a bare constant k : ⊤ → ⟦D¹⟧ keeps every input but makes "k is derivably connected to an endpoint" false.

**Wording.** C5⁺ says *CaTT terms over Θ*, equivalently L-terms in the single hom 𝒦(⊤, ⟦Θ⟧). "L-terms over Θ" is false at Θ = D² ∨₀ D², because the reverse interchanger is a cell of ⟦Θ⟧. Spec §8.5 and S40.1 are corrected in this PR. Whether S40.1's conclusion ("an L substitution Θ ⊢ σ") still follows from the corrected C5⁺ is for the S40 thread to confirm. **Answered 2026-12-22 (S40 thread, PR 1397):** it does not, and it is false as stated, since for k = 1 and Δ₁ = D² the reverse interchanger is a pure judgment. The corrected conclusion, Σ_oΘ ⊢ σ : Σ_o(Δ₁ ⊗ … ⊗ Δₖ) in the single hom, follows from the corrected C5⁺ by the same argument (`one-sort-closed-structure.md` §2).

**Gluing plan (homotopy canonicity for ⟦Θ⟧).**
1. 𝓕 := the oriented category presented by the closed kernel, with derivable cells. N := 𝓕(⊤, –), valued in CaTT models.
2. Gl := triples (S, X, s : S → N X) with S an object of 𝒱 (more precisely a CaTT model in the image of the nerve) and X an object of 𝓕. Interpret ⟦Θ⟧ as (Free_∞(Θ), ⟦Θ⟧, η).
3. Show that Gl interprets every former over 𝓕. Limits, FULL and SUB are direct, because N preserves limits. INIT needs an initial model over N(μΔ). DESC needs descent in Gl at the cocartesian class. BREP-β needs Theorem R again, over 𝓕.
4. Then a closed cell e of ⟦Θ⟧ is glued: ⟦e⟧ comes with s(⟦e⟧) ≃ e in N⟦Θ⟧, and C5-full's term w has ẽ(w) ≃ ⟦e⟧, so e ≃ w[η] *in 𝓕*. That is a derivable invertible cell.

The repository has this argument for chapter 8 alone (Theorem S40(a)′ part 3). **Status: open, owned here.** If step 3 stalls on INIT or DESC, the general question (homotopy canonicity for free objects in a CaTT-style theory with limits, initial algebras and descent) goes to the outbox under standard 12.

## 16. Corrections to §§2, 8, 9 from the review

- **DESC citations.** Drop GH Col Thm 3.4.6 (it is the cartesian-weighted colimit). The oriented statement is GH Def. 3.3.6 with Thms 1.8.1–1.8.2 and Cor. 1.8.4, plus round 2 Q3 at cocartesian θ. DESC-univ: Loubaton Thm 3.2.3.15 and Cor. 3.2.3.16 (verified, 2026-11-21 answer Q1(a)), with GH Col Thm 4.7.3 as a second source.
- **Transfer to the coinductive theory.** This is to write out, following review §5's sketch: DESC-tr and groupoid bases restrict to complete objects; the classifier of fibrations with complete fibres is complete; and DESC-univ reduces to completion preserving products, then induction on homs. **Owned here.**
- **§8 (i).** C″ is not needed, because points are iterated fibres (`marks-soundness.md` §10.5). The pullback is an inverse limit over CF-hom's tower. B17 was reviewed for unmarked generators only, so a **marked B17** is needed for Desc^μ's marked transversals. **Owned here.**
- **INIT.** Presentability of ∞Cat^coind: complete Θ-spaces with coinductive completeness are presheaves on Θ local for a set of maps (Campion Def. 1.33; ORW Def. 5.25). This settles §9's citation. "INIT-J2 is initiality in the lax hom" is wrong: J2 is uniqueness among strong morphisms, and Theorem L is a derived rule. §9 (i)'s coinduction holds only for Δ whose model structure lifts to the lax cotensor. That fails for sources X ⊗ F, X ⊗ X and cells out of X (review §5). A second check of that claim has been requested, and the side condition for spec §9.3's derived lax clause and Theorem L waits on it. **Owned here, with "Encode BREP β on cells and telescopes".**
- **§9 (ii).** "Every open term is a functor" is false (X\∅) and not needed. Only the source and target grammars matter (§14.4 (iv)). Cotensors by an X-free A are κ_A-accessible.

## 17. Theorem K: hypotheses, revised (replaces §11)

> **Superseded by §51**, which states Theorem K for the kernel on main and lists its assumptions A1–A5. This list is for an older kernel.

1. Theorem R: `theorem-r-proof.md` rev. 3, argued, checked with repairs applied (PR 2284), with T5 by §§47–48 (§§14–21 are its history); presentations by Reedy induction over the cube category (§21 item 3). This includes BREP-β over L, also at Φ = X.
2. DESC: marked B17 exists (B17-m, closed); transfer to the coinductive theory sketched (§22), relative to Lemmas Q0 (citation to confirm) and Q1.
3. INIT's derived lax clause: the side condition (PW), now stated (§19).
4. Rows 5 (S78), 14, 15, 20 (S40), 22 and gap marks, \ᵐ ("Get the groupoid core by comprehension"), and 16 (S76).
5. Rows 17–19 and 21 (this thread; sources exist).
6. (T-init)'s soundness reference (row 7).
7. For C5⁺ only: (U) (verified), and the gluing argument (§15).

## 18. Theorem R: items (i), (ii), (iv) written out (sketch, 2026-12-22)

### 18.1 (iv) The positivity lemma

**Lemma P.** Let S be an admitted source or target of a positive Δ in sorts X⃗: a formula in X⃗, X-free parameters and the covariant formers of the grammar (finite limits, colimits, ⊗, lists, cotensors [A, –] and lax cotensors by X-free A, Hom_X(x, y)). Interpret S_J on 𝒱^J by the same formula, using 𝒱^J's formers. Then:
1. S_J is a functor on all maps of 𝒱^J, and in particular on strong model morphisms. Each former is a functor in its covariant arguments, and S has no contravariant occurrence.
2. ev_e S_J = S ev_e for every end e (fact 1), and S_J(c M) ≃ c S(M) for constant M with constant parameters (fact 2).
3. **Pointwise along a spine with constant parameters.** If the parameters of S are constant along a spine factor K, then S_{J×K}(M)(j, k) = S_J(M(–, k))(j). The only non-pointwise former is the cotensor, and \[cA, M](k) is the limit of [A, M(k′)] over k/K. k/K has the initial object id_k, so this is [A, M(k)].
4. S_J is accessible, because 𝒱^J is presentable (𝒱 is, by Campion Def. 1.33 and ORW Def. 5.25, and functor categories of presentable categories are presentable) and every former is accessible. If S is a target, S_J preserves limits.
5. S_J(⟦X⃗⟧_J) = ⟦S⟧_J, by structural recursion on S, using the table of §14.3.

*Consequence: graphs are models.* For a strong model morphism h : σ → τ in 𝒱^J, the graph Gr(h) = (σ ←1– σ –h→ τ) is a (J × Λ)-model of Δ. By item 3, the operations act pointwise along Λ, so they are σ's at r and e⁻ and τ's at e⁺. The transition squares are filled by 1 and by h's structure cells, which are invertible because h is strong. The same argument gives Φ_{J×Λ}(Gr(h)) = (Φ(σ) ← Φ(σ) → Φ(τ)) with legs Φ(1) and Φ(h), as §14.2 uses. **[argument]**

*Not needed:* that arbitrary open terms are functors. X\∅ is a term but not a source.

### 18.2 (i) FULL, SUB and DESC: (E) and (I)

- **FULL.** Given L_J and a body c over Γ, x : ⊤ → L, put Full_J(j) := the full sub-object of L_J(j) on those points x for which c_j(x) carries the marks. Transitions restrict. A transition t : L(j) → L(j′) sends x to t(x), and c_{j′}(t x) ≃ t_*(c_j(x)) by the leg cell of (E) at j → j′. That cell is invertible, and marks are replete (R1), so the restriction is well defined. (E) holds by definition, because ends are among the j. (I): at a constant point, L and c are constant, so Full_J is constant on Full. FULL-uni is read over the ends, as in review §3.
- **SUB.** The same, with the invertibility profile at each j. Wide sub-objects restrict along transitions because strong maps preserve invertibility.
- **DESC.** See (ii). (I) holds because gluing is a functor and c is pointwise, so the constant diagram of a glued fibration is the glued fibration of constant data.

### 18.3 (ii) DESC in 𝒱^J

A fibration in 𝒱^J over S is a J-diagram E with each E(j) → S(j) a GH cocartesian fibration and each transition, for s : S(j) → S(j′), a cocartesian functor E(j) → E(j′) over s. Equivalently, it is a cocartesian map of fibrations E(j) → s*E(j′) over S(j) (base change preserves cocartesian fibrations). Products of spines have commuting squares, which give invertible 2-cells between composite transitions, and nothing of higher dimension.
- **DESC₀ in 𝒱^J.** colim^μ γ_J is pointwise (fact 1 and colimits in functor categories). So a fibration over it is, at each j, a descent datum (DESC₀ in 𝒱), with transitions that are cocartesian maps over the pieces (DESC₁ at cocartesian θ, applied to E(j) → s*E(j′)) and invertible square cells (DESC₂ at cocartesian θ). Conversely, descent data with cocartesian transitions glue at each j, their transitions glue by DESC₁, and their squares glue by DESC₂. The two constructions are inverse by the uniqueness halves. So DESC₀ holds in 𝒱^J, and DESC_{k+1} at cocartesian θ follows the same way one level up, using DESC_{k+2}. Since round 2 Q3 gives DESC at cocartesian θ at every k, the induction closes.
- **DESC-univ, DESC-tr.** Pointwise: base change and colimits in 𝒱^J are computed pointwise, and a J-diagram of groupoids is pointwise groupoidal.
- **(E)** is fact 1, since evaluation at an end preserves colimits and base change.
**[argument, relative to row 12]**

### 18.4 What remains of Theorem R

(iii) spines, the coherence of β with composition, and (v) the Reedy presentations. Then an independent check of §§14 and 18.

### 18.5 (iii) Spines: β coherent with composition [sketch, with one new requirement]

(C1) and (C3) need the β cell at τ to agree with the paste of the β cells at σ and at h : σ → τ, up to a coherent invertible cell. Take the K₂-point μ ←1– μ –rec_σ→ σ ←1– σ –h→ τ. Its two apex components give β at σ and the naturality of c along h, and pasting them gives Φ(h)Φ(rec_σ) c(μ) ≅ c(τ). The β cell at τ comes instead from the Λ-point of the composite h ∘ rec_σ ≅ rec_τ. **Comparing the two needs restriction along a non-end map**, from the composite span 0 ← r₁₂ → 2 into a shape that contains K₂ together with an apex r₁₂ over r₁ and r₂. So 𝒥 must contain these *Segal shapes* (spines with their composite apices, i.e. the nerve of the span bicategory truncated at finite stages), and Theorem R needs a property beyond (E):
- **(F)** restriction along every face map of 𝒥 commutes with ⟦–⟧ up to a coherent equivalence (strictly at ends).
(F) holds former by former, by the same facts 1–2 applied to restriction functors with a left or right adjoint on models. Restriction along a face whose complement has no arrow out of it is evaluation-like (fact 1). For the composite apex, the comparison is the pullback of r₁ and r₂ over 1, and positive targets preserve it. **To write out, owned here.**

### 18.6 (v) Presentations [sketch]

𝒥 with face maps is a direct category, since faces have fewer cells. Take a combinatorial model category 𝐌 presenting 𝒱 (complete Segal Θ-spaces with the coinductive localisation, §16), and a Reedy-fibrant 𝒥^op-diagram J ↦ Y_J presenting J ↦ 𝒱^J, with matching maps Y_J → lim_{∂J} Y_{J′} fibrations. Theorem L's algebraically fibrant replacement comes from an algebraic weak factorisation system. Apply it relatively, at each stage over the matching object, by Garner's small object argument in the slice. Then each Y_J is an algebraically fibrant S_L-model, the matching maps are algebra maps (they preserve chosen fillers strictly) and fibrations, and filler packages at J lift those at ∂J. This is what §14.1 asked for. **[sketch; relies on Theorem L's construction being an AWFS, which is how `models-comparison` builds it — to confirm]**

**Theorem R status.** Sketch, with (B) proved from (E) and (I), items (i), (ii), (iv) argued (§18.1–18.3), (iii) reduced to (F), and (v) sketched. Next: an independent check of §§14 and 18, and writing out (F).

## 19. Fold-in: second readings of INIT's lax level and of chapter 8 (2026-12-22)

- **§9 (i) restricted to (PW).** The second reading (`reviews/init-lax-level-second-reading-2026-12-22.md`) confirms review §5, and its scope is broader. Besides sources X ⊗ F, X ⊗ X and cells out of X, it fails for [K, X] and X/P, and for targets Hom_X and [K, X] when the source mentions X. There, Hom_{A/D¹}(cx, cy) has its time reversed relative to [D¹, Hom_A(x, y)], so "positive targets commute with the lax cotensor" is false. A comparison S([D¹, M]) → [D¹, S(M)] does not exist for S(X) = X ⊗ W: at W = M = D¹ it would be a swap reversing the generating 2-cell. So §9 (i)'s coinduction proves the *derived directed clause* under (PW) only (spec §9.3, now stated). **INIT row 11 itself is unaffected**: J1, J2 and uniqueness up to invertible cells at every level use a pseudo limit (the free-loop argument), which exists for every positive Δ. Spec §9.3, `marked-init.md` Lemma 2.1 and Theorem L, and B.1 step 5 now carry (PW) (this PR). (C2) and (C4) at *directed* levels need (PW) too. At invertible levels they are unaffected, and those are the levels the BREP rules state.
- **Lists.** In §7 and §9 (ii), "lists" are input lists ⟨S₁ … S_k⟩, which are Gray tensors, not coproducts of products. They are still accessible, since ⊗ is accessible in each variable.
- **Chapter 8's contractibility (owed in §6).** Review A5 (`reviews/multimap-interpretation-2026-12-22.md`): nest, unit, swap and sc are *not* contractible as stand-alone fillers. They are interpreted by the monoidal structure's own cells, as one package. §6's package rule covers this: the package is the Gray monoidal structure, which is unique up to contractible choice as a whole.
- **Lemma P (§18.1) and (PW).** Lemma P's item 1 ("functor on all maps") is right for *maps* of 𝒱^J, and that is all §14.2 uses (graphs of strong morphisms). It says nothing about lax cotensors, so (PW) does not enter Theorem R.

## 20. Theorem R after its check (`reviews/theorem-r-2026-12-22.md`, 2026-12-22)

The check finds the method right, and BREP-β follows at sketch level after five repairs. They are adopted here. §18.5's property (F) is **withdrawn**: it is false for t = X\X at the composite span, already on the graph of ∅ → 2 → 1, and it is not needed.

1. **Shapes.** 𝒥 now has all **cosieve inclusions** and the **projections** J × K → J, not only end faces. Fact 1 (evaluation-like restriction preserves every former) holds for any cosieve, by the same proof: no arrow leaves a cosieve, so the end over J(c, –) stays inside it.
2. **(E) and (I) as one statement.** ⟦t⟧ is a map of presheaves on 𝒥: restriction along a cosieve (E) or a projection (I) commutes with ⟦–⟧ **strictly**, so constant points take constant values on the nose. This fixes the β cell, which would otherwise depend on a non-unique equivalence in (I).
3. **FULL** evaluates bodies over j/J, which is a cosieve, so 1 covers it.
4. **Lemma P.** The conclusion (graphs of strong morphisms are J × Λ-models) holds for the full grammar, cells out of X included. But item 1 ("functor on all maps") is false for Hom_X(x, y) and for limits over earlier operations. The proof goes along the telescope instead: at each entry, the entry's source and target are formed from earlier entries, and the strong morphism's components up to that entry act on them. This is the review's argument.
5. **DESC in 𝒱^J.** Products of spines do have coherence above 2-cells (for example Λ³). Use DESC at cocartesian θ at every k, as an equivalence natural in base change, in place of §18.3's "nothing above 2-cells".
6. **Spines for (C1)–(C3).** These do not compare general bodies along a composite. If that coherence is wanted, use the reversed face poset of the triangle, whose edges are cosieves, and (E) gives it. §18.5's Segal shapes are dropped.

### 20.1 Strict choices along cosieves and projections (replaces §18.5 and §18.6)

§18.6's Reedy argument no longer applies, because projections and cosieve inclusions together do not form a direct category. Instead:
- Let 𝐌 be a combinatorial model category presenting 𝒱 (§16). Consider Fun(𝒥^op, 𝐌) with the injective model structure, which is combinatorial (HTT A.2.8.2), and the presheaf P : J ↦ 𝐌-power of a fibrant model of 𝒱 by the nerve of J. P presents J ↦ 𝒱^J, and restrictions along cosieves and projections are strict maps.
- Theorem L's algebraic fibrancy is algebra structure for an AWFS generated by the CaTT boundary inclusions. In Fun(𝒥^op, 𝐌), take the AWFS generated by those inclusions tensored with representables 𝒥(–, J). Its algebras are presheaves Y with a choice of fillers at every J, **preserved by every restriction map**. Algebraic fibrant replacement (Garner's small object argument) gives Y ≃ P with that structure.
- Then each Y_J is an algebraically fibrant S_L-model presenting 𝒱^J, and every restriction (cosieve or projection) is an algebra map. So the coherence interpretation commutes strictly with restriction. Contractible packages at J are chosen *in Y*, i.e. as part of the algebra structure, so they restrict strictly too. Constant points take constant values strictly, because restriction along a projection is an algebra map.
**[sketch]** To confirm: that Theorem L's construction is (or can be taken to be) cofibrantly generated by boundary inclusions, so that the tensored AWFS exists. That is how `models-comparison-*.md` builds algebraically fibrant models.

**Status of Theorem R:** (historical; see the banner at §14 and `theorem-r-proof.md` rev. 3) sketch, checked once, with repairs 1–6 adopted and §20.1 replacing (iii) and (v). The checker has asked for a second reader of the review's new §§2, 3 and 6. Remaining here: §20.1's confirmation, then BREP-β over L moves from open to argument level.

### 20.2 Precision on §20.1 (self-check, 2026-12-22)

§20.1's middle step is too quick. Nikolaus's algebraically fibrant objects (the construction behind S_L, `models-comparison-extensions.md` §3) choose fillers *per generator*. In Fun(𝒥^op, 𝐌), with generators 𝒥(–, J) ⊗ j, a choice at J and a choice at J′ are independent, so restriction along J′ → J need not send the one to the other. Algebras for the free monad on a set of maps do not, by themselves, make restriction maps algebra maps.

What the argument actually needs is this. **(AF-nat)** The presheaf J ↦ Y^{N J} (simplicial powers of one algebraically fibrant Y presenting 𝒱) carries algebra structures, one per J, such that every restriction Y^{N J} → Y^{N J′} along a cosieve inclusion or a projection is an algebra map. Two routes:
- *(a) Powers created by the forgetful functor.* If Nikolaus's category 𝒜 is closed under simplicial powers in 𝐌, with U creating them, then J ↦ Y^{NJ} is a functor into 𝒜 and (AF-nat) holds. This is a statement about Nikolaus's monad being simplicially enriched. To check against Nikolaus (2011), "Algebraic models for higher categories".
- *(b) Replace Y^{NJ} by an algebraically fibrant replacement in Fun(𝒥^op, 𝒜).* 𝒜 is combinatorial and Quillen equivalent to 𝐌, so the projective structure on Fun(𝒥^op, 𝒜) exists. A fibrant replacement R of J ↦ F(Y^{NJ}) is a diagram in 𝒜 (restrictions are algebra maps) and is pointwise equivalent to Y^{NJ}. Projections then hold strictly as algebra maps, but "constant points take constant values strictly" holds only for points in the image of restriction, which is exactly how (I) is used.
Route (b) needs nothing beyond what is cited. **Adopted: route (b)**, with (a) as a simplification if it holds. **[sketch]**

## 21. Theorem R after its second reading (`archive/reviews/theorem-r-second-reading-2026-12-22.md`, 2026-12-22)

The second reading passes §§2, 3 and 6 of the first review (Lemma P included) at sketch level, with one correction and one simplification. Both are adopted.

1. **FULL (corrects §18.2).** Full_J(j) is the full sub-object of L(j) on the points x for which c(x) has the marks **on all of j/J**, not only at j. Otherwise transitions can fail to exist. For example, a map A → B can be an equivalence at r and not at an end, and then the transition ⊤ → ∅ would be needed. With the mark required over j/J, transitions restrict because j′/J ⊂ j/J for j → j′. SUB is unaffected.
2. **Shapes (simplifies §§14, 18, 20).** Powers Λⁿ of the single span suffice, with end faces and projections. Then j/J is always an end face, so cosieves reduce to end faces. Longer spines, Segal shapes, the triangle and property (F) are all dropped. Write □_Λ for this **cube category**: the objects are the Λⁿ, and the maps are generated by end-face inclusions and projections.
3. **Presentations (replaces §18.6, §20.1 and §20.2).** □_Λ is an Eilenberg–Zilber Reedy category: projections are degeneracies and end faces are faces, so every cube is uniquely a degeneracy of a non-degenerate root. Take a Reedy-fibrant □_Λ^op-diagram J ↦ Y_J in 𝓜_or presenting J ↦ 𝒱^J. Choose fillers by induction on the non-degenerate root.
   - At a **degenerate** cube, the fillers are the restrictions of the root's fillers along the projection.
   - At a **non-degenerate** J, the faces' fillers are already chosen and agree on shared sub-faces (induction). A lifting problem at J maps to a compatible family of solved problems in the matching object M_J. Since Y_J → M_J is a Reedy fibration and the generator is a trivial cofibration, a filler at J over those solutions exists. Choose it.
   Then every restriction, face or projection, preserves chosen fillers, i.e. it is a map of 𝒜_or.
   **Theorem L needs only this.** S_L(Y) := 𝒜_or(R_L(–), Y) (`models-comparison-extensions.md` §B.3) is an L-model with strict substitution for *every* algebraically fibrant Y, functorial along maps of 𝒜_or. Nikolaus's algebraically fibrant objects are objects with *any* chosen fillers for the generating set, with no further axioms, and their maps are the maps preserving the choices. So no AWFS is needed, and §20.2's route (b) is superseded. Contractible packages are chosen by the same induction. **[sketch; checked in outline by the second reading]**
4. **Three points the second reading makes explicit** (its §2). Semantic data are limited to families with the properties Lemma P gives. Graphs and leg squares are chosen by the same induction. The graph of an identity is not required to be degenerate.
5. **Lemma P without (PW).** Lemma P holds for the full source grammar without (PW). In Lemma P the span only *indexes* a diagram, whereas (PW)'s failure needs a directed interval in a Gray slot. So the two do not conflict.

**Status of Theorem R:** sketch, checked twice. **BREP-β over L: argument level (sketch)**, given the presentations of item 3. Row 8 moves from open to sketch.

**Full proof (2026-12-22): `theorem-r-proof.md` (PR 2270), argued, every cube dimension m and cell dimension k, general Φ, and (Core_J) in §46.3's form; independent check pending.** Structure: □ is EZ Reedy with Y_J := the pseudo cotensor Y^(J), Reedy fibrant; Lemma S (strict sections of a package with contractible solution spaces, with the strictification step written out); packages P1–P9 (fillers, limits, factorisations at W ⊗ Dᵏ, INIT/rec/model cells, ∀Δ.Φ, graphs, u and w at general Φ, FULL/SUB, DESC); (B) as a composite of chosen cells, (C2) by construction; (Core_J) by walking-equivalence factors 𝔼 in the cube category. Inputs beyond the sketches: (a) H2(b), relative lifting of equivalences and Y^(–) right Quillen on poset monos (citation to pin); (b) H6, equivalences extend to 𝔼 with 𝒱^𝔼 ≃ 𝒱, which holds in D and in Gl but not in C at tower-sourced cells, (S-conj)'s scope (§46); (c) inside FULL/SUB bodies, row 10's status ((E_FULL)/(E_SUB) in 𝒱^J).

## 22. DESC: marked B17 and the coinductive transfer (2026-12-22)

### 22.1 Marked B17 already exists

The review asked for a marked version of B17 (§16). It already exists: **B17-m, closed 2026-12-14** (`limits-free-soundness.md` §10.8, application checked by a non-author in §12.1). Under coherent marking, the generators over a marked k-generator are the atoms e ⊗ τ_k. Inverting them is the localization Dⁿ ⊗ (Dᵏ → ℰᵏ), by the verified criterion (`conjectures/answered/lax-functor-invertibility-2026-12-14.md`). So the marked stage is the pullback with ⟦ℰᵏ, H⟧ʳ. Desc^μ's `inv` marks are exactly marked diagram generators of this kind: transversal cells over positive-dimensional variables, and comparisons over marked arrows. So §8 (i) holds with B17-m in place of B17. **Closed** (with the review's precision that the pullback is an inverse limit over CF-hom's tower).

### 22.2 Transfer from the inductive to the coinductive theory [argument, sketch]

> **Checked 2026-12-22 (`reviews/kernel-soundness-desc-gluing-2026-12-22.md` §1): the results hold.** Q1's object step and the DESC-univ argument below have gaps. The review gives short complete proofs, from ORW's ∞-surjective units and their stability under base change; use those.

Write C for Loubaton's (inductive, univalent) (∞,ω)-categories, where the verified DESC sources live, and D ⊂ C for the coinductively complete ones, with reflection Q : C → D (`reviews/kernel-soundness-2026-12-22.md` §5; Cores and localizations of (∞,∞)-categories, arXiv:2603.11005, Cor. 5.31: D is the localization of C at the ∞-surjective maps). Theorem K lives in D, and colim in D is Q(colim in C).

**Lemma Q0 (completion preserves finite products).** The ∞-surjective maps are stable under products with an object, and they are the maps Q inverts. So Q(A × B) ≃ QA × QB. *[cited: arXiv:2603.11005, to confirm the product statement there; otherwise it follows from stability of ∞-surjections under base change, which is their characterisation as a right class]*

**Lemma Q1 (complete fibres over a complete base).** Let p : E → S be a GH cocartesian fibration with S and every fibre complete. Then E is complete.
*Sketch.* By coinduction on homs. Hom_E(e, e′) fibres over Hom_S(pe, pe′), and its fibre over f is Hom_{E_{pe′}}(f_!e, e′) (CF-hom). It is complete, since fibres are complete and homs of complete objects are complete. The base Hom_S is complete. Cocartesian fibrations of homs are again of this shape one level down, so the coinductive hypothesis applies. An ∞-category is complete iff it is (∞,0)-complete on objects and all its homs are complete, which closes the coinduction. The object level holds because an equivalence in E maps to one in S, and it is then a cocartesian lift of an equivalence followed by an equivalence in a complete fibre. **[sketch]**

**DESC₀ in D.** Fibrations in D over S are fibrations in C over S with complete fibres (Lemma Q1). They are classified by functors S → Cat_D, and Cat_D is complete, because its homs Fun(A, B) with B complete are complete. Since Cat_D is complete, Fun(S, Cat_D) ≃ Fun(QS, Cat_D). So, with S = colim_C γ:
  Fib_D(colim_D γ) = Fib_D(Q colim_C γ) ≃ Fun(colim_C γ, Cat_D) ≃ Desc^μ_C(γ; complete fibres),
which is the partially lax limit of the Fib_D(γ(x)). The last step is the oriented straightening of the verified sources (GH Def. 3.3.6, Thms 1.8.1–1.8.2, Cor. 1.8.4; round 2 Q3). The same chain at level k gives DESC_{k+1} at cocartesian θ.
**DESC-univ in D.** Base change along a cocartesian fibration p : E → S commutes with Q. A completion map S′ → QS′ pulls back to E ×_S S′ → E ×_S QS′, and this is again a completion map, because Q preserves products (Q0) and cocartesian fibrations are exponentiable (GH Col Thm 4.7.3). Locally, p is a "twisted product" over each cell of S, and at the level of homs the statement reduces to Q0, by induction on homs. Then universality in C (Loubaton Thm 3.2.3.15, Cor. 3.2.3.16) transfers.
**DESC-tr and groupoid bases.** If Y is a groupoid and E → Y has complete fibres, E is complete by Lemma Q1. So the statement restricts from C to D verbatim.

**Status of row 12:** argument level (sketch), relative to the verified sources and to Q0 and Q1. Owned here. Q0's citation is to confirm.

## 23. C5⁺ by gluing: in-house attempt (2026-12-22)

> **Checked 2026-12-22 (`reviews/kernel-soundness-desc-gluing-2026-12-22.md` §§2–3).** "Where it stalls" is out of date: the derived comparison *is* an equivalence (unit-condition r5). 𝓛N below is not defined on maps, because post-composition is not a strict CaTT map. Replace it by G = 𝓕̂(⊤, –), with 𝓕̂ the oriented category presented by 𝓕. §23.1 is true after a correction; only its L-model form is needed, for strictness. In §23.2 the cells of NΓ, and the action of context maps on them, are not defined; see the review for a route through the strict unit 𝓕 → S_L(Y). Still open: ⊗, \, / and multimaps in Gl; strictness of the glued interpretation; DESC and BREP-β over Gl.

**Set-up.** 𝓣 := the initial model of the whole kernel (syntax, strict substitution). 𝓕 := its closed part, an oriented category with derivable cells. N X := 𝓕(⊤, X), the CaTT model of closed derivable cells of X. X_sem := S_L(Y), the model of Theorem K.

**Step 1: what the glued model must be.** The conclusion needs a *derivable* invertible cell e ≅ w[η]. A model of the form "S ∈ 𝒱 with s : S → G X" only gives an equivalence in 𝒱 between s-images. So there are two choices.
- (G1) **Predicates in CaTT models.** S is a CaTT model, and s : S → N X is a strict CaTT map. An invertible cell of N⟦Θ⟧ *is* a derivable cell, with derivable inverse and witnesses, so the conclusion is immediate. But the S-side must then interpret every former (limits, colimits, initial algebras, descent, FULL and SUB) inside weak ω-categories, homotopy-invariantly. The repository has no homotopy theory of CaTT models in which this is done (ledger E11 (S1): no model structure on weak ω-categories is known).
- (G2) **Predicates in 𝒱.** S ∈ 𝒱 and s : S → 𝓛N X, with 𝓛 the realization of CaTT models in 𝒱 (left adjoint to S₀). Then every former is interpreted in 𝒱, as for Theorem K. Glue ⟦Θ⟧ as (Free_∞(Θ), ⟦Θ⟧, s), with s given by the generic cells (Free_∞ is free on Θ). A closed e : ⊤ → ⟦Θ⟧ gives x ∈ Free_∞(Θ) with s(x) ≃ η(e), where η : N → S₀𝓛N is the unit. And x ≃ ẽ(w) for a CaTT term w (C5-full's essential surjectivity). So η(e) ≃ η(w[η]) in S₀𝓛N⟦Θ⟧. To conclude e ≅ w[η] derivably, **η must reflect equivalences between closed cells of N⟦Θ⟧.** That follows if η_{N⟦Θ⟧} is an ω-weak equivalence, i.e. (U) at the syntactic model N⟦Θ⟧.

**Step 2: (G2)'s formers.** Gl := the comma 𝒱 ↓ 𝓛N. Because N preserves limits (it is representable), limits in Gl are componentwise. Colimits are componentwise with the comparison colim 𝓛N X_i → 𝓛N(colim X_i). FULL and SUB are componentwise sub-objects. **Initial models:** μ_Gl := (initial Δ-model over 𝓛N(μ_𝓕), μ_𝓕), by INIT over a base in 𝒱 (`parametricity.md` §6.4's move). **DESC:** a fibration over (S → 𝓛N X) is a fibration E_𝓕 over X, a fibration E_𝒱 over S, and a map E_𝒱 → s*𝓛N(E_𝓕). Descent holds componentwise if 𝓛N preserves pullbacks of fibrations and colimits are universal in 𝒱 (DESC-univ). Whether 𝓛N is lex on these is part of the question below. **BREP-β:** Theorem R run in Gl^J. All of this is [sketch].

**Where it stalls.** (U) at N⟦Θ⟧. (U) is verified only for computad-cofibrant models (unit-condition r4), and N⟦Θ⟧ is a quotient of a free model by derivable cells, which is not cofibrant. The derived unit would do, but the derived adjunction between CaTT models and (∞,ω)-categories is not known to be an equivalence (ledger E11 (S1)). So in both routes the attempt reduces to the homotopy theory of CaTT models. Under standard 12 the general question goes to the outbox: **`notes/archive/conjectures/answered/homotopy-canonicity-free-objects-prompt-2026-12-22.md`**. In-house next steps, while it is out:
- (a) check whether N⟦Θ⟧ is computad-cofibrant after all, as a CaTT model, when the closed kernel is presented by generators with no relations in the CaTT sense. Its cells are derivations modulo α-equivalence only, since the kernel has no definitional equalities (standard 5). That would make (U) apply.
- (b) write out step 2's DESC and INIT clauses.

Item (a) is promising. Since the kernel has no β/η, N⟦Θ⟧ may be the free CaTT model on the computad of closed *neutral* derivations (heads applied to arguments), in which case (U) applies directly.

### 23.1 Item (a): N⟦Θ⟧ is computad-cofibrant [sketch]

**Claim.** For every closed object X of the kernel, N X = 𝓕(⊤, X), with the CaTT structure of the single hom, is the free CaTT model on the computad of its **neutral** cells. A cell is neutral when its head is not a hom-coherence. So (U) applies to it (unit-condition r4: every computad-cofibrant CaTT model, finite or not).

*Sketch.*
1. **Cells are syntax.** The kernel has no definitional equalities (standard 5). Opaque definitions are opaque, and marks and the evidence layer do not identify terms. So the cells of N X are closed terms up to α-equivalence, with strict substitution.
2. **The CaTT structure of the hom.** By the restriction t : 𝕋_L → 𝕋 (unit-condition r5, the single-hom fragment), a CaTT operation on 𝒦(⊤, X) is an ambient coherence coh_{ΣΘ′, ΣA} whose context is a suspension, with its poles substituted by ⊤ and X. Write these as **hom-coherences**.
3. **Unique decomposition.** Every closed cell of 𝒦(⊤, X) is either a hom-coherence applied to cells of the hom, or has another head. Other heads include formers other than coh, and coherences over contexts with object variables besides the poles, such as g ∘ f through an intermediate object Y. These are the neutral cells. Heads are syntactic, so the decomposition is unique. Its arguments are cells of the hom of lower or equal dimension, and its boundary is in the hom.
4. **No relations.** Two hom-coherence terms are equal iff their heads and arguments are, by 1. So N X is freely generated over its neutral cells by the CaTT operations, i.e. free on the computad whose k-generators are the neutral k-cells, with their boundaries. That is computad-cofibrant.

*Proviso (to check).* Step 2 needs the single-hom heads of L to be *exactly* t's image, bijectively. If L had two distinct heads in a hom over the same CaTT coherence, or a single-hom head not in t's image, freeness would fail. The project's statement that "L-terms in the single hom are CaTT terms" (review §7) suggests the bijection, but it has to be checked against the two-tier side condition. That is the one point to verify.

**Consequence.** Route (G2) no longer stalls on (U). C5⁺ reduces to two things: the proviso, and step 2, interpreting every former in the glued category Gl = 𝒱 ↓ 𝓛N. Step 2 is [sketch] above. The outbox prompt is updated to match: its cofibrancy subquestion is now marked as believed known, and it asks only about the glued interpretation.

### 23.2 Step 2 made precise: what the glued model needs [sketch]

**Strictness.** Postcomposition on 𝓕(⊤, X) is not strictly functorial, because (f ∘ g) ∘ h and f ∘ (g ∘ h) are different terms. So glue along **contexts**, not objects: NΓ := the closed substitutions ⊤ ⊢ σ : Γ. Context maps act by substitution, which is strict. NΓ is a CaTT model in the evident way, and §23.1 applies to it componentwise: NΓ is free on the neutral closed substitutions. The glued model's contexts are triples (Γ, S ∈ 𝒱, s : S → 𝓛NΓ), and a type over one is a syntactic type A over Γ with a family P → S ×_{𝓛NΓ} 𝓛N(Γ.A). This is the Kapulkin–Sattler / Shulman shape.

**Lexness of 𝓛N, up to equivalence.** Context extension in the glued model needs 𝓛N(Γ.A) → 𝓛NΓ to be a fibration in 𝒱 (in the presentation), and substitution needs 𝓛N to preserve the pullbacks N(Γ′.A[τ]) = NΓ′ ×_{NΓ} N(Γ.A) up to equivalence. N preserves them strictly, since they hold by definition. For 𝓛, use (U) at cofibrant models (§23.1) and the fact that S₀ preserves limits and reflects equivalences between fibrant objects. Then 𝓛 preserves such a pullback up to equivalence, provided the strict pullback of CaTT models is a *homotopy* pullback. That holds if N(Γ.A) → NΓ is an FHM fibration, i.e. lifts invertible cells.
- For A = ⋆, it lifts trivially.
- For a cell type A = (u →_X v), it lifts by transport: given an invertible σ ≅ σ′ and a : u[σ] → v[σ], conjugate a by the induced equivalences u[σ] ≃ u[σ′] and v[σ] ≃ v[σ′].
Only invertible cells need lifting, so directedness does not obstruct this. **[sketch]**

**Formers in the glued model**, given the above. Each former is interpreted on the syntactic side by itself and on the 𝒱 side as in Theorem K, *over* the image of the syntactic one.
- Limits, FULL and SUB: componentwise, since 𝓛N is lex up to equivalence.
- Colimits: componentwise, with the comparison map.
- INIT: the initial Δ-model in 𝒱 over 𝓛N(μΔ), i.e. INIT over a base.
- DESC: componentwise, using DESC-univ in 𝒱 and lexness of 𝓛N on fibrations.
- BREP-β: Theorem R run in the glued model's cube diagrams.
Each needs checking against its universal property *in the glued model*. In Shulman's homotopy canonicity this step is routine for Π, Σ and Id, and the new cases here are INIT over a base and DESC.

**Summary of C5⁺'s status.** It reduces to §23.1's proviso (L's single-hom heads are t's image), lexness of 𝓛N up to equivalence (sketched above), and the former-by-former glued clauses. All are [sketch]. The outbox prompt stays as drafted, pending its check, as a backstop under standard 12.

## 24. Fold-in: check of §§22–23 (`reviews/kernel-soundness-desc-gluing-2026-12-22.md`, 2026-12-22)

**§22 (DESC transfer): results hold, and the proofs are replaced by the review's §1.** Its key facts are from ORW. Completion units A → QA are ∞-surjective (Prop. 5.29). An ∞-surjective map between complete objects is an equivalence (Lemma 5.28). ∞-surjective maps are stable under every base change and under passing to homs. This gives **principle (P)**: an ∞-surjective f : A → B with B complete is the unit, B ≃ QA.
- *Q0:* A × B → QA × QB is a composite of base changes of units, so (P) applies.
- *Q1:* the object step of §22's sketch had a gap, because the inverse data live only in E. Replaced by the following: E → QE is fibrewise a base change of the unit, so it is an equivalence on fibres, and on homs it is a unit again by (P). Induction on n finishes.
- *DESC-univ:* E ×_S S′ → E is a base change of the unit S′ → S = QS′, so E ≃ Q(E ×_S S′) ≃ colim_D(E ×_S γ(x)) by universality in C. Exponentiability is not used.
- *DESC₀:* passes. The lax form also needs ⊗ to descend to D, which is Campion's Gray tensor on the coinductive version, already assumed by Theorem K.
- Q inverts the maps that are ∞-surjective *up to coinductive isomorphism* (Cor. 5.31, Rem. 5.32).
**Row 12: argument level (sketch), checked.**

**§23.1: N X is free, with corrections.** The CaTT structure on a hom comes from *suspension*, not from t (`Gray/SingleHom`, `archive/conjectures/single-hom-conservativity.md`). Hom-coherences are the heads **in the image of Σ**. "Context a suspension" is too wide: the unary composite and the unitor over D¹ are not suspensions. The bijection proviso is false and not needed, since freeness needs only that Σ is injective on heads. In the gluing route below §23.1 is in fact not needed, but its L-model form is kept for strictness: **𝓕 is free as an L-model** on its cells whose head is not an L-coherence, so it is computad-cofibrant.

**§23: the stall was not real.** Unit-condition r5 (verified) gives Mod(CaTT)[W⁻¹] ≃ ∞Cat^coind and Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪, with model structures in which every object is fibrant. So the derived unit is an equivalence at every model. (E11's (S1) text was stale and is corrected in this PR.) **The real gap is that 𝓛N is not defined on maps**, because post-composition is not a strict CaTT map. **Repair, adopted:** let 𝓕̂ be the oriented category that the L-model 𝓕 presents, and glue along **G := 𝓕̂(⊤, –)**. It is representable, so it preserves limits, and no lexness of 𝓛 is needed. Equivalences between closed cells in 𝓕̂ are derivable invertible cells, by the derived unit. §23.2's context-gluing is withdrawn: the cells of NΓ and the action of context maps on them are not strictly defined.

**Glued formers (review §3 table):**
- ⟦Θ⟧, limits, colimits, FULL, SUB and INIT hold. INIT holds given the ⊗ row.
- DESC is componentwise and needs only that G preserves pullbacks (sketch, to write out).
- BREP-β is Theorem R over Gl (sketch).
- **⊗, \, / and multimaps are open:** 𝓕̂ as a monoidal oriented category and G as lax monoidal. Theorem S40(a)′ part 3 does this for chapter 8 alone.

**Strictness (open).** The syntax must be interpreted in Gl with strict substitution, over the tautological interpretation of 𝓕. Route: 𝓕 is computad-cofibrant as an L-model, so the actual unit 𝓕 → S_L(Y) is a strict map in W_L, with Y presenting 𝓕̂. Present Gl → 𝓕̂ by a fibration over Y and choose Theorem K's fillers over those already chosen for the base, as §21 item 3 does for faces of cubes. The formers' structure on S_L(Y) must be chosen as the image of the syntactic one.

**C5⁺ restated** (spec §8.5, this PR): **F(Θ) → N⟦Θ⟧ is an ω-weak equivalence.** The old wording is ill-typed for higher cells whose ends are not of the form t[η].

**Status of C5⁺: open, reduced to three things:** the ⊗ row, strictness of the glued interpretation, and writing out DESC and BREP-β over Gl. **Owned here.** The outbox prompt was rewritten by the checker and is **ready to send**: `notes/archive/conjectures/answered/homotopy-canonicity-free-objects-prompt-2026-12-22.md`. It calls Theorem K a sketch, which is still accurate.

§§23 and 23.2 above are superseded where they conflict with this section.

## 25. C5⁺: the monoidal row in Gl (sketch, 2026-12-22)

**Input 1: 𝓕̂ is a Gray-monoidal biclosed oriented category.** The kernel's ⊗ on maps is a functor of the Gray kind. Its action on cells has the mixed interchange cells of chapter 8's multimap judgment, interpreted as cells of 𝒱(⊗S, T) with the left-bracketed Gray tensor of inputs (`chapter8-brep.md` §3.6, checked, `reviews/multimap-interpretation-2026-12-22.md`). Planar substitution is a term former whose laws are cells (spec §8.0, §8.1). So 𝓕̂, the oriented category presented by the L-model 𝓕, carries ⊗ as an oriented functor 𝓕̂ ⊠ 𝓕̂ → 𝓕̂, with associativity and unit equivalences, and with residuals \ and / as its right adjoints. On homs this gives
  𝓕̂(A, X) ⊗ 𝓕̂(B, Y) → 𝓕̂(A ⊗ B, X ⊗ Y).
**[argument, from the chapter 8 interpretation; the step "a strict L-model with these formers presents a monoidal oriented category" is Theorem K's ⊗ row applied to the syntactic model]**

**Input 2: G is lax monoidal.** The unit is terminal (S40 amendment A1), so ⊤ ⊗ ⊤ ≃ ⊤. G(X) ⊗ G(Y) = 𝓕̂(⊤, X) ⊗ 𝓕̂(⊤, Y) → 𝓕̂(⊤ ⊗ ⊤, X ⊗ Y) ≃ G(X ⊗ Y) by input 1, and 1 → G(I) = G(⊤) is an equivalence. The coherence of these maps is inherited from input 1.

**Glued tensor and residuals (sconing).** This is the classical gluing of a closed monoidal category along a lax monoidal functor, used for logical relations of linear and ordered type theories (Hasegawa, *Logical predicates for intuitionistic linear type theories*, TLCA 1999; Mitchell–Scedrov sconing). Put
- (S, X, s) ⊗ (T, Y, t) := (S ⊗ T, X ⊗ Y, μ ∘ (s ⊗ t));
- (S, X, s) \ (T, Y, t) := ((S\T) ×_{S\GY} G(X\Y), X\Y), where G(X\Y) → GX\GY → S\GY is the mate of μ followed by precomposition with s.
The universal properties hold in Gl componentwise. A multimap ((S, X), (T, Y)) → (R, Z) is a syntactic multimap m together with S ⊗ T → R over G(m) ∘ μ, and ⊗ in 𝒱 represents these. The residual is the pullback of the two internal homs, as for Reynolds' arrow (§14.1 fact 3). Multimap entries with longer input lists use the left-bracketed tensor and the same pullback. **[sketch]** This was done for chapter 8 alone over the nerve on grids (Theorem S40(a)′ part 3). Here the base is 𝓕̂ itself, so no probe base is needed.

**INIT's dependency (review §3).** Sources built with ⊗ now give the comparison S(GX) → G(SX) from μ, and targets give G(TX) ≃ T(GX) from limit preservation. So the INIT row of the glued model holds as the review stated it.

**C5⁺ status:** reduced to strictness of the glued interpretation, plus DESC and BREP-β over Gl written out. All sketch-level. Owned here.

## 26. C5⁺: DESC, BREP-β and strictness in Gl (sketch, 2026-12-22)

### 26.1 DESC over Gl

- **G preserves fibrations.** CF-L is stated by kernel rules at every apex W, in particular at W = ⊤. So for a cocartesian p : E → X in 𝓕̂, G(p) : 𝓕̂(⊤, E) → 𝓕̂(⊤, X) has cocartesian lifts (CF-1 at ⊤), and its fibred homs are the global points of CF-hom's tower. So G(p) is a GH cocartesian fibration in 𝒱, and G sends cocartesian maps to cocartesian maps.
- **Fibrations in Gl.** A fibration over (S, X, s) is a triple. It has a cocartesian E_𝓕 → X in 𝓕̂, a cocartesian E_𝒱 → S in 𝒱, and a cocartesian map e : E_𝒱 → S ×_{GX} G E_𝓕 over S. The target is a fibration by base change.
- **DESC₀.** The colimit in Gl of (S_i, X_i, s_i) is (colim S_i, colim X_i), with the comparison colim G X_i → G colim X_i. A fibration over it splits into three parts.
  - E_𝓕 is a descent datum in 𝓕̂, by DESC₀ in the syntax, since 𝓕̂ presents 𝓕.
  - E_𝒱 is a descent datum in 𝒱, by DESC₀ in 𝒱.
  - e restricts over S_i to S_i ×_{G X_i} G(E_𝓕|X_i). This uses that G preserves pullbacks and that base changes compose.
  Since e is cocartesian, DESC₁ at cocartesian θ in 𝒱 identifies it with a compatible family of the e_i. So fibrations over the glued colimit are glued descent data. DESC_{k+1} at cocartesian θ follows one level up in the same way.
- **DESC-univ, DESC-tr.** Base change in Gl is componentwise, because G preserves pullbacks. Universality holds on each side, in 𝒱 and in the syntax. Groupoid bases are componentwise groupoids.
**[sketch]**

### 26.2 BREP-β over Gl

Theorem R's proof (§14.2) uses only two things: facts 1–2 for the diagram categories, and the rows of the table at J. Gl^J is the gluing of 𝒱^J along G^J. Evaluation at ends and constant diagrams act componentwise, and they commute with G^J, because G^J is G applied pointwise. So facts 1–2 hold for Gl^J. The rows in Gl^J are the Gl rows (§§24–26.1) in their diagram form. So (B) holds in Gl. **[sketch]**

### 26.3 Strictness of the glued interpretation

1. **The tautological interpretation is strict.** 𝓕 is computad-cofibrant as an L-model (§24). Take its algebraically fibrant replacement u : 𝓕 → S_L(Y_𝓕) to be a trivial cofibration, which for these model structures is a monomorphism. So u is strict and injective on cells, and Y_𝓕 presents 𝓕̂.
2. **Former structure on S_L(Y_𝓕) chosen as the image.** For a former instance whose inputs lie in u's image, choose its interpretation to be u of the syntactic instance. This is well defined because u is injective: the same inputs come from the same syntactic arguments, and a former applied to given arguments is one term. Off the image, choose by §21's induction. Then u is a strict map of *kernel* models.
3. **Gl over 𝓕.** Present Gl by Y_Gl, the comma of Y_𝒱 and Y_𝓕 along a strict model of G, with the projection π : Y_Gl → Y_𝓕 a fibration. Choose Gl's former structure over the structure chosen in 2, by lifting along π (contractible packages lift along fibrations, as in §21 item 3). Then π is a strict map of kernel models S_L(Y_Gl) → S_L(Y_𝓕).
4. **Conclusion.** The syntax 𝓣 is the initial strict kernel model. π ∘ ⟦–⟧_Gl and u ∘ (𝓣 → 𝓕) are two strict kernel-model maps out of 𝓣, so they are equal. So the second component of ⟦e⟧_Gl is (the image of) e itself, which is what the last step of the review's §3 needs.
**[sketch; step 1 (injectivity) is not needed: §27's strict pullback M is used instead (§49.1). (G-pres) in step 3 is not an assumption any more: (G-pres′) is proved in §48 with §48.1, and it is the form used (check, PR 2344)]**

### 26.4 C5⁺, assembled

Glue ⟦Θ⟧ as (Free_∞(Θ), ⟦Θ⟧, e_Θ). A closed derivable cell e of ⟦Θ⟧ is interpreted in Gl, so it has a 𝒱-component x ∈ Free_∞(Θ) with s(x) ≃ e in G⟦Θ⟧ = 𝓕̂(⊤, ⟦Θ⟧). Here e appears on the nose, by 26.3. Free_∞(Θ) ≃ 𝓛F(Θ) by (U), so x ≃ w for a CaTT term w, and e ≃ w[η] in 𝓕̂. That is a derivable invertible cell, by the derived unit (r5). Doing this at every level with fixed ends gives that **F(Θ) → N⟦Θ⟧ is an ω-weak equivalence**: it is essentially surjective on cells at prescribed ends, and it is injective up to equivalence by C5-full.

**Status: C5⁺ [sketch], with every piece written.** The rows are §§24–26, and the open point to check is 26.3 step 1. An independent check is next. The outbox prompt stays ready as a backstop.

## 27. Fold-in: check of §§24–26 (`archive/reviews/c5plus-gluing-check-2026-12-22.md`, 2026-12-22)

The method is right, and the argument refuses the one-constant extension, as it must. But **C5⁺ is not yet complete at sketch level: one input is open.** No counterexample is known.

- **§25 input 1 is false as stated.** As an oriented statement it already fails in 𝒱: the map on homs would give a swap D¹ ⊗ D¹ → D¹ ⊗ D¹. A weaker input suffices: 𝓕̂ is a biclosed monoidal ∞-category with a strong monoidal functor from the shapes. G is then lax monoidal by the nerve argument of Theorem S40(a)′. **Open input:** the kernel has no rules making nest, unit and swap coherent, so even the weaker input is not established. The checker has asked the S40 thread ("Settle chapter 8's multimap judgment") to add that coherence as rules, or to derive what the gluing uses. **Owner of the open input: S40 thread; consumer: this thread.**
- **§26.1 passes.** The precise reason: G preserves limits, disk residuals and internal adjunctions.
- **§26.3 step 1 is withdrawn.** The unit need not be injective. Replacement: take the strict pullback M := 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl). Its syntactic inputs are part of the data, and the projection to the syntax is strict (review §3). Steps 2–4 run with M in place of S_L(Y_Gl), and no injectivity is needed.
- **BREP-β (§26.2).** Theorem R gives a *relational* β, which has to be matched with the syntactic β. The review's §4 does this with a lemma that uses β on cells and the triangle law. Adopted.
- **INIT (§24 table).** (μ_𝒱 → G μ_𝓕) is wrong for sources such as A\X. Use the **initial displayed algebra over G μ_𝓕** (review §5). ⟦Θ⟧ is unaffected.
- **Coverage (review §6).** Every other former is covered, A1 and (a′) included. C1′, \ᵐ and the gap marks depend on the open input.

**Status of C5⁺:** sketch, modulo the monoidal coherence input (S40 thread) *and*, after the second reading, invertibility at the apex (§28). A second reader of the review's §§3–5 has been requested by the checker. The outbox prompt stays ready.

## 28. Fold-in: second reading of the gluing check (`archive/reviews/c5plus-gluing-second-reading-2026-12-22.md`, 2026-12-22)

**New gap, owned here: invertibility at the apex.** Theorem R over the syntax needs FULL, marked limits, SUB and marked models to have their universal properties in 𝓕̂^J, also at the apex of a span. At the apex, "invertible in 𝓕̂" means an infinite tower of derivable cells, while the kernel's rules read the finite `inv` judgment. `inv` is deliberately not saturated (spec §3.2: not closed under inv-intro, which keeps it decidable). Two routes:
- (A) **Saturated kernel as a proof device.** Add the infinitary rule that saturates `inv`. It is sound in 𝒱, and with it everything goes through. But that proves C5⁺ only up to cells of the larger kernel. Getting back needs conservativity of the saturated kernel for closed cells of ⟦Θ⟧.
- (B) **Carry evidence.** Run the relational interpretation with invertibility as *data*, i.e. the evidence layer of spec §3.7 (inverse and witness terms, with DES and DES-inv giving the tower from a finite mark). Then the apex universal properties quantify over cells *with evidence*, which the kernel's rules can read.
Route (B) matches the kernel's design, so it is the one to try first. **[open; owned here]** BREP-β over 𝒱, Theorem K and C5-full are unaffected.

**Precisions, adopted.**
1. The strict pullback M (§27) passes, done in two stages: first the syntax in cubes with prescribed ends, then the glued values over it.
2. The BREP-β matching lemma holds with transport along **η ∘ (Λκ)⁻¹**, not Λκ. For Φ ≠ X there is an additional transport along Φ(μΔ) ≃ ∀Δ.Φ. η, natW and the cone cells need the same matching, which follows from (C1)–(C4).
3. The INIT row (initial displayed algebra) passes for the full source grammar, without (PW).

**Status of C5⁺: sketch, with two open inputs:**
- (i) the monoidal coherence of nest, unit and swap (S40 thread);
- (ii) invertibility at the apex, i.e. evidence through the relational interpretation, route (B) (this thread).
The outbox prompt stays ready to send.

## 29. Input (ii), invertibility at the apex: where it stands (2026-12-22)

Answers from "Settle the kernel mark judgment" (relayed 2026-12-22):
- **Evidence.** Invertibility can be carried as Inv-tower data. Theorem 9.5 (`mark-schemes.md` §9.5) holds in every model of the unmarked kernel, with towers of that model's cells, and a tower of derivable cells in 𝓕̂ is a Tow_Inv element (`Schemes/Tower.agda`, `Schemes/EvidenceCert.agda`). In X, a tower exists iff the cell is invertible (`marks-soundness.md` §6 Lemma T).
- **No conservativity result is known** for the saturated judgment. Invertibility in free L-models is not even r.e. For cells produced by destructors, conservativity up to equivalence is plausible, because inverse packages are contractible as wholes (R1). For formers that quantify over admissible maps (FULL, SUB, marked limits), there is no argument.
- **What §10 reads.** FULL reads the set S of points satisfying the readings (with R1 for repleteness). SUB reads invertibility at the levels in J plus the tail. Premises use only soundness. But the representing objects (E_FULL)/(E_SUB) of §10.6 must classify *every semantically admissible* map. In 𝓕̂ that includes maps that are invertible without being derivably inv, which is exactly the gap.

**Analysis.** There are three ways to close (ii), and each meets a known obstruction.
1. *Run Theorem R over 𝓕̂ with semantic marks.* Then the syntactic FULL, SUB and marked limits would have to classify all semantically invertible maps of 𝓕̂. They do not, since inv is not saturated and invertibility is not r.e.
2. *Run Theorem R over the syntax with syntactic marks*, i.e. the syntactic span translation, so that every apex cell is a term and every leg cell is derivably inv. Over L this is blocked. The span translation is P-only as proved (spec §9.0 table, row 9.3), because relative coherence across objects fails in L (S37(e′)). (HR) itself is proved in every dimension (diagram-parametricity r6).
3. *Saturate inv as a proof device* (route A of §28), then prove the marked kernel conservative over the saturated one for closed cells of ⟦Θ⟧. This is the open conjecture. The outbox prompt's question (1b) now asks it (PR 1442).

**Restricting to graph points.** Theorem R uses only J-points built from graphs of *strong* model morphisms, and for rec_σ the structure cells are inv (INIT's conclusions). So route 2 needs only the span translation at **graph points**, not at arbitrary spans. The S37(e′) obstruction concerns general cylinders across objects. Whether it survives at tight graph cylinders (one leg an identity, the other a strong map) is the in-house question. **Next step here:** test the S37(e′) counterexample against a graph cylinder. If it does not apply, route 2 closes (ii) at graph points, with FULL's R-translation taking the conjunction of the marks at r and both ends (§21 item 1).

**Status of input (ii): open, owned here.** In-house route 2 is restricted to graph points; route 3 is with the researchers via (1b).

## 30. Fold-in: third reading (`reviews/c5plus-gluing-third-reading-2026-12-22.md`, 2026-12-22)

**The gap is real, already at J = pt.** From the non-r.e. result (invertibility-certificates r3) there is a closed object Z = μΔ with closed points p, q. They are joined by an invertible cell with an infinite tower, and by no derivably inv cell. So the syntactic pullback of p and q, and FULL at that cell, are not those of 𝓕̂. This holds for every checkable evidence language, and it assumes soundness. It does not refute C5⁺. §26.1 (base change along cocartesian fibrations) stands.

**Route (A) is closed.** The saturated kernel is not conservative for closed objects, and at ⟦Θ⟧ its conservativity amounts to C5⁺ itself. Outbox question (1b) still asks it, but the in-house plan no longer depends on it.

**Route (B), adopted: evidence as data via the span translation on cubes.**
- For a cube J = Λᵐ, Γ^J is the finite context of J-diagrams of Γ-models with `inv` transition cylinders.
- An *evidenced J-point* is a substitution into Γ^J.
- Each term t is translated to t^J over Γ^J, restricting strictly to faces, so that every vertex, the apex included, carries a **term with a derivable mark**. No universal property of 𝓕̂^J at arbitrary points is used.
- D, the class of derivably inv cells, is closed under pasting, whiskering, Gray tiles with a factor in D, recorded inverses and conjugation. Translation preserves D, and every rule reads and returns D.
- FULL at r is the iterated Full of L_r at the three cells c_r, c₀, c₁. FULL-uni's premise at the ends follows by conjugation. SUB is analogous.
**The corrected β lemma and the two-stage pullback pass.**

**Route (B) obligations, owned here** (review §2):
- (B0) **Reconcile with spec §9.0.** Spec §9.0's table (row 9.3) says the span translation is *P-only as proved*, because it assumes SSC and relative coherence across objects fails in L (S37(e′)). The review cites (HR) from diagram-parametricity r6 for coherence heads. So check that r6's (HR), together with the cube form, gives t^J for L's coherence heads *without* SSC. Possibly this works because the cylinders here are the strong transition cylinders of Γ^J, which are marked inv, and not general cross-object cylinders. If it does not, (B) stalls at coherence heads over L.
- (B1) t^J on cubes for every former, chosen relative to faces. DESC, FULL and SUB are missing from `parametricity.md` §6.2's table.
- (B2) Translation preserves D: a complete induction over the mark rules, object marks included.
- (B3) Constant data. (B) uses that W and Γ's point are strictly constant along Λ, but t^J gives this only up to a cell in D. Either translate relative to the bound variables, or carry the comparison through (B).
- (B4) The value over t^J[γ] is a point of the contractible package in Y_𝓕 at the apex, checked row by row.
- (B5) (P) carried as data (review §3).

**Status of C5⁺: sketch, open on (B0)–(B5) and on input (i), the slot-law coherence (S40 thread).** The review's §§1–2 have been sent to a further reader by its author.

## 31. (LOC-fib) in Theorem K and in C5⁺ (2026-12-22)

> **2026-12-23: (LOC-fib) is derivable at both variances** (`localisation-from-descent.md`, checked in `reviews/localisation-from-descent-check-2026-12-23.md`, PR 2623). It is derived from (DESC₀), (DESC_{k+1}) and (DESC-univ) at the other variance, (FIB-tr) with (tr-lift) over ⊤, and certificates. Once "Rewrite the kernel summary sheet" removes it from the spec, row 23 and this section become a derived lemma, and they need no row of their own. **(DESC-univ) at v = −** then needs its own rule row. That row is the dual image of the row at v = +, so nothing new has to be cited. This thread writes it when the sheet lands.

- **Theorem K.** This is row 23. Soundness is cited from the two checked proofs. The coinductive transfer goes as in §22 by principle (P). Loc_w(G) is a pushout, so Q of the C-localisation is the D-localisation. The base-change comparison is a base change of units, hence ∞-surjective between complete objects, hence an equivalence. So the clause along *every* map transfers. **[argument]**
- **C5⁺, gluing.** Loc in Gl is componentwise, on the syntactic side by the rule and on the 𝒱 side by Theorem LOC, with the comparison map into G(Loc). Base change along every glued map is componentwise too, because G preserves pullbacks and both sides satisfy the clause. *The point to check:* the glued comparison map must be inv on the syntactic side, i.e. *derivably*. That is (LOC-fib)'s own mark clause, so it holds.
- **C5⁺, route (B).** (LOC-fib) joins (B1)'s list of formers needing t^J on cubes. Its mark clause joins (B2).

## 32. Fold-in: fourth reading (`reviews/c5plus-gluing-fourth-reading-2026-12-22.md`), and (B1) for the remaining formers (2026-12-22)

**(B0) settled.** S37(e′) is about fullness of L across objects. The span translation needs only (HR), one marked cell per coherence head, and diagram-parametricity r6 proves (HR) for L's own heads. It uses SSC only as a theorem about CaTT terms in single homs. Spec §9.0 and §9.3's "P-only" label was wrong and is corrected (PR 1450). The graph-cylinder test of §29 is dropped: at a coherence head a graph needs the same cell as a general strong cylinder, and bodies containing [X, X] leave graphs anyway.

**Further points adopted.**
- (B2) also proves that every *transition cell* of t^J is derivably inv.
- `ps` is not derivably closed under conjugation by inv cells, so FULL at ms = [ps] does not translate yet. This is with "Settle the kernel mark judgment". **(B6), consumer here.**
- SUB needs no test at the ends.
- §26.1 needs one more step. G need not preserve the marked cotensor, but CF-hom replaces a tower filler by a marked one (review §1).

**(B1) covered elsewhere.** Round 2 and r6 cover the coherence heads, DES, marked limits, ⊗, residuals and INIT over bases. BREP's heads are Prop. B.4 (sketch). Chapter 8's slot laws are input (i) (S40 thread).

**(B1) for the remaining formers** [sketch]. Here γ is an evidenced J-point, the transitions of L^J are derivably inv by (B2), and r denotes a vertex with r/J its cosieve.
- **FULL(L; c; ms)**, for ms without `ps` (see (B6)). At a vertex r, take Full_r := the iterated FULL of L_r at the cells c_r(x) and c_{r′}(τ_{r→r′} x) for r′ ∈ r/J, where τ are L's transitions. Transitions Full_r → Full_{r′} restrict τ. FULL-uni at r′ is applied to the composite, and its premise holds because r′/J ⊂ r/J. The transition cells are L's, hence in D. At an end, r/J = {r}, so the clause is the plain FULL. (E) holds.
- **SUB(L; π).** At r, Sub_r := Sub(L_r; π). The transition Sub_r → Sub_{r′} comes from SUB-uni at r′ applied to Sub_r → L_r → L_{r′}. Its premise asks that the fresh cells of the profile go to inv cells, and they do: the image of an inv cell under a map is inv (OP-inv, by whiskering). No test at the ends is needed. The transition cells are SUB-uni's comparison cells, which are inv by the head-mark clause.
- **DESC (glue, gp and the DESC_k fillers).** An evidenced J-point of Desc^μ(Γ; γ) is a J-diagram of descent data whose transitions are cocartesian, with inv comparisons. At r, glue_r := glue of the r-component. The transition glue_r → τ*glue_{r′} is DESC₁ (at cocartesian θ) applied to the transition of descent data. Its comparison cells are DESC's restriction cells, which are inv. gp and the DESC_k fillers translate the same way, one level up.
- **(LOC-fib).** At r, Loc_r := Loc_{w_r}(G_r). The transition Loc_r → τ*Loc_{r′} is the composite of two pieces:
  - Loc of the transition G_r → τ*G_{r′}, whose cells are inv, so it is congruence of the Loc head on inv cells;
  - the base-change comparison Loc(τ*G_{r′}) → τ*Loc(G_{r′}), which is inv by (LOC-fib)'s clause along *every* map.
  Both are in D.

**Remaining for route (B).** These are (B2) (complete induction, transition cells included), (B3) constant data, (B4) the value over t^J at the apex, (B5) (P) as data, and (B6) `ps`. All are owned here, except that (B6)'s rule question is with the mark-judgment thread.

### 32.1 (B3) constant data [sketch]

There are two options (review §2 item 3). **Adopted: carry the comparison.** The other option, translating relative to the bound variables, breaks strict stability of t^J under substitution: substituting a Δ-variable by a Γ-only term changes which clause applies, and the glued model needs (t[σ])^J = t^J[σ^J] on the nose.
- **Uniform translation.** Every variable x of Γ goes to the constant diagram c(x), with identity transition cylinders, and t^J is defined uniformly. It is strictly stable under substitution, because each clause is.
- **Lemma (identity extension up to D).** For t over Γ alone, at a constant point, there is a cell κ_t : t^J ≅ c(t) at every vertex, and κ_t ∈ D. *Induction on t.* For a coherence head, (HR)'s cell at identity cylinders is a coherence with inv arguments, hence inv. For the other formers, κ is the comparison between the former applied to constant data and the constant of the former. It is the universal property's comparison cell, which is inv by the head-mark clause. Composites stay in D.
- **(B) with the comparison.** In §14.2's proof, replace "⟦W⟧_{J×Λ} ≃ c_Λ⟦W⟧_J" by κ_W, and the constant Γ-point by κ_γ. The apex component c_r then has leg cells to ⟦c⟧(μΔ) and ⟦c⟧(σ) that are conjugated by κ_W and κ_γ. All of these are in D, and D is closed under conjugation (third reading §2). So β holds up to a cell in D. The β matching lemma (second reading, transport along η ∘ (Λκ)⁻¹) already transports along such cells, so it absorbs them.

### 32.2 (B6) `ps` under conjugation: settled (2026-12-22)

"Settle the kernel mark judgment" added the evidence form `t ps by conj(θ; e_θ, e′)` to spec §3.7 (PR 1453). Here θ : t ⇛ t′ goes in either direction, θ is inv by e_θ, and t′ is ps by e′. The form is checked structurally and adds no term. It is accepted at the `ps` premises of (PS-fac) and (OP-ps), through `can`, and at FULL's mark premises. It is sound by repleteness of the ps reading (`marks-soundness.md` §5). So the conjugation case of the D-induction (§30, (B2)) holds for `ps` too, as evidence, and **FULL translates at every mark list, ps included.** (B6) is closed.

**Remaining for route (B):** (B2), the complete induction, transition cells included; (B4), the apex values; and (B5), (P) as data. Input (i), the slot-law coherence, is with the S40 thread.

### 32.3 (B2), (B4), (B5) [sketch, 2026-12-22]

**(B2) Translation preserves D, transition cells included.** By induction on mark derivations. At each vertex, t^J is the same head applied to the translated arguments, so:
- *Declared marks:* Γ^J declares each `inv` variable at every vertex, and declares its transition cylinders `inv`.
- *(COH) and its decidable clauses* ((COH-inv), (OP-inv), (OP-ps), (INV-fac), (INV-obj), (PS-fac), (INV⇒PS), (OBJ-k), (OBJ-seg)): these are syntax-directed on the head and its arguments' marks, so they re-apply at each vertex by induction.
- *Head marks of comparison cells:* the same rule applies at the vertex.
- *(LAM-inv), (FULL-mark), chapter 8's A1, C1′ and (a′):* each reads marks of sub-terms, which are preserved by induction.
- *Object marks as data* (grpd_k, linv_p, trunc n datum telescopes): the datum's terms translate, and its ε is inv by induction.
- *Evidence forms* (spec §3.7, including `conj`): evidence translates componentwise. Conjugation by D-cells stays in D (third reading §2), and so does `ps` (§32.2).
- *Transition cells:*
  - for a coherence head, the (HR) cell, inv by r6;
  - for a former, the comparison cell of its universal property at the transition (§32's (B1) clauses), inv by the head-mark clause;
  - for composite terms, pastings of these, in D by closure.

**(B5) (P) carried as data.** Lemma P (graphs of strong morphisms are models, along the telescope) must produce *evidenced* points.
- Gr(rec_σ) has transition cells 1 and rec_σ's structure cells. These are `rec_y inv` by INIT's derived conclusions (spec §9.3).
- Along the telescope, each entry's transition is built from earlier transitions and the operation's structure cell, so it is in D by (B2)'s closure.
- Nested binders use the iterated graphs, which are evidenced by the same argument.

**(B4) The apex value is a package point.** M's criterion asks that the syntactic output at the apex lie over a point of the contractible package in Y_𝓕 at J. Row by row:
- *Limits and colimits* are pointwise in J-diagrams, so the apex limit is the limit of the apex diagram, a syntactic instance.
- *Residuals:* the apex is the Reynolds-arrow pullback, which is the J-internal hom (§14.1, fact 3).
- *INIT:* the apex is μ_B(Δ_r), the initial J-model's apex (`parametricity.md` §6.4).
- *FULL:* the apex is the iterated Full over r/J (§32).
- *SUB:* the apex is Sub at the apex.
- *DESC and (LOC-fib):* the apex is the glue of the apex datum, resp. Loc of the apex.
In each case the apex value is a syntactic instance of the former whose universal property among **evidenced** J-points is the J-diagram universal property. That is the only one M uses. By §26.3's choice, the former structure on S_L(Y_𝓕) is the image of the syntactic one, so these are package points.

**Status of route (B):** (B0)–(B6) all have sketch-level entries. **C5⁺ is now at sketch level modulo input (i) only**, the slot-law coherence (S40 thread). The next step is an independent check of §§32–32.3.

> **Checked 2026-12-22 (`reviews/c5plus-span-translation-check-2026-12-22.md`): the method holds, but more than input (i) is left.** The kernel has no clause marking ⟨α⟩ `inv` for α `inv` in FULL, and none marking the DESC_{k+1} cell v (cocartesian, or `inv` when θ is). So those transition cells are not shown to be in D. Both clauses are sound and are proposed there. (LOC-fib)'s transition has to be shown to be a map of fibrations above level 1. (B4) should be stated relative to the given syntactic value, because the syntactic Full and marked limits are not points of a package in Y_𝓕. The one-constant extension is still refused.

## 33. Fold-in: check of §§32–32.3 (`reviews/c5plus-span-translation-check-2026-12-22.md`, 2026-12-22)

The method is right and no counterexample was found. The one-constant extension is still refused: the translation accepts it, and M stops at k because its fibre is empty. **But more than input (i) remains.** All of it is paper-level.

1. **(FULL-inv), proposed.** α inv ⟹ ⟨α⟩ inv. FULL's transition cell is a lift ⟨e⟩ with e inv, and no clause marks it. inv-intro seems to give only a tower (underivability is not proved). The rule is sound because ι reflects invertibility. (B3) needs it too.
2. **(DESC-inv), proposed.** θ cocartesian ⟹ v's mates are inv, and θ inv ⟹ v inv. The DESC_{k+1} rule does not mark v. DESC-univ and DESC-tr still have to be written for t^J.
3. **(LOC-fib) transitions.** Base change translates. But L_r → L_{r′} must be a map of fibrations. Level 1 is sketched in the review. Higher levels need either an argument or a functoriality clause.
4. **Evidence premises.** The formers' inv premises (FULL-uni, LAM-inv, and the new clauses) must accept evidence, as SUB-uni's do. Spec §6.9 should state (SUB-cons) and its inv mark, which Agda already has.
5. **(B4) restated.** The conclusion holds, since no rule reads a cell known only by a tower. But the reason given in §32.3 is wrong for FULL and marked limits, which are not points of a package in Y_𝓕. State (B4) relative to the given syntactic value: M's fibre is over that value, with no package condition for those rows.
6. **(B2) corrected.** "Same head on translated arguments" fails for residuals (Reynolds' arrow), INIT (over a base at the apex), FULL (iterated over r/J) and colimits. The review gives the right translations for the first three and for BREP. The induction must use those clauses. Gap marks are missing from the list.
7. **ps.** ps by conj is sound and suffices for FULL, except at hom-dimension 0, which can be excluded. "Every mark list" (§32.2) is too strong for object marks, where the datum must be transported, and for user schemes.

**Owners.** The rule proposals (1, 2, and the evidence premises in 4) are to be agreed with "Settle the kernel mark judgment" (asked). Item 3 is to be agreed with "Extend classifiers and fibration colimits", the owner of (LOC-fib) (asked). Items 5–7 and the write-up of 2 and 6 are owned here.

**Status of C5⁺:** sketch, modulo input (i) (S40), the two mark clauses and the LOC functoriality (with their owners), and the write-up here.

### 33.1 Route (B) write-up, corrected [sketch, 2026-12-22]

This replaces §32.3's (B2) and (B4) paragraphs. (B5) stands.

**(B2), restated.** The translation t^J is given former by former. The vertex component is the same head on translated arguments only for coherences, (DES) and limits. For the other formers the marks survive for these reasons:
- *Residuals.* The apex is Reynolds' arrow, a pullback. `grpd_k`, `linv_p` and `trunc n` pass through T-lim and T-hom.
- *INIT.* The apex is INIT over a base built from the ends. Marks come from BREP-mark and (O-init), with the ends' marks for the base.
- *FULL.* The apex is the iterated Full over r/J. (FULL-mark) at c_r is its first test. The transition cells are lifts ⟨e⟩, with e in D, and are marked by **(FULL-inv)** (§33 item 1).
- *SUB.* The transitions are lifts along ι, i.e. (SUB-cons), the k = 1 case of (higher). They are marked by the mark `Binder/Sub` gives ⟨β⟩ for β inv. Translate along one span at a time, so k = 1 throughout and Proposition H is not used.
- *Colimits.* The apex is the colimit over the apex diagram, compared with INIT over the ends by INIT-J1 and J2, with cells in D.
- *(LAM-inv).* The body's vertex component over the apex context is inv by induction.
- *DESC.* DESC₁ applies at cocartesian θ, over the base change of glue_{r′} along S_r → S_{r′}, which is a fibration by DESC-pb. The fillers' marks are given by **(DESC-inv)** (§33 item 2).
- *DESC-univ* is a mark clause and re-applies at each vertex.
- *DESC-tr.* The apex of ‖Y‖_{n+1} is INIT over ‖Y₀‖ × ‖Y₁‖, not ‖Y_r‖. The two agree by INIT-J1 and J2, with cells in D, because the base is already truncated. The same remark applies to S itself.
- *(LOC-fib).* Base change at a_r needs no condition on a_r, and the pulled-back marking is a limit, hence pointwise. Transitions between maps out of the localisation are in D by BREP's marks, since L is a pushout. That L_r → L_{r′} is a map of fibrations is §33 item 3.
- *Unchanged:* declared marks, (COH) and its clauses (their premises may hold by evidence, through `can`), (DES), (DES-inv), inv-intro and (INV-clock).
- *Transition cells of coherences* are in D by (HR).

Two further items:
- *Gap marks* mix(A|W), with (MIX-intro) and the source, target and closure clauses, belong with the chapter 8 rows, i.e. with input (i). The apex of A\ᵐC is a pullback of three such residuals.
- *Fib(X) as a context* contains the CF-hom tower. So Γ^J is given uniformly by level, not as a finite context. Nothing else depends on finiteness.

**Evidence at premises** (§33 item 4). Translation turns bare marks into marks by evidence. So the inv premises of FULL-uni, (LAM-inv), (FULL-inv) and (DESC-inv) must read "bare, or by evidence", as SUB-uni's do. This is sound for the reason `can` is: each clause is proved from invertibility of its premise, not from how the mark was derived.

**(B4), restated.** No rule is ever asked to read a cell known only by a tower. The syntactic component at each vertex is a term, and every mark on it is derived. Equivalences of 𝓕̂ that need a tower occur only as homotopies in the 𝒱-component. M's criterion is relative to the given syntactic value:

> Over the given syntactic value at each vertex, the space of 𝒱-components with the former's universal property against glued objects is contractible.

This holds by the pullback formulas, whose last factor is G of the syntactic object itself:
- marked limits: lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ);
- FULL: Full(S_L) ×_{GL} G(Full_𝓕), with c tested on r/J. A point of G(Full_𝓕) is a closed term, so FULL-mark gives a derivable mark; **[Fails in general, already at J = pt (`archive/reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §2): the displayed test on c can change between points of L that only a tower identifies, if an object inside c depends on the point. Open, owned here; §3 there gives three ways on.]**
- SUB: likewise;
- INIT: the initial displayed algebra over G(μ).

The syntactic component of a factorisation is the term the rule returns, so its universal property in 𝓕̂ is never used. §32.3's claim that the apex value is a point of a package in Y_𝓕 is withdrawn. It fails for marked limits and FULL even at J = pt.

"G preserves pullbacks" (§31) is used only for X ×_C L and for DESC's base changes. It holds there because q_L is a cocartesian fibration, not for pullbacks in general.

**Marks under FULL** (refines §32.2):
- *`inv`:* translates, given evidence at premises.
- *`ps`:* translates by conj. If c's boundary depends on x, first compare t with b ; t′ ; b⁻¹ for boundary cells b in D. That composite is `ps` by (OP-ps). This needs hom-dimension ≥ 1. FULL's mark lists exclude `ps` at hom-dimension 0, which loses nothing, since no rule reads `ps` there.
- *`grpd_k`, `linv_p`, `trunc n`:* these are data. Transport the datum along an equivalence in D, and accept it at FULL-uni's premise by evidence.
- *User schemes* (spec §6.8): C5⁺ is claimed for the built-in marks. A scheme whose reading is replete can be given a conj form. Without one, the claim excludes it.

**Status.** Route (B) is at sketch level, modulo:
- (FULL-inv), (DESC-inv) and evidence at premises: with "Settle the kernel mark judgment";
- Loc functoriality at higher levels: with "Extend classifiers and fibration colimits";
- input (i) and gap marks: with chapter 8 (S40).

**§33 item 3 closed (2026-12-22).** Spec §9.2's (LOC-fib) now states functoriality (PR 1460; `universe-classifiers-higher.md` §14.8). For a map f : G → G′ of Fib(C) with f ∘ w ≅ w′ ∘ g, Loc(f) is a map of Fib(C) that preserves distinguished cells at every level. This is sound because Theorem LOC is natural in F. So L_r → L_{r′} is a map of fibrations with mates in D, and (LOC-fib) translates. Theorem K's row 23 now includes the functoriality line.

## 34. Researcher response to homotopy-canonicity-free-objects (2026-12-22): fold-in, before the checks

The response is `conjectures/answered/homotopy-canonicity-free-objects-analysis-2026-12-22.md`, with its companion `-fibrations.md`. The independent checks are split three ways: §§1–3 and 6, §4, and §5 with §7 and the companion. **All three checks are in** (PRs 1467, 1470, 1483). The response is filed in `conjectures/answered/` with `archive/conjectures/answered/homotopy-canonicity-free-objects-corrections-2026-12-22.md`.

**Claim.** e_Θ is an ω-weak equivalence for formers 1–6 with the finite, unsaturated marks, and also for 1–3. The method is gluing along G = 𝓔(⊤, –) **over specified syntactic data**:
- each downstairs input carries its actual derivation, and each downstairs output is the term the rule returns;
- upstairs, the construction supplies a relative solution over that term.

This is the same comma Gl as §24 and the same strict pullback as §§26–27, with (B4) in the relative form of §33.1. The response never asks a syntactic limit, Full or Sub to be a semantic one; §7 shows that would fail. No mark is manufactured from a tower (§6.2). As a corollary (§6.3), the saturated kernel is conservative up to equivalence on global cells of ⟦Θ⟧, by two-out-of-three. This answers (1b) without giving decidability or reflection of `inv`.

### 34.1 Coverage of the kernel, rule by rule

| Kernel rule | Response clause | Covered? |
|---|---|---|
| CaTT core, coh, substitution, (HR) | §1, §6.1 | yes |
| ⟦Θ⟧ (chapter 7) | §2 (free objects) | yes |
| ⊗, ⊤, residuals \ and / (chapter 8) | §2, (2) | **only given coherent biclosed structure.** That is input (i), the slot-law coherence from S40. The response says that deriving it from separate slot cells is "a different problem" |
| Gap marks mix(A\|W), A\ᵐC (chapter 8) | — | **no**; with input (i) |
| Marked limits and colimits, every marking (chapter 6) | §3, (3)–(4) | yes |
| FULL, SUB (chapter 3, §6.9) | §3, (5) | **SUB yes. FULL no in general, corrected by the check (`archive/reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §2):** the displayed test is not invariant under tower equivalences when an object in the body depends on the point. FULL passes for bodies in which the point occurs only under core operations. *Before the check:* yes for `inv`. Any replete reading works the same way, since the test in 𝒱 is a union of components. So `ps`, `grpd_k`, `linv_p` and `trunc n` are covered. Non-replete user schemes are not |
| INIT, strong level (§9.3) | §4, (6)–(8); §34.7 | **yes, for the repaired grammar (checked, PR 1483; §34.8).** The posed grammar is unsound (§34.5), and §34.7 replaces (8) for marked operations and the full source grammar. *Original assessment:* **partly.** The response's sources are X, parameters, ⊗, × and finite colimits. Spec §9.3 also allows finite limits and cotensors by fixed objects in sources. A cotensor source needs a_M : [P_A, GM] → G[A, M], which is the wrong direction (as the response notes for A\X). A marked-limit source has the same problem. Products and unmarked limits pass, since G preserves them |
| INIT's lax-level clause ((higher), INIT-lax under (PW)) | — | **not needed:** it is derived from strong INIT under (PW). *Original assessment:* **no.** The response uses strong maps only and declines to infer directed transformations from (8) |
| DESC₀, DESC_{k+1} at cocartesian θ, DESC-univ (pseudo) | §5 and the companion | yes. Its reading of 5 matches spec §9.2: universality only for pseudo colimits, and maps strong at partial μ. §7's lax counterexample matches the spec's |
| DESC-tr, ‖–‖_n | through §4 and §5 | yes, for the parts §4 covers |
| (LOC-fib) with its functoriality line | — | **not stated.** L is a pushout, so it is a colimit, covered by (4). Base change of the marking is a pullback along a fibration, covered by the companion's (1). So I expect it to pass. Written below as an in-house item |
| Closed binders and BREP (raw Λ with a computation cell per body) | — | **no.** The response excludes this explicitly |
| DES, DES-inv, (INV-clock), evidence forms (`conj`, `can`) | §6.2 | yes |
| 𝒱 = ∞Cat^coind, DESC transfer | the setting (V coinductively complete) | yes |

### 34.2 Does it replace the span translation?

**For every row it covers, yes.**
- Route (B) and Theorem R over the syntax were needed only because §§26–28 used the relational interpretation at the apex of spans. That use came from INIT's displayed initiality and from the BREP-β matching lemma (§28 item 2).
- The response's INIT avoids any apex. The map downstairs already exists, and the displayed problem (8) is a fibre between mapping spaces out of U₀ = μ_{Δ_P}, which is initial **in 𝒱**. No new model is passed to syntactic recursion.
- So for those rows nothing is interpreted at a new apex, no translation is needed, and neither (FULL-inv) nor (DESC-inv) is used.

**For BREP, not yet decided.** The response does not cover raw binders. The span translation remains this thread's route for BREP-β in Gl. The direct alternative is to transpose a glued body using Gl's residual (§2, (2)), with BREP in 𝒱 for the upstairs part. That works only if the upstairs part of a glued body is natural in the bound glued model. Parametricity supplied exactly that naturality, so the alternative may just move the problem. This is the open in-house question for the BREP row (owned here).

**The two mark clauses.** They are sound. They are needed only if the BREP row keeps the span translation. Until that is settled, they are not on C5⁺'s critical path for any other row. "Settle the kernel mark judgment" has been told.

### 34.3 The strictification (§6.1)

The response's strictification agrees with §§26–27:
- C is the closed syntax with only the core remembered. It is computad-cofibrant, with one generator per closed cell whose head is not a core operation, and there are no conversion equations.
- u : C → Sing(Y) is the strict unit (r5, Known (X)).
- Z → Y is a fibration presenting the comma projection, and M is the strict pullback (12).
- Relative choices are literal lifts. Mapping a realised globe boundary into a Reedy-fibrant frame Z_• → Y_• is a Kan fibration.
- Choices are made once per tuple of actual inputs. That gives the substitution law by induction, under binders too.

It is more economical than §26.3 in one respect. §26.3 chose the former structure on S_L(Y_𝓕) as the image of the syntactic one. The response needs no such choice, because the syntactic projection of a term at σ is literally its instance at σ. This also dissolves the (B4) package question, as §33.1 already restated it.

One point to watch is "Choose once at each tuple … a body over a point variable is evaluated on extensions of that tuple". That sentence is where binders interact with the strictification, so it belongs to the BREP row above.

### 34.4 What C5⁺ needs beyond the response, owners

1. **Input (i):** coherent biclosed structure from the slot laws, and gap marks. Owner: S40 ("Settle chapter 8's multimap judgment").
2. **INIT sources with cotensors and marked limits.** Either show a_M exists for them, or restrict C5⁺'s INIT to the response's grammar and check whether any kernel use needs the larger one. Owner: this thread.
3. ~~**INIT's lax-level clause** in Gl.~~ **Closed (2026-12-22):** it is derived from strong INIT under (PW) (spec §9.3), so it adds no terms.
4. **(LOC-fib)** in Gl by (4) and the companion's (1). Owner: this thread.
5. **BREP / closed binders** in Gl: span translation (§§30–33.1) or the direct transpose. Owner: this thread.
6. **FULL with finite marks:** invariance (INV) of the displayed test, or a gluing over non-saturated marked objects (`archive/reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §3). The defect is in §33.1's formula too. Owner: this thread.
7. **The three independent checks** of the response (§§1–3 and 6 done: all pass except FULL). Owners: "Verify coherence for homwise Steiner diagrams", "Check the strict inner interchange proof" and "Verify the repaired inner interchange proof".

### 34.5 Early warning from the §4 check: INIT with marked operations

INIT as spec §9.3 states it is **unsound** when an operation is marked `inv` and its source does not preserve limits. Take Δ = (X, d : A → X inv, p : ⊤ → X). Its models are A with a chosen point, which have no initial object. In the syntax, rec at (A, id, a) is the inverse of d for every a. So any two points of any object are joined by an invertible cell. The kernel checker on main accepts this derivation.
- **Theorem K's row 11 missed it.** "Each target preserves limits" does not make models closed under limits, because an `inv` mark on an operation is a condition on its source too. Corrected in the table.
- **Repair** (the §4 check thread is putting it into the spec and checker): the source of an `inv`-marked operation must itself satisfy the target condition. That condition is X, ⊤, finite limits of these, and cotensors by fixed objects. Marks on cell constructors are unaffected, and so is ℤ.
- **The response's (8)** needs a repair for marked operations, since K M is not a marked algebra when the comparisons a_M and b_M are not invertible. The checker has a replacement proof, and its review will follow.
- **Exact condition** (relayed by the §4 check thread): the source of an `inv` operation satisfies the whole target condition. That is X_i, ⊤, Hom_{X_i}(x, y), cotensors and lax cotensors by fixed objects, and finite limits of these. Multimap entries may not be marked `inv`, and cell marks are unrestricted. For sorts over bases the condition is read in the slice over the target's base. A sort over a different base is not a legal source, since q : A → X₁ (inv) followed by d : X₁ → X (inv) would bring back the counterexample.
- §34.7 and the check thread's replacement for (8) are the same argument, with S′ defined by recursion on S (PR 1478).
- The prompt also allowed such signatures. So the response's "yes" fails for the unrestricted grammar of 4, and C5⁺'s INIT row is to be read with the repaired grammar.

### 34.6 Descent check passes (`archive/reviews/homotopy-canonicity-descent-check-2026-12-22.md`, PR 1467)

Analysis §§5 and 7 and the whole companion pass, checked by re-derivation at argument level.
- The companion's two coinductions hold and are not circular. No step turns an inverse tower into a mark.
- In §5, "d strong at every depth" is the right condition, and gluing provides it. (11) is a full descent datum. Stated once: G is a transformation from syntactic fibrations over X to fibrations over GX, natural for base change and transport. Maps and higher cells work in both cases of DESC_{k+1}.
- §7: base change fails for lax colimits. No kernel rule assumes it, since DESC-univ is stated only at the full marking.

Consequences here:
- The prompt's former 5 now says *pseudo* colimits are stable under base change.
- §26.1's base-change step cites the companion, §§1–5.
- The glued DESC row needs no t^J of DESC, except inside binder bodies that contain a DESC former. That case belongs to the BREP row.
- DESC-tr is not among the checked items. The table in §34.1 routes it through §4 and §5. Its §4 part waits on the §4 check and the INIT repair (§34.5).

### 34.7 INIT sources with cotensors and marked limits: the slice formulation [in-house sketch, 2026-12-22]

§34.4 item 2. The response's (6) needs a_M : S_P(GM) → G(S_A M). For a cotensor source [A, X] that map runs the wrong way: [P_A, GM] → G[A, M] does not exist in general. For a marked-limit source it needs marks that G does not supply. The fix is to drop K M and use the **glued source itself**.

**[Corrected by the prompt check, 2026-12-22: S′ is defined by recursion on S with Gl's formers, not by the single formula below. For limits and cotensors the comparison is G(S_A M) → S_P GM and the pullback formula is right. For ⊗ and finite colimits it is S_P GM → G(S_A M), so no pullback can be formed there, and S′ is the ⊗ or colimit of the earlier S′ with its map to G(S_A M). The rest of the argument uses only S′ → G(S_A M), accessibility, and the pullback property of T′, and it goes through.]**

**Displayed signature over M.** For a downstairs Δ_A-algebra M and a displayed carrier j : U → GM, set:
- S′(U) := S_P U ×_{S_P GM} G(S_A M), formed entry by entry. ⊗ uses the ordered pairing m. Colimits use (4). Limits and cotensors use (3) and (2).
- T′(U) := T_P U ×_{T_P GM} G(T_A M), which is (7).

This is exactly what Gl's own formers give for the displayed source and target, so no comparison in either direction is needed. A glued algebra over M is then a Δ′_M-algebra in 𝒱/GM: an operation d_U : S′(U) → T′(U) over G(d) for each operation d, and the cell entries relative to their boundaries, as in §4.2.

**Initiality.**
- **Existence.** S′ is accessible: a pullback of accessible functors on 𝒱/GM. T′ preserves limits in 𝒱/GM: T_P preserves limits, and pulling back along a fixed map does too. So 𝒱/GM has an initial Δ′_M-algebra, for the same reason spec §9.3 cites (Adámek–Rosický, Kerodon 9.4.9), applied in the slice.
- **Change of base.** For f : M₀ → M, pullback along Gf carries Δ′_M-algebras to Δ′_{M₀}-algebras. T_P preserves the pullback, and the source map is the comparison S′_{M₀}(f*U) → S′_M(U) ×_{GM} GM₀ followed by the operation. Call this f*.
- **Displayed recursion.** The displayed recursions over f to (U, M, j) are Map_{Δ′_{M₀}}(U₀′, f*U), with U₀′ the initial Δ′_{M₀}-algebra. That space is contractible. Families of f's pull back as in (8).

**Marks.** A marked operation needs d_U to be invertible in the slice. Under the repaired grammar (§34.5: the source of an `inv` operation satisfies the target condition), S′ preserves limits on marked operations. So the inverters stay accessible and the marked algebras are closed under limits. The initial marked algebra then exists, by the same argument with the marked inverters as additional limit conditions.

**What this changes.**
- The response's source grammar (⊗, ×, finite colimits) is no longer a restriction. Spec §9.3's full source grammar is covered: finite limits, colimits, ⊗ and × with fixed objects, and cotensors.
- It also covers marked operations, where the §4 check found that K M is not a marked algebra.

**Two additions from the check (`archive/reviews/homotopy-canonicity-init-check-2026-12-22.md`, PR 1483):**
1. *Marks pass to f*U.* For a marked d, the source is also of target type. So S′ over M₀ is the pullback of S′ over M along G(S_A M₀) → G(S_A M), and d for f*U is a pullback of equivalences.
2. *Sorts over bases.* Work in the slice over GM ×_{GB} P_B, with P_B the displayed base.

**Status: checked (PR 1483).** With S′ defined by recursion on S (PR 1478) and these two additions, INIT-form, J1, J2 and uniqueness hold in Gl for the whole repaired source grammar of spec §9.3. The lax-level clause needs nothing separate (§34.4 item 3, closed). The response's own (8) fails for marked operations (for example d : X → [A, X]), and this section replaces it.

## 35. FULL with finite marks (§34.4 item 6): two routes [in-house, 2026-12-22]

The defect (`archive/reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §3):
- The glued object over a syntactic Full needs the displayed test to be invariant along paths in GA.
- GA's paths include tower-only equivalences.
- The syntactic mark on a body c(x) whose *objects* depend on x (for example D(x) = Full(⊤; _. θ(x) inv)) is not invariant along those paths.

### 35.1 No decidable FULL can be invariant along all equivalences of 𝓕̂

**Proposition [new, proof].** No rule set with a decidable `inv` makes every Full former invariant along all equivalences of 𝓕̂. Precisely: suppose that for every body, Full(A; x. c(x) inv) at equivalent closed points gives equivalent objects. Then every tower-invertible closed cell g is derivably inv up to a derivable 2-cell.

*Proof.*
1. Let g : p → q be tower-invertible. Then ⌜g⌝ ≃ ⌜1_p⌝ in G[D¹, Z].
2. By invariance, D(⌜g⌝) ≃ D(⌜1_p⌝) ≃ ⊤, so D(⌜g⌝) has a closed point.
3. FULL-mark on that point marks θ(⌜g⌝), which is g up to the β cell, as inv.
4. So invertibility of closed cells would be r.e. That contradicts the non-r.e. result (third reading §1). ∎

**Consequence.** A change to the FULL rule alone cannot repair the gluing along G = 𝓔(⊤, –). The coordinator's route 2, a rule whose test is stable "along any equivalence with derivable witnesses", is possible only for equivalences with **finite** evidence: class D, cells derivably inv or with evidence (spec §3.7). Stability along tower-only equivalences is excluded by the proposition. Any repair therefore combines a rule (stability along D) with a different gluing (paths only in D).

### 35.2 Route 2: stability along D is derivable, given (UP-inv)

**Claim [sketch].** For every object former Φ(y) and every e : y ≅ y′ in D, there is a transport Φ(e) : Φ(y) → Φ(y′) with an inverse and laws in D. Every mark is preserved along Φ(e) by conjugation.

*Proof sketch, by induction on the former.*
- Coherence, limit and residual parameters transport by functoriality, with comparisons in D (§33.1's per-former clauses, read at a single invertible edge instead of a span).
- **Full(B(y); z. c(y, z) inv).**
  - A point z of Full at y has c(y, z) inv.
  - Transport z along B(e). Then c(y′, B(e)z) is conjugate to c(y, z) by cells in D, since c is a term and inv is closed under composition with D-cells. So the lift ⟨B(e)z⟩ exists.
  - The inverse is the lift along e⁻¹.
  - The laws are lifts ⟨α⟩ of D-cells, and these are inv by **(UP-inv)**.
  - Without (UP-inv) the laws exist but are only tower-invertible. That is the F1 regress of §33 item 1.
- **Sub, Loc and DESC**: the same argument, through their Φ (the mark thread's schema).
- **Other mark lists** (`ps`, `grpd_k`, `linv_p`, `trunc n`): `ps` by conj (§32.2). The data marks by transporting the datum along D (§33.1).

So (UP-inv) is back on C5⁺'s critical path, for this route. I withdraw §34.2's "off the critical path" for FULL; it stands for the other rows.

### 35.3 Route 1: glue along paths in D only

Replace G by the *marked* global sections G_m X: the closed syntax of X as a **non-saturated marked** ω-category, with derivable-inv cells (bare or by evidence) as the marking. Glue over marked (∞,ω)-categories where only marked cells are equivalences. Verity's weak complicial sets are the natural model: their model structure does not force saturation (Verity, *Weak complicial sets I/II*). The saturated ones are a localisation (Ozornova–Rovelli–Verity, arXiv:2007.01235, whose Gray tensor exists on the non-saturated level too).

- **Paths in (1) and (12) become marked paths.** By 35.2, the FULL test is invariant along them, so §3's "changing representatives transports the displayed test" holds verbatim, and the checker's counterexample is excluded. Its path ⌜g⌝ ≃ ⌜1_p⌝ is not marked.
- **The conclusion is stronger.** Each closed cell of ⟦Θ⟧ is joined to a substituted CaTT term by a **derivably inv** cell. The weak equivalence then follows by soundness.
- **What it needs:**
  - (a) a presentation result for marked models: the analogue of r5, Mod(CaTT⁺marks)[W_m⁻¹] ≃ non-saturated complicial sets, with a strict unit on cofibrant models;
  - (b) soundness of the kernel in non-saturated complicial sets, with inv read as thin: limits, Gray tensor, residuals, INIT, DESC, FULL and SUB tested on thin cells;
  - (c) the relative constructions of the response, §§2–6, redone there. §§2–4 use only the hom pullbacks, which carry over. §5's companion is already stated with D-comparisons only.

Of these, (a) and (b) are the big steps. Neither is in the literature for the full list of formers.

**Corrections to 35.3 from the prompt check (2026-12-22, thread "Verify coherence for homwise Steiner diagrams").**
- *Non-saturated is more than is needed.* D is closed under finite inverse data (inv-intro evidence), which is what saturation of complicial sets asks (2-out-of-6). What has to be avoided is *coinductive* completeness, which is a further condition: Ozornova–Rovelli–Walde, arXiv:2603.11005, Def. 5.25 and Cor. 5.40. The lax Gray tensor exists without it (Campion, arXiv:2311.00205, Defs. 1.27 and 1.33, Cor. 3.15). **Read in the paper (v3, 2026-12-22):** Loubaton, arXiv:2207.08504, Theorem 3.3.1.7, for every n ∈ ℕ ∪ {ω} and with no further hypothesis: the n-complicial model structure (Def. 2.2.1.7, Thm 2.2.1.8, after Verity) is a model of non-complete (∞,n)-categories, and the saturated one (Thm 2.2.1.9, after Ozornova–Rovelli) is a model of (∞,n)-categories. There "(∞,n)-category" means complete Segal space on Θ_n and "non-complete" means Segal space on Θ_n (§3 introduction, Def. 3.1.3.4). The theorem says nothing about coinductive completeness.
- *(INV-clock) is a new condition on the ambient.* It concludes invertibility from an infinite tower, so it need not hold without coinductive completeness. The ambient must be localised to validate it, or the clock must leave D.
- *Citations.* arXiv:2307.11931 is Loubaton's *Theory and models of (∞,ω)-categories*, not a survey by Ozornova and Rovelli. arXiv:2007.01235 is about the Gray tensor on *saturated* N-complicial sets; the Gray tensor for the non-saturated ones is in Verity (arXiv:math/0604414).
- *35.1 is right*, with the hypothesis made explicit: the rule set is sound and its derivations are checkable. Decidability of `inv` is not needed.
- *INIT's lax-level clause* is derived from strong INIT under (PW) (spec §9.3), so it adds no terms and C5⁺ needs no separate argument for it. §34.4 item 3 can be closed.

### 35.4 Route 0: is C5⁺ for FULL false?

The checker's example breaks the proof, not the statement. A closed counterexample would need a closed term ⊤ → ⟦Θ⟧ that uses the non-invariance. It would have to use D(⌜g⌝) or similar to select a point of ⟦Θ⟧ not joined to a generator. But FULL is eliminated only by ι, so the points of D(x) map out to A's points, and A here is [D¹, Z], not ⟦Θ⟧. To reach ⟦Θ⟧ one needs a map out of D(⌜g⌝) or D(⌜1_p⌝) into ⟦Θ⟧ that differs on the two. D(⌜g⌝) has no closed point, so no global section is created. **No counterexample is known, and I expect none.** A proof by route 1 would settle it.

### 35.5 Status and next steps

- **Route 2** (stability along D): sketch, given (UP-inv). Owned with "Settle the kernel mark judgment".
- **Route 1** (gluing over non-saturated marked objects): this is the step that closes FULL. It is the same kind of step that BREP needs: naturality of syntax-dependent families along the paths that the gluing allows. As §34.6 notes, strict substitution gives the paths but not naturality. The step is speculative and large, so per standards 2, 11 and 12 it goes to the outbox together with the other open rows: `archive/conjectures/answered/homotopy-canonicity-marked-gluing-prompt-2026-12-22.md`. In-house work continues on (b) and (c).

### 34.8 §4 check passes, with the INIT repair (PR 1483)

The response's §4 passes for signatures without marked operations: the directions in (6), the induction on composites, (7) and (8). For the grammar as posed, its "yes" is false, because that grammar is unsound (§34.5). For marked operations, §34.7 replaces (8). It is checked. **The INIT row of C5⁺ is closed at paper level for the repaired grammar.** BREP's Λ on open bodies is not covered (§35.5).

**§35.2 input closed (2026-12-22).** (LIFT-inv) is in spec §3.3 (PR 1488; `marks-soundness.md` §11, Prop. 11.1, checked). Its statement: if v is a lifting head of θ and θ is inv (bare or by evidence), then v is inv.
- The lifting heads are Λ on cells ((LAM-inv)), FULL's ⟨α⟩, SUB's ⟨β⟩ and ē, and DESC_{k+1} at the full marking. FREE, INIT, colimits and localisation are covered through Λ.
- FULL is case (a): R lifts invertible cells at every level, which is the instance §35.2 uses.
- Evidence is now accepted at the inv premises of FULL-uni, LAM-inv and LIFT-inv (§33 item 4, closed).

So stability along D (§35.2) has no open rule input. DESC at a partial μ is open with the mark thread (its §11.2), and it is used only inside binder bodies (§34.6).

### 34.10 INIT with sorts over bases: rule (BASE) (2026-12-22)

> *Restated 2026-12-22.* (BASE) is now built into the formation of signatures (spec §9.3; `reviews/signatures-by-construction-2026-12-22.md`). Bases are fixed objects, so the recursive carriers for dependent bases below are not needed. The argument for fixed bases is unchanged, with t_Δ as the displayed terminal algebra.

*By the thread "Check the strict inner interchange proof". Proofs: `reviews/semistrict-surface-r4-check-2026-12-22.md` §§2, 4.*

- §34.7's addition 2 ("work in the slice over GM ×_{GB} P_B") is right for unmarked signatures only. With marks, the terminal object of that slice must be a displayed algebra, or the marked algebras have no terminal one and are not closed under limits.
- Spec §9.3 now asks that the bases form a model t_Δ of Δ, marks included, by a **derivation** or evidence. The gluing interprets derivations of `inv` by displayed invertible cells. So the displayed t_Δ, with carriers GM ×_{GB} P_B, satisfies the marks, and §34.7's argument goes through with it as terminal algebra.
- Object marks on based sorts are relative to the base. They cut out maps right orthogonal to Dᵐ → Dᵐ⁻¹ (m ≥ k), a class closed under limits in the slice and containing identities.
- *The displayed operations, written out.* Let M be a downstairs model, !: M → t_Δ, and U = GM ×_{GB} P_B. For d : S → T over s : S → T♭, T is relatively good, so T′(U) ≃ G(T M) ×_{G(T♭)} T♭′(P_B). Define d_U : S′(U) → T′(U) by two components. The first is S′(U) → G(S M) → G(T M), by G(d). The second is S′(U) → S′(P_B) → T♭′(P_B), by functoriality of S′ along ! and the displayed s of the glued t_Δ. They agree in G(T♭) by the over-base cell d ; T(p) ≅ s. Cells are the same with S ⊗ Dᵏ. If d is marked, S is good too, so S′(U) ≃ G(S M) ×_{G(S t_Δ)} S′(P_B). Then d_U is the pullback of the equivalences G(d), G(s at t_Δ) and the displayed s at t_Δ, hence an equivalence. **[argument; checked, `archive/reviews/init-base-rule-check-2026-12-22.md` §5]** The agreement in G(T♭) also uses naturality of s along !, a structure cell of !.
- *Bases that depend on earlier sorts.* The formula for U is right when the sorts are tame (spec §9.3). In general define U_i := GM_i ×_{G(B_i M)} B_i′(U_{<i}) by recursion, with the displayed s at U as the second component of d_U, and use the same recursion in §34.7's change of base. Marked entries involve tame sorts only, so the marked step is unchanged.
- For signatures without bases nothing changes.

### 34.9 Input (i), slot-law coherence: progress from S40 (`slot-coherence.md`, PR 1472)

- **No derivation from the current rules is known.** Non-derivability is not proved either.
- **New former (SLOT-coh):** coh for planar substitution. It is the input of the response's former 3, the coherent biclosed structure.
  - Its contexts are planar pasting contexts: objects plus single-output multimap entries.
  - Its side condition is decided in the free strict monoidal category on the nodes.
  - nest, unit and swap, their inverse laws and all higher fillers are instances. The bare form is Agda-checked on grids, and its honesty review passed.
  - Its heads are interpreted as one package, like coh heads. So the gluing gets a package point for the slot laws on maps. This is argument level, and it shares L's (S2′) open end.
- **Remaining gap (owner S40, in progress):** the slot laws must also be natural in invertible cells in every slot. The bare form and the right-spine cell form do not give that.

Status of input (i): **open** until the naturality form lands. Gap marks (§33.1) are still with S40.

**§34.9, check of (SLOT-coh)** (`archive/reviews/slot-coherence-check-2026-12-22.md`, PR 1493, argument level). The bare rule is sound in ∞Cat, never inverts the Gray interchanger, and gives the coherent planar structure on maps. Input (i) stays open for four reasons:
1. The heads have no `inv` clause yet. Owner: S40.
2. The slot action on slot laws (⟨L, nest, R⟩) is not related to the direct instances. Owner: S40.
3. Naturality in invertible cells is missing. The review's §3 proposes a form, new and unchecked. Owner: S40.
4. **Monoidality of the free-shape comparison, owned here.** The response assumes that p : ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ is monoidal from the shapes. The laws between probe corollas, such as p ∘ (p ⊗ 1) ≅ p ∘ (1 ⊗ p) up to the associator, are not (SLOT-coh) instances.

   *Sketch [new].* Maps out of a tensor of free objects are determined by their restriction along the tensor of the generic diagrams. By the residual's universal property and the free objects' universal property, applied one slot at a time, restriction
   E(⟦Δ⟧ ⊗ ⟦Θ⟧ ⊗ ⟦Λ⟧, C) → Diag_{Δ⊗Θ⊗Λ}(C)
   is an equivalence of hom-objects at every level. Both composites restrict to the same diagram, the generators' labels. So they are joined by a cell, unique up to a contractible choice. The higher coherences (pentagon and the rest) are cells between maps out of tensors of free objects with equal restrictions, so they come from the same contractible spaces. In the finite theory these cells are the lifts of the free objects' universal property. They are inv by the free-object comparison marks, and their composites by (LIFT-inv) through Λ.

   This uses input (i)'s residuals only through their universal property, not the slot laws. So item 4 does not wait on items 1–3. Status: sketch, unchecked.

   **Checked 2026-12-22 (`archive/reviews/c5plus-brep-reduction-check-2026-12-22.md` §3): the last paragraph is wrong.** The contractibility argument holds, but "both composites restrict to the same diagram" uses `nest` and the action of a slot on the invertible cell p ∘ (η ⊗ η) ≅ η. So item 4 waits on items 1–3. After them it needs no new rule.

## 36. BREP-β in the gluing, after the response [in-house, 2026-12-22]

> **Checked 2026-12-22 (`archive/reviews/c5plus-brep-reduction-check-2026-12-22.md`).** The reduction to Theorem R in the marked gluing is right. Full and BREP do not share *one* step: invariance along D does not give naturality along rec_σ, which is not invertible. BREP also needs the gluing over span shapes, and the relational cell must match β_σ(c) by a cell in D. Two rule inputs are missing: marks for DESC at a partial marking inside a body, and `inv` and span clauses for the (SLOT-coh) heads. The prompt's question 2(d) now asks for both parts.

**Why BREP needs more than the response.** A body t(m) over a Δ-model variable m is interpreted in Gl as a family over glued models. Λm.t needs it as a map out of the representing object, which INIT in Gl provides (§34.8). That needs the family to be natural along glued model maps, with its β cells. Strict substitution gives commuting substitution but not naturality (§1–3 check). In 𝒱, naturality is Theorem R: the relational interpretation in 𝒱^J at graph points. In Gl it is the same statement in Gl^J.

**Where the tower problem enters.** Theorem R in Gl^J needs the formers in a body to have their universal properties at the apex of a cube. With G-paths at the apex, this is exactly the gap of §28. Route (B), the span translation with derivable marks (§§30–33.1), was the answer there. It now has every rule input it needs: (LIFT-inv) and evidence at premises (PR 1488), and Loc functoriality (PR 1460).

**What the response changes.** Inside a body, the formers are glued as in the response, relative to the specified syntax. Route (B) supplies the syntactic component at each vertex with derivable marks, and the relative constructions supply the upstairs component. Full inside a body inherits §35's defect: its test must be invariant along the apex paths. With G-paths it is not, and with D-paths it is, by §35.2. So:
- **BREP-β for bodies without Full over point-dependent bodies:** route (B) together with relative gluing, at sketch level. The (B4) defect at FULL (§33.1) is confined to those bodies.
- **BREP-β in general:** route (B) inside the marked gluing of §35.3. In other words, Theorem R for the marked Gl^J, which is the outbox prompt's question 2(d).

**Consolidated open step for C5⁺** (besides input (i)): the marked gluing of §35.3, i.e. (a) a marked presentation theorem, (b) soundness in the non-saturated ambient, and (c) the relative constructions with D-paths. It closes Full with point-dependent bodies, and together with route (B) it closes BREP-β. These are the outbox prompt's questions. Both use the same step, invariance along D-paths. That step is in hand: §35.2 for formers, route (B) for spans.

**§35.3 addendum: the tensor also needs marked paths** (`reviews/slot-coherence-cells-check-2026-12-22.md` §3, PR 1500). With one repair, (SLOT-coh) with cells gives naturality of the planar structure in every slot for cells in D. For α invertible only by a tower and R nonempty, no rule forms ⟪L, α, R⟫. So "𝓕₀ is monoidal" along G-paths does not follow from any rule that reads marks. This is §35.1's obstruction at a new place. Former 3 joins Full and BREP among the rows that need gluing along marked paths. The outbox prompt now says so (former 3, question 2(c)). For R a free shape, cells out of ⟦Θ⟧ are given by data, so a direct argument may exist. Owned here.

### 36.1 Check of §36 and §34.9 item 4 (`archive/reviews/c5plus-brep-reduction-check-2026-12-22.md`, PR 1503, argument level)

**§36's reduction is right.** BREP-β is Theorem R in the marked gluing. **Its last paragraph is withdrawn.** Full and BREP do not share one step that is already in hand:
- *Spans are still needed.* Invariance along D moves a term along an equivalence, but rec_σ : μΔ → σ is not invertible. So BREP needs the marked gluing over the span shapes J too.
- *Matching in D (owned here).* The relational cell ν_σ(c) must equal β_σ(c) by a cell in D. The matching lemma should give this: κ ∈ D by (B3), Λκ by LAM-inv, and the rest are comparison cells. It has to be written.
- *Route (B)'s rule inputs are not complete.* LIFT-inv covers DESC only at the full marking, and a partial μ occurs exactly inside binder bodies (owner: the mark thread, §11.2). The (SLOT-coh) heads need span and inv clauses (owner: S40).

**§34.9 item 4: the contractibility argument is right, but it waits on items 2 and 3.** "Both composites restrict to the same diagram" uses nest, and the slot action on the invertible cell p ∘ (η ⊗ η) ≅ η. Once those land, it needs no new rule.

The outbox prompt was adjusted to match: 2(d) asks for the span version and the match in D, the span translation is listed as a sketch, former 3 says ⟦–⟧ is monoidal, and (UP-inv) for descent is limited to pseudo colimits.

### 36.2 Matching ν_σ(c) with β_σ(c) in D [in-house sketch, 2026-12-22]

> **Second reading 2026-12-22 (`archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §1): the replacement proof holds.** For Φ ≠ X, also name the comparison of Φ^Λ(Gr(π_X)) with the graph of Φ(π_X), in D by (LAM-inv).

> **Checked 2026-12-22 (`reviews/brep-matching-and-nested-gluing-check-2026-12-22.md` §1): the conclusion holds, the proof below does not prove it.** That the two cells differ by a pasting in D is true of any two parallel cells of D and does not join them. Piece 1's κ_W is not the κ of the matching lemma, and B.1 derives INIT from BREP, so it says nothing about β_σ(c). *Correct statement:* there are θ_c : Λc ≅ c[μΔ] in D over Γ and ψ over Γ, Δ in D with ψ[σ] : β_σ(c) ≅ ν_σ(c) ∘ (π_σ · θ_c) for every σ. *Proof:* take κ := ν(c) at the variable model, a term in D by (B2). Then κ[σ] = ν_σ(c) literally, and β on the cell body κ, with the β–η triangle, gives ψ with θ_c = η ∘ (Λκ)⁻¹.

**Setting.** c(m) is a body over a Δ-model variable m, and σ is a model. Two cells compare c(σ) with app(Λm.c, σ):
- T's computation cell β_σ(c) : app(Λm.c, σ) ≅ c(σ), returned by the BREP rule;
- the relational cell ν_σ(c), built by Theorem R in the marked Gl^J. It is the apex component at the graph point Gr(rec_σ), J = Λ, read through the representing object.

**Claim.** ν_σ(c) ≅ β_σ(c) by a cell in D.

**Proof sketch.** Write the apex value of Theorem R at Gr(rec_σ) as a composite of four pieces.
1. *The transport κ_W.* This compares the interpretation of the body's context at J × Λ with the constant one, through route (B)'s constant data (§32.1, (B3)). κ_W ∈ D by (B3).
2. *Λκ*, the binder applied to κ. It is inv by (LAM-inv), with evidence accepted at the premise (PR 1488).
3. *η*, the unit of BREP's representing object at σ, a comparison cell of INIT. It is inv by INIT's derived marks.
4. *The graph legs.* These are rec_σ's structure cells, inv by INIT's conclusions ((B5)).

ν_σ(c) is the pasting of η ∘ (Λκ)⁻¹ with the graph legs, followed by β of the representing object. That is exactly the matching lemma's transport (§28 item 2), plus Φ(μΔ) ≃ ∀Δ.Φ for Φ ≠ X, which is again a comparison cell. By the BREP rule's own derivation (B.1), β_σ(c) is the same pasting with κ = 1. The two therefore differ by a pasting of pieces 1–4 and their inverses, which is in D by closure under composition and conjugation. ∎

**What this uses.** (B3), (LAM-inv), INIT's marks and (B5), all in hand. Route (B) at partial μ inside bodies (DESC, mark thread §11.2) and the (SLOT-coh) span and inv clauses (S40) are still needed, because the body c may contain those formers. The claim is uniform in c given route (B) for c's formers.

**Status:** sketch, unchecked.

**§36.1 item: DESC at a partial μ, settled for route (B)** (mark thread, PR 1519, checked). If θ is invertible, its DESC_{k+1} filler v is inv at every μ (Prop 11.1 (b)). R_μ is mono because it is the equivalence Fib(S) ≃ Desc^μ_cc (§§2.1, 22.2) followed by the inclusion of cocartesian cells. The mates of an inv v are then inv as well. Route (B) needs only this, since v^J's transition cell is a pointwise-DESC lift of θ^J's transition cell, which is in D. It assumes that the translation of the filler heads realises those transitions as lifts. Non-invertible cocartesian θ (are the mates inv?) stays open, and route (B) does not need it. The outbox prompt now says (UP-inv) holds for descent at inv families.

*Addendum (`archive/reviews/desc-partial-marking-check-2026-12-22.md`, PR 1525).* A second check confirms PR 1519. "Inv family" includes the comparison cells along unmarked arrows. For cocartesian θ that is not invertible, the filler's naturality cells at the cocartesian lifts are also inv, under the same assumptions (review §3). So the non-invertible case above is settled as well. Still assumed and not checked: the DESC heads' transition cells are realised as lifts of θ's transition cells. The prompt states both cases.

**§34.10 follow-up (owned here): the displayed gap-mark and `ps` clauses for based sorts.** Under PR 1532 a based sort's marks come with one clause per mark, and the base part is a derivation. In Gl the base part is a syntactic derivation together with its displayed interpretation, exactly as for every marked input (response §6.2). A gap mark mix(A|W) is a condition on maps out of a tensor: its displayed test is the same condition on the 𝒱-component, which the pullback (2) detects componentwise. A `ps` mark is checked by conj (§32.2) on the syntactic member and as pseudo-ness on the displayed member. Both conditions are replete in 𝒱, so they are closed under the limits in §34.7's existence step and contain the identities. *Checked 2026-12-22 (`reviews/brep-matching-and-nested-gluing-check-2026-12-22.md` §2): the conclusion holds, but not for this reason. Repleteness does not give closure under limits. Both marks say that the entry factors through an epimorphism natural in S, and this passes to limits. The terminal displayed algebra carries the mark because the displayed base part and G(d_M) do.*

### 34.11 Nested sources (PAR) and `grpd_k` on operations [in-house sketch, 2026-12-22]

Spec §9.3's new source former (PAR) allows a nested initial model μΔ′ as a source, when the outer sorts occur only in the sources of Δ′ (for example List(X)). It is sound in ∞Cat (`reviews/nested-signatures-check-2026-12-22.md`, PR 1540).

**1. Gluing, §34.7's recursion on S.** Set S′(μΔ′(X)) := the glued initial Δ′-algebra with the glued X as parameter. Concretely, over M it is the displayed initial Δ′-algebra over μΔ′(M) (§34.7 applied to Δ′, with outer sorts as fixed parameters). It is an object of 𝒱/G(μΔ′(M)), mapped into 𝒱/GM's source slot by the source structure.
- *Functoriality in U.* A map U → U′ over GM makes U′ a displayed Δ′-algebra by restriction. Initiality gives the map, unique up to a contractible choice.
- *Accessibility.* Filtered colimits in the parameter commute with initial algebras of accessible signatures. That is (PAR)'s own argument, run in the slice: S′ on the nested sort is accessible because the outer sort occurs only in Δ′'s sources, which are accessible by induction.
- *Marks.* (PAR) sources are not of target form. So an operation with a (PAR) source cannot be marked `inv`, by §34.5's condition, and nothing more is needed.

**2. Lemma P (span translation, graphs of strong maps are models), the nested case.** For a strong h : σ → τ, Lemma P needs the source comparison S(Gr h) → Gr(S h) and its laws. For S = μΔ′(X), the comparison is μΔ′ applied to the two projections of Gr h, together with the transition. The transition is an invertible cell, h's structure cells being inv. μΔ′ acts on invertible cells between parameter maps by INIT-J2 and uniqueness up to invertible cells, so only the strong level of INIT is used and (PW) is not needed. The result is in D, because INIT's comparison cells are inv. The laws come from uniqueness again. So Lemma P's induction on sources gets its nested case.

**3. `grpd_k` on an operation between `lim` objects** (§34.10 addition). In Gl, the displayed test is the same condition on the 𝒱-component. That condition is right orthogonality to Dᵐ → Dᵐ⁻¹ for m ≥ k, relative to the base. The class is closed under limits in the slice, contains the identities, and is detected componentwise on the pullbacks (2) and (3). The syntactic member keeps its derivation. So §34.7's existence step goes through with these operations among the marked conditions.

*Status:* **checked 2026-12-22 (`reviews/brep-matching-and-nested-gluing-check-2026-12-22.md` §§3–5).**
- *Item 1 holds.* Accessibility is (PAR)'s left-adjoint argument in the slice; filtered colimits commute with initial algebras only for finitary signatures. The change of base along f : M₀ → M is displayed recursion over μΔ′(f). Cells with a nested source can still carry `inv` or `ps`, and multimaps `mix`; these are covered as in the §34.10 follow-up.
- *Item 2 holds.* (h, μΔ′(h)) is a strong morphism of the joint signature, so its graph is a span model by induction on the nesting depth, and `rec` into it is the comparison.
- *Item 3 needs a relative test* in the unmarked gluing: S′(U) → G(S M) ×_{G(T M)} T′(U) is right orthogonal. The terminal algebra need not satisfy the test on the 𝒱-component alone, since G(p_M) reflects derivable marks only. The same holds for `grpd_k` on a based sort in §34.10: test X′ → GX ×_{GB} P_B. In the marked gluing the original test is right.
- *(B2) needs two more lines:* the heads of (C1)–(C4), and the evidence form `rel(p; e)`, which goes to rel(p_r; e_r) at each vertex.

### 35.6 Full with point-dependent bodies: where the G-gluing breaks, and the in-house state of the marked gluing [2026-12-22]

> **Checked 2026-12-22 (`archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §3): corrected in three places.** (i) The failure already occurs at closed points: FULL-uni at ⌜g⌝ conflicts with FULL-mark at ⌜1_p⌝. SUB-uni and (LAM-inv) are not affected by themselves; the tensor along cells outside D is. (ii) "Any repair is the marked gluing" is not shown. (iii) The table's ambient is wrong: without saturation, inv-intro is unsound. The right one is C, the inductive (∞,ω)-categories (saturated, not coinductively complete). There DESC is known (§22.2's sources are stated in C), and (INV-clock) fails.

**Where exactly G-gluing breaks.** §6.1's relative interpretation evaluates terms at tuples of **actual** syntactic inputs. So a dependent object D(y) is only ever interpreted at syntactic points, and invariance of the family y ↦ D(y) along G-paths is never asked for there. The one place it is asked for is **FULL-uni at a variable point**. For h : W → A with c(h(w)) inv at a variable w, the glued lift must exist at every upstairs point u of W. The image of u in GA is a syntactic point only up to a G-path, and the upstairs test at u must agree with the downstairs derivation at that representative. That agreement is the invariance that §35.1 shows no decidable rule can give. So the defect is confined to FULL-uni (and SUB-uni, LAM-inv) at variable points whose body has point-dependent objects. Introduction at closed or substituted points, FULL-mark and ι all glue as in the response.

**Consequence.** No choice of displayed data inside the G-gluing repairs this. Any repair must restrict the upstairs points u that FULL-uni must accept to those whose representative path is in D. That *is* the marked gluing (§35.3).

**State of (b), soundness in a non-saturated ambient.** Take Verity's model structure on stratified simplicial sets (weak complicial sets, not necessarily saturated; Verity, *Weak complicial sets I*, Adv. Math. 2008), with inv read as "thin".

| Former | Status in the non-saturated ambient |
|---|---|
| Free shapes, CaTT core | Street–Verity nerves of pasting shapes, with thin = identities. Expected |
| Limits and colimits | the model structure is combinatorial, so homotopy limits and colimits exist. Marked legs read thin. Expected |
| Gray tensor and residuals | Verity defines a Gray tensor on stratified sets and proves it compatible with the model structure (same reference). Expected; check the closedness at the ∞-level |
| INIT | initial algebras of accessible signatures in a locally presentable ∞-category. Expected, under the repaired grammar |
| Full, Sub | sub-objects on thin cells, closed under the operations by the complicial horn conditions. Expected |
| DESC | needs straightening for cocartesian fibrations of non-saturated complicial sets. **Not known** |
| (LOC-fib) | needs DESC's straightening. **Not known** |
| (INV-clock) | concludes from an infinite tower, so it fails without saturation. Needs a localisation (prompt 2(b)). **Open** |

So (b) is plausible for 1–4 and 6, and open for descent, localisation and the clock rule. (a), the presentation theorem for marked CaTT models, has no in-house approach yet. Both are what the outbox prompt asks. In-house work continues on (c) for formers 1–4 and 6, where the response's §§2–4 and 6 should carry over verbatim once paths are restricted to D.

### 32.4 DESC in route (B): adopting `marks-soundness.md` §11.3 (PRs 1539, 1548) [sketch, 2026-12-22]

> **Checked 2026-12-22 (`archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §2): (1) and (2) hold, with two reasons replaced.** *(1)(b):* ε^♮ is not inv. Transport along an inv α is instead the map between pullbacks induced by the cone re-pasted with α⁻¹, and its cancellation cells are inv by (LAM-inv). *(2):* the conjugators that live in Desc are not DESC fillers. They are lifts into pullbacks, inv by (LAM-inv). At each j they come first, then the filler, by (LIFT-inv).

This replaces §32's DESC item and §32.1's κ_v.

**Definition.** v^J's transition cylinder is the DESC_{k+2} filler of θ^J's transition, conjugated by inv cells:
- the restriction cells ρ;
- R_μψ ; β ≅ T(R_μ u^J);
- the base-change comparison β : σ*R_μ ≅ R_μσ*, with its naturality;
- the composition comparisons of R_μ and σ*.

ρ's transition is DESC_{k+2}'s restriction cell. Then v_τ ∈ D by (LIFT-inv) at R_μ. θ inv, as a mark or by evidence, meets DESC's cocartesian side condition (spec §9.2). κ_v (§32.1) is this cylinder at the constant point.

**(1) β ∈ D.** §32's glue item cited "DESC's restriction cells", R_μ glue(e) ≅ e. That is a different cell; β is the one needed. β : σ*R_μ ≅ R_μσ* compares base change before and after restriction. On each piece it is the canonical comparison between two iterated pullbacks along the same square (DESC-pb), so it is a pasting of the pullback former's comparison cells, which are inv by the head-mark clause of the limit former. Its naturality cells are pastings of the same cells and their whiskerings. So β and its naturality are in D by closure. The glue item's transitions use the same β, so they are covered too.

**(2) Coherence conjugators at higher faces (j ≥ 2).** At a j-face of the cube, the conjugators are cells between two pastings of the level-(j−1) conjugators. Each is the DESC_{k+1+j} filler of an identity relative to those boundaries: the comparison between two lifts of the same cell. So it is inv by (LIFT-inv) at R_μ, because its image under R_μ is a coherence over inv cells, inv by (COH-inv). By induction on j, every conjugator is in D. This is also the "one level up" step for glue and gp.

**(3) Adopted.** §32's DESC item and §32.1's κ_v now read as above. *Status:* sketch. Items (1) and (2) are new and unchecked.

**§34.9 update (S40, PRs 1524 and 1552; `slot-coherence.md` §§2.3–2.4, 4).**
- *Item 1 done.* The heads are inv (Agda: `kh`, KernelSlotCohExamples).
- *Item 2 done.* Slot laws inside a slot come from the inv-cell form, and ⟪L, α, R⟫ for inv α is an instance.
- *Item 3 done for D.* Naturality holds in every slot for derivably inv cells. Tower-only cells are §35.3's item, the marked gluing.

**Item 4 (mine) is unblocked.** Its two inputs are now available along D. Nest is a (SLOT-coh) instance. The slot action on the inv cell p ∘ (η ⊗ η) ≅ η is an instance of the inv-cell form, because that cell is a comparison of the free-object and tensor universal properties, hence inv. So "both composites restrict to the same diagram" holds by cells in D, and §34.9 item 4's contractibility argument (already checked, PR 1503) completes it. *Status:* sketch, at the level of its inputs.

**Still open for route (B):** the (HR) span-translation clause for the (SLOT-coh) heads (S40, in progress).

**§32.4 (1), corrected after the mark thread's reading (2026-12-22).** (2) and (3) passed. In (1), β on a piece x compares (ι^r_x)*σ*E with (γ_τ x)*(ι^{r′}_x)*E. These are pullbacks along the different maps σ ∘ ι^r_x and ι^{r′}_x ∘ γ_τ(x), which agree only up to the cocone cell σι^r ≅ ι^{r′}γ_τ. So β is the iterated-pullback comparisons pasted with the cocartesian transport along that cell. At the unmarked lax cocone cells it is also matched with γ's transition cylinders. Two ingredients are added:
- (a) *The cocone cell is inv,* by the colimit former's head-mark clause for the induced σ.
- (b) *Transport along an inv base 2-cell α : f ≅ g, f*E → g*E, is in D by evidence.* Its inverse is the transport along α⁻¹. Its cancellation cells are composites of ℓ^♮'s functoriality cells, the unit and ε^♮, which are all derivably inv.

β's naturality cells use the same two ingredients. With them, (1) is a sketch read by the mark thread.

**(B2) additions (after `reviews/brep-matching-and-nested-gluing-check-2026-12-22.md`, PR 1550).** That check's correction notes for §36.2, the §34.10 follow-up and §34.11 are in place at each section, and their conclusions hold. Two more lines for §33.1's (B2) list:
- *The heads of (C1)–(C4)* are marked inv by spec §9.3. They re-apply at each vertex as head-mark clauses, and their transition cells are comparison cells of the BREP universal property, in D by the same clause.
- *The evidence form rel(p; e)* translates componentwise, like `conj` and `can`. Its components are in D by induction, and D is closed under the conjugation it performs.
- *(T-hom-pt)'s premise* Γ, x y : ⊤ → C ⊢ Hom_C(x, y) trunc (n − 1), in an extended context, translates at each vertex in the same way as FULL-uni's premise: the data of the telescope are transported along the transition, and accepted by evidence (confirmed in `reviews/kernel-soundness-40-check-2026-12-22.md` §4; added after the consolidated reading, K4).

### 35.7 A smaller marked gluing: marks on cores only [in-house proposal, 2026-12-22]

> **Checked 2026-12-22 (`archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §4): fails as stated.** The S's are coinductively complete. So the displayed cell of a tower-only g is invertible, and σ on [⟦D¹⟧, Z] would put g in D. The displayed objects have to live in C. The limits row is about P_D only and can be reused there.

> **Second check 2026-12-22, independent of the one below (`archive/reviews/core-marked-gluing-check-2026-12-22.md`): the base definition fails.** (1) P_D is not a functor on the syntactic category enriched in 𝒱: ⌜g⌝ and ⌜1_p⌝ are joined there, so functoriality would join them in P_D A. (2) σ on cores does not determine σ on cotensors: a tower-only 2-cell γ : a ⇒ b puts ⌜a⌝ and ⌜b⌝ over one upstairs arrow, and §35.6's counterexample returns one dimension up. The syntactic computations of P_D(lim) and P_D(Full) stand, also for point-dependent bodies. The Full formula needs the base test too, and a displayed form of §35.2. The repair is to glue in C, as the other check below says. Do not build the tensor row on this definition.

§35.6 isolates the defect: glued points carry G-paths, and a dependent object y ↦ D(y) does not transport along G-paths. It does transport along D-paths (§35.2). The marked gluing of §35.3 changes the whole ambient to make D-paths the only paths. That needs (a) and (b), which are large. Here is a smaller variant, inside 𝒱, that changes only the **cores**.

**The D-core.** For a closed object X, let P_D X be the realisation in 𝒱 of the sub-CaTT-model of closed terms of X whose positive-dimensional cells are in D. D is closed under the CaTT operations, under (DES) inverses, and under evidence. So P_D X is an ∞-groupoid, with a map π_X : P_D X → (GX)^≃ into the core of GX. π_X is not an equivalence in general: a tower-only g is a path in (GX)^≃ but not in P_D X.

**Core-marked glued objects.** An object is (S, X, s, σ):
- s : S → GX, as before;
- σ : S^≃ → P_D X, with π_X σ ≃ s^≃.

A map additionally carries a map of σ-data over the core of the base map; base maps act on P_D by functoriality, since they preserve D. Homs are (1) pulled back along the σ-compatibility. This is again an oriented category: σ-data compose and form a pullback of homs.

**Why it removes §35.6's defect.** An upstairs point u of a glued object now comes with σ(u), a syntactic point up to a **D-path**. A dependent object D(y) is glued as a family over S_A by transport along P_D A, which exists by §35.2. In particular, the relative test of FULL-uni at u is the test at any representative of σ(u), and these all agree. In the checker's example, ⌜g⌝ and ⌜1_p⌝ are not joined in P_D A, so no glued point lies over both, and nothing forces FULL-mark at the wrong syntactic point.

**What has to be checked, by former.** For each former, the relative construction must extend to σ. This amounts to P_D commuting with the former as far as the universal property needs:
- *Limits.* P_D(lim^M X_i) → lim^M P_D X_i must be an equivalence of ∞-groupoids.
  - It is essentially surjective because the limit's introduction rule accepts cones whose comparisons are marked inputs, and D-cells are.
  - It is fully faithful because the universal property at the next level uses the same introduction with D-comparisons.
- *Free shapes.* P_D⟦Θ⟧ receives the core of Θ. The invertible cells of F(Θ) are coherence terms, inv by (COH-inv).
- *Full, Sub.* P_D(Full) is the full sub-∞-groupoid of P_D A on points passing the test. This holds by §35.2's transport and FULL-mark.
- *Tensor.* P_D needs a lax monoidal structure. It holds along D by (SLOT-coh)'s naturality for D-cells (S40, PR 1552), which is exactly what the defect of PR 1500 lacked.
- *INIT, descent, localisation.* Their relative constructions are maps out of, or fibres over, data that already carry σ. σ for the outputs is built by the same universal property at marked inputs.
- *Binders.* Route (B)'s spans have transition cells in D, so they are spans in P_D. Theorem R for the core-marked Gl^J is then the same statement with D-paths at the apex.
- *Final step (§1 of the response).* The hom from the terminal object to (P, ⟦P⟧, e_P, σ_P) is still P, provided σ_P is determined by e_P on cores. That holds if P^≃ → P_D⟦P⟧ is an equivalence onto the image of P's core. Expected, by the free-shape item.

**What this avoids.** No new presentation theorem, (a), and no non-saturated ambient, (b). Everything stays in 𝒱. The cost is one coherence statement per former: P_D commutes with it at marked inputs. If that holds, C5⁺ for Full with point-dependent bodies, the tensor along D, and BREP-β (with route (B)) all follow. The clock rule needs nothing, since 𝒱 stays complete.

**Main risk.** Fully faithfulness of P_D at the limit and tensor rows at every level. That is the same tower question one level up: a D-path between cones gives a D-path between limits, but a P_D-path between limits must come from one between cones. That direction uses the limit's universal property **at marked higher inputs**, which the kernel has (marked higher legs, §3 of the response).

*Status:* proposal, unchecked. Next: write the limits row in full, then Full.

**§35.7, the limits row written out [sketch].**
- *Correction to the statement above.* P_D X has **all** closed points as objects; only its positive-dimensional cells are restricted to D. So P_D(lim^M X_i) is not lim^M P_D X_i. The objects of a marked lax limit are cones whose unmarked comparisons need not be invertible.
- *The right statement.* P_D(L) ≃ Cone_D(X_•): the ∞-groupoid whose objects are closed syntactic cones (components, comparisons, marked comparisons inv) and whose cells are modifications with every component in D, at every level.
- *The map.* A point of L restricts to its cone along the legs. A D-path restricts to a D-modification: its components are whiskerings of a D-cell by legs, which stay in D.
- *Essentially surjective.* The introduction rule turns a cone into a point, and the β cells are comparison cells, hence in D.
- *Fully faithful at every level.* A D-modification between the cones of two points gives, by the universal property at the next level, a cell between the points whose restriction is that modification. That cell must be **in D**. Its restriction is in D, and restriction along all the legs is jointly fully faithful on homs, by the universal property. So this is an instance of the (LIFT-inv) pattern with Φ = restriction along the cone. **Limits are not on (LIFT-inv)'s current list** (Λ, FULL, SUB, DESC at full μ), unless limits are derived through BREP. That has to be checked (`marks-soundness.md` §11). If they are not derived that way, the list needs the limit former's induced cells, which is sound by Prop. 11.1 case (b), since restriction along a limit cone is mono on homs.

So the limits row reduces to one mark question: are a limit's induced cells inv when their restrictions are? I have asked the mark thread.

**§35.7 limits row closed at sketch level (mark thread, 2026-12-22).** Limits are derived through BREP (spec §6.1, lim_Γ[γ] = ∀().(Γ, γ), and marked limits as lim_{Ψ^μ}[γ∘π]). So the induced cell into a limit from a D-modification is a Λ on cells, and it is inv by (LAM-inv). The same goes for colimits, FREE, INIT and the §9.7 localisation, where the cell out of a colimit is Λ at the generic model. No new clause is needed. Fully faithfulness of P_D(L) ≃ Cone_D(X_•) therefore holds at every level, and the dual statement holds for colimits. **Next row: Full** (P_D(Full) as the full sub-∞-groupoid on test-passing points).

**§35.7, the Full row [sketch].** Let F = Full(A; x. c(x) inv), with ι : F → A.

1. *P_D F is the full sub-∞-groupoid of P_D A on the points a with c(a) inv.*
   - Objects: every closed point z of F is joined to ⟨ιz⟩ by the η comparison, which is in D. Every a with c(a) inv lifts to ⟨a⟩.
   - Cells: the cells of F between ⟨a⟩ and ⟨a′⟩ are the cells of A between a and a′, by FULL-uni on cells. A cell of F is in D iff its image under ι is: (FULL-inv) gives one direction, and closure under whiskering by ι gives the other.
2. *This sub-∞-groupoid is replete in P_D A.* If e : a ≅ a′ is in D and c(a) is inv, then c(a′) is conjugate to c(a) by D-cells (§35.2), so c(a′) is inv. P_D-paths therefore never leave the sub-∞-groupoid, which is the invariance that G-paths lacked.
3. *Glued Full.* Over a glued A = (S_A, A, s_A, σ_A), put
   S_F := S′_A ×_{GA} GF,
   where S′_A ⊂ S_A is the set of upstairs points u at which the upstairs test holds, and σ_F is σ_A restricted to S′_A, landing in P_D F by 1 and 2. The relative test at u is now read at any representative of σ_A(u). By 2 the representatives all agree, so it is well defined.
4. *Universal property.*
   - **FULL-uni at a variable point.** For h : W → A whose test holds at a variable w, the derivation is interpreted in Gl on the open term over W. That gives the upstairs test at every upstairs point of W, and σ_W supplies the D-representatives. So the lift lands in S_F.
   - **FULL-mark and ι** are the restrictions.
   - **§35.6's counterexample is excluded.** ⌜g⌝ and ⌜1_p⌝ are not joined in P_D A, so no glued point lies over both.

*Status:* sketch. With the limits row, this covers limits and Full in the core-marked gluing. The tensor row, which needs P_D lax monoidal along (SLOT-coh)'s D-naturality, comes next. Sub is the same as Full, using its wide test.

### 36.3 Coherence of ν along composites (2026-12-22)

§36.2 gives ν_σ(c) for one composite. For composites of any length, the argument is `reviews/marked-gluing-nu-coherence-second-reading-2026-12-22.md` §2 (PR 1600), which repairs the section argument of PR 1595.
- Put the initial model M in front of every simplex.
- Use only the faces that insert the end 0.
- The comparisons then form a semi-simplicial map into the trivial fibration 𝓔_{c[M]/} → 𝓜_{M/}, so each is fixed by c[M].

It needs neither Harpaz's theorem nor a path direction. For the strict interpretation, use Lemma C of the PR 1595 review, which asks for strictness on end faces only. **The repair is checked** by the original proof's author, who withdraws steps 1, 4 and 5 of the earlier §2.4 (PR 1603, review §2.5). Four points are written out more fully there:
- η lies over ω, so no transport is chosen and faces stay strict.
- The data for e form the horn at the vertex M, which the left fibration fills directly.
- Bodies of dimension k use the fibration from cells to their boundary pairs.
- The result holds over all of 𝓜, because 𝓜_{M/} → 𝓜 is a trivial fibration.

All of this is by argument; nothing is machine-checked.

## 37. Researcher response to homotopy-canonicity-marked-gluing (2026-12-22): fold-in, before the checks

The response is `conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md` (filed, §38.5), with three parts: `-presentation` (I, presenting the marked core), `-relative.md` (II, relative completion and the clock) and `-descent.md` (III, strong descent). Checks are split two ways: Parts I and II with "Check the strict inner interchange proof", and Part III and the analysis with "Verify the repaired inner interchange proof". *(At the time of writing nothing below was checked; both checks have since passed, §§38.4–38.5.)*

**Claim.** For formers 1–8 together, with arbitrary bodies, every closed cell a : e_Θ w → e_Θ w′ between literal ends is joined **by a cell in D** to e_Θ v for a CaTT term v. This is the marked form of C5⁺, which implies the ω-weak form.

**Method.**
- Glue (S, X, s) over the *marked* presentation E_D of the core (Part I), in the inductive ambient C, with right maps for the factorisation of Part II. Paths in GX are then marked.
- Constructions are relative to the specified syntactic output (§1), as in the first response.
- Full (§4): a simultaneous induction on terms and evidence shows every output transports along marked equivalences. So Full's test, including objects depending on the point, is a union of components. This is §35.2 made into the core of the argument.
- INIT (§3) is §34.7's slice construction. §5 builds the span translation for signatures by letting all vertex sorts vary as fibres of one endomorphism, which avoids recursion over a fixed base.
- Binders (§6): ν_σ(c) from the graph of h_σ, normalised by q = Λ(F(h_var)) with inverse π_M. Its formula is
  β_σ(c) ≃ ν_σ(c) ∘ (ρ_σ c[M]) ∘ (π_σ θ_c),
  with θ_c = η_f ∘ (Λκ′)⁻¹ independent of σ. This is the same shape as the checked replacement proof of §36.2 (PR 1550).
- Clock: relative localisation (Part II). The unrestricted inductive ambient fails, and Part II gives a counterexample.

### 37.1 What it gives C5⁺, if it holds

| Kernel row | Covered by | Notes |
|---|---|---|
| core, ⟦Θ⟧, limits and colimits at every marking | §§1–2 | as before |
| tensor and residuals | §2, along D | uses exactly (SLOT-coh)'s D-naturality (PRs 1524, 1552). It "never tensors a tower-only identification in a slot", which answers PR 1500's point |
| INIT, repaired grammar | §3, §5 | strong maps, at space level |
| DESC (partial and full μ) | Part III | uses the marks on naturality cells for cocartesian input (PR 1525) |
| (LOC-fib) with transport stability | §5.3, Part III §3 | the sound reading |
| Full and Sub, arbitrary bodies | §4 | closes §§35, 35.6 |
| BREP / closed binders | §§5–6 | closes §36's open step, including the match in D |
| marks: inv, evidence, clock | §1, §4, Part II | |

**If it holds, every row of §34.4's list is closed except the items below.**

### 37.2 What it leaves out (owned here unless stated)

1. **Nested sources (PAR).** The prompt's former 4 has no nested μΔ′ in sources, and §5.1 is many-sorted but not nested. §34.11 items 1–2, checked in PR 1550, should transfer, because they use only the slice construction and Lemma P on the joint signature. They still need to be restated over E_D.
2. **Sorts over fixed bases** (signatures by construction, PR 1532). The prompt has no bases. §34.10 carries over, with the base model as the displayed terminal algebra.
3. **Marks other than inv.** The prompt's judgment is inv only, so gap marks, `ps`, `grpd_k`, `linv_p`, `trunc n` and user schemes are not covered. Built-in marks are replete readings, and §4's transport makes any replete test a union of components. So each should pass the same way, with the relative tests of PR 1550 §34.11 item 3. User schemes without a replete reading stay excluded.
4. **(SLOT-coh)'s span clause.** §5.3 tests slot coherence "on the compatible squares", which are invertible. S40's open item, the (HR) clause for the slot heads (objects moved by inv maps, nodes by cells between composites), is the same requirement. It needs to be checked that §5.3's use is within what (SLOT-coh) will admit. Owner: S40, asked.
5. **Ambient mismatch.** The response's ambient is inductive (Part I), while Theorem K uses 𝒱 = ∞Cat^coind. The conclusion is syntactic (cells in D), so this affects only the presentation input. Part I relies on our unit-condition r4–r5 results (natural chart comparison, right frames in the inductive presentation before Q). That reliance should be confirmed against those notes.

### 37.3 Comparison with §35.7

§35.7 keeps 𝒱 and adds a D-core lift σ to every glued object. The response changes the presentation instead: E_D, whose paths are marked. Both make the Full test transport along marked paths only, and both reduce it to §35.2's transport. The response's version is more uniform: it does not need P_D to commute with every former. §35.7's limits and Full rows are consistent with its §§2 and 4. **§35.7 is paused**, and kept as a fallback if Part I or II fails its check. If Parts I–II pass, §35.7 is superseded.

### 37.4 Filing plan, once both checks report

- Move the prompt, correction, analysis and Parts I–III to `conjectures/answered/` with dated names, plus a corrections file.
- Update §37.1's table with the verdicts.
- Close the E11 rows the response covers, and keep 37.2's items open with their owners.

## 38. Fold-in: check of §36.2, §32.4 and §35.6–35.7 (`archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md`, PR 1568)

**§35.7 is withdrawn.** Marks on cores inside 𝒱 fail as stated (review §4). Let g in Z be a cell with derivable inverses at every level and g ∉ D. Every cell of g's tower is a closed term, so it has a displayed cell in S_Z. S_Z is coinductively complete, so the displayed cell of g is invertible. Then ⌜g⌝ and ⌜1_p⌝ are joined by a path in the core of S_A, and σ_A sends that path into P_D A, which would put g in D. This uses nothing about Full. **The displayed objects must live in C, the inductive (∞,ω)-categories,** as the marked-gluing response does (§37). §35.7's limits row is about P_D only and can be reused there. §37.3's fallback plan is withdrawn with it: there is no in-house fallback inside 𝒱.

**§36.2: passes.** The replacement proof holds. Added: for Φ ≠ X, name the comparison of Φ^Λ(Gr π_X) with the graph of Φ(π_X). It is the graph calculation of the response's §6 at a body Φ.

**§32.4: both conclusions hold, and two reasons are replaced.**
- ε^♮ is not inv. Transport along an inv α is a map between pullbacks, whose cancellation cells are inv by (LAM-inv), not by ε^♮.
- The conjugators that live in Desc are pullback lifts, not DESC fillers. Their marks come from the limit's induced cells, which is (LAM-inv) again.

**§35.6: three corrections.**
1. *The failure already occurs at closed points* (W = ⊤). The conflict is between FULL-uni and FULL-mark at two representatives. Testing at one representative loses FULL-mark, and testing at all of them loses FULL-uni.
2. *SUB-uni and (LAM-inv) are not affected by themselves.* They meet the defect only through a Full inside a term. *The tensor is affected* along cells outside D. Arbitrary BREP bodies are the third case.
3. *The ambient table was wrong.* In non-saturated complicial sets, inv-intro is unsound (the walking isomorphism with only degenerate 1-simplices thin), so saturation is required. Also, "any repair is the marked gluing" does not follow: restricting bodies, or canonicity at all closed objects together, are other ways.

**§35.6's table, reworked in C** (inductive, saturated, not coinductively complete):

| Former | In C |
|---|---|
| Free shapes, core | Street nerves of pasting shapes; no non-identity equivalences |
| Gray tensor | Campion, Cor. 3.15; Ozornova–Rovelli–Verity 2007.01235 (saturated N-complicial) |
| Limits, colimits, INIT, Full, Sub | as before |
| DESC | **known**: the sources (Loubaton, Gepner–Heine) are stated in C (§22.2). The §22 transfer is not needed |
| (LOC-fib) | proof via C, then transfer (row 23); expected directly |
| (INV-clock) | **fails in C** (Part II §1's example, checked at the strict level). The response's relative localisation handles it over the syntactic clock |

**F1-dependent steps to redo in C (with "Settle the kernel mark judgment").**
- `marks-soundness.md` Prop. 11.1 (a) and inv-intro's proof (§5): direct arguments. An equivalence of homs reflects invertible cells, and a cell with two inverses and invertible cancellation cells is invertible by completeness at the finite level, which C has.
- **Lemma T** and any scheme read through towers need coinductive completeness. In the marked gluing they are used only on the syntactic side (marks are syntactic derivations, §6.2 of the first response), so the displayed side never reads a tower. I'll confirm that with the mark thread.

### 38.1 §37.2 item 4: S40's answer on the slot-head (HR) clause (2026-12-22)

S40 says the marked-gluing analysis §5.3 slot step falls inside the (HR) clause it plans to state. That clause is an **extension** of slot-coherence §2.4, not a derived consequence. Conjugation is ruled out, because the object legs in §5.3 are arbitrary maps, not inv.

The clause is (SLOT-coh) over the cylinder context Π^I. It has:
- two copies of Π;
- an unmarked node e_x : x₀ → x₁ for each object x;
- an inv square s_f : f₁ ∘ ⟪L, e_xs, R⟫ ⇒ e_y ∘ f₀ for each node f.

S40's soundness sketch, not yet checked: orient the relations toward the leaves. With Π linear there are no critical pairs, so the device stays discrete. The argument uses only the squares' invertibility. Directed spine cells are not covered, and §5.3 does not need them.

S40 will write it as slot-coherence §2.5, encode it in Agda, and send it for an independent check. **Status of item 4: pending S40's (HR) clause.**

### 38.2 Second check of §35.7 (`archive/reviews/core-marked-gluing-check-2026-12-22.md`)

It agrees with PR 1568's review §4 that §35.7 is withdrawn, for two reasons:
1. P_D is not a functor on the 𝒱-enriched syntax. Asking only that a σ-filler exist does not help, because full subobjects in 𝒱 are replete.
2. σ on cores does not determine σ on cotensors. A tower-only γ : a ⇒ b gives §35.6 one dimension up.

**What stands:**
- P_D(lim) ≃ Cone_D, for limits with no unmarked comparison;
- P_D(Full) as a replete full part, also for point-dependent bodies such as D(y).

**Full row, two fixes if the row is reused:** (i) S′_A needs the base test too; (ii) the displayed test must be invariant along Φ(e), which needs a displayed form of §35.2.

**Repair, owned here (corrected 2026-12-22 by the reviewer, PR 1572).** The reviewer's candidate glues along S → G_D X, the Segal Θ-space of closed θ-diagrams with D-paths. D contains every cell with finite inverse data, so G_D X is Rezk-complete at each level and fails only coinductive completeness. It lies in C. **So the repair is the gluing in C that the researcher response uses (§37), which is under two checks; no separate fallback is needed.** The §37 §4 check must confirm two things: that it transports the displayed objects along D-paths, not only the test, and that its Full object requires the base test as well as the upstairs one. The reusable pieces above are what I'll carry into the C route's limits and Full rows.

### 38.3 §32.4 and the Desc^μ repair at marked index 2-cells (review `archive/reviews/kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §6)

Spec §9.2 puts no invertibility condition on the family's cell over a marked index 2-cell α, and without one the rule is unsound. The repair proposed in the collapse-test review marks K_α : α_! ∘ Ē_f ⇒ Ē_g inv at a marked α. Its owner is "Settle the kernel mark judgment". With that repair, §32.4 (1) and (2) hold, with one more component:
- **(1)** β gets a component at K_α.
  - Its pullback part is covered by the (LAM-inv) argument.
  - Its transport part compares ℓ^♮ at two points of (p ↓ X)^♮ joined by an inv cell, so it is inv by (OP-inv), even when γ(α) is not inv.
  - **New (B2) line:** the mark on K_α^J.
- **(2)** The new conjugators are of the same two kinds. ϑ_τ is inv, so it meets the new condition.
- (LIFT-inv) at R_μ also needs the repaired Desc^μ.

**Rule settled 2026-12-22 (PR 1605, spec §9.2).** At d = 2 it is exactly K_α inv, so this reading stands. Two additions:
- At d ≥ 3, κ_v is built from the boundary comparisons, and the transport alternates by parity. At odd d it sits at the target, because CF-hom's hom maps are cartesian. At d = 3: κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f). β gets one component per marked entry of each dimension, each argued the same way, and (B2) gets the matching marks on κ_v^J.
- k-cells of Desc^μ have inv components at every marked entry. This closes the same hole for DESC_{k+1}, and it gives θ's comparisons inv along marked variables for free, for (LIFT-inv) at R_μ and route (B).

Maps over unmarked 1-cells are not required to be cocartesian. This settles (R1) of the marked-gluing filing (§38.5 item (f)). This is unchecked (by hand). It goes into the same independent check as §32.4 once the rule is settled.

### 38.4 Parts I–II of the marked-gluing response: checked, no gap (`reviews/marked-gluing-parts-1-2-check-2026-12-22.md`, PR 1579)

Both parts are relative to unit-condition r4/r5, which are verified. That closes §37.2 item 5's reliance question for Parts I–II.

- **Part I.** The marked core is presented in C, the inductive (∞,ω)-categories, and a closed cell is an equivalence there exactly when it is in D. This is requirement (a) of §35.3, and it **replaces §35.7** (withdrawn, §38) as the way marks enter the gluing.
  - Shorter route for the write-up: one algebra with objects (x, m), m ∈ ℤ, and homs H(x, y)[n − m] for n ≥ m, with the arrows id : (x, m) → (x, m+1) inverted. Known (X) is then applied once and gives all coherences (review §1.2).
  - The semantic half of I §5 is formal (review §1.3).
- **Part II.** The factorization holds and was reproved from the definitions.
  - The clock fails in C and holds relative to its syntactic instance.
  - The strengthening to higher degree works because the kernel's clock acts by precomposition. A mirrored clock would need a lax colimit instead of the lax limit (review §2.2).
  - Spec §3.7 is corrected: the clock is sound only in coinductively complete models.

**Status:** C5⁺ in the marked form now waits on Part III and the analysis file, which "Verify the repaired inner interchange proof" is checking, and on the §37.2 items.

### 38.5 Analysis and Part III checked; response filed (2026-12-22)

The analysis and Part III pass with no gap at argument level for formers 1–8 under the corrected rules (`archive/reviews/marked-gluing-response-analysis-check-2026-12-22.md`, PR 1583). With §38.4, both halves are checked. The response is filed in `conjectures/answered/` with readings (R1)–(R3) in `archive/conjectures/answered/homotopy-canonicity-marked-gluing-corrections-2026-12-22.md`, and the outbox prompt is retired.

Both Full questions from §38.2 are confirmed: displayed objects are transported along D-paths, and the base test is part of the Full object.

**§37.1's coverage rows close at argument level, under (R1)–(R3).** (R1) is the Desc^μ repair of §38.3.

**Still open before C5⁺ for the whole kernel:**
- (a) nested sources (PAR);
- (b) based sorts;
- (c) Sub as a target;
- (d) marks other than inv;
- (e) the slot-head (HR) clause (S40);
- (f) Desc^μ K_α (mark-judgment thread);
- (g) a second reader for the Reedy rectification at the end of §5.3 and for ν's higher coherence along composites (requested).

Items (a)–(d) are mine.

### 38.6 Second reading: rectification and ν coherence (`archive/reviews/marked-gluing-rectification-and-nu-coherence-2026-12-22.md`, PR 1595)

Item (g) of §38.5 is closed, with one repair.

- **Rectification (analysis §5.3) holds after a repair.** The text uses, at a degenerate input, the chosen lift pulled back along the projection. That lift lies over s(f^J[a]), but the rule must return one over f^{J×Λ}[s(a)]. These differ at a coherence head, where the transition is the (HR) cell.
  - **Repair:** ask for strictness on end faces only. The semantic diagrams Y and Z keep strict projections. The interpretation gets a chosen path to the constant diagram, compatible with faces (review §1.5, Lemma C).
  - The span H ← M → S(Y) of Part I §4 also removes the need for a strict unit natural in J.
- **ν's coherence (analysis §6) holds for composites of any length.**
  - Values of the body c on Λⁿ-models extend to a section of the left fibration over glued models with fibre Map(W, F(σ)).
  - M is initial there, so the section is fixed by c[M], with value ν_σ(c) at h_σ.
  - The cubes reduce to simplices because Λⁿ → [n] is a localization whose simplicial faces are end faces.
  - **Proof corrected (2026-12-22, `reviews/marked-gluing-nu-coherence-second-reading-2026-12-22.md` §§1–2).** The faces used there do not satisfy the simplicial identities (d₀d₁ ≠ d₀d₀). The repair puts M in front of every simplex and uses only faces that insert the end 0. It gives a semi-simplicial map 𝓜_{M/} → 𝓔_{c[M]/} into a trivial fibration, and does not need Harpaz's theorem.

So the response is read in full, relative to (R1)–(R3). For BREP, §36 now uses Lemma C and the section argument. **Still open for the whole kernel:** §38.5 items (a)–(f).

### 38.7 Marks in C without F1 (`marks-soundness.md` §12, PR 1611, "Settle the kernel mark judgment")

- **inv-intro holds in C.** The evidence is finite, so the bi-inverse lemma applies directly.
- **Prop. 11.1 is restated in two cases, neither using F1:**
  - (a′) R is an equivalence on homs. This covers Λ / (LAM-inv).
  - (b′) R is an equivalence followed by a replete sub-object closed under the inverses and witnesses of ambient-invertible cells. This covers FULL, SUB, and DESC at every μ.
- **Lemma T:** the ⇐ direction holds in C, and the ⇒ direction fails there. So, besides (INV-clock), two kinds of `inv` conclusion rest on an infinite tower:
  - entailment certificates into Inv;
  - projections onto Inv-marked clause cells of a user scheme with a cyclic certificate (fixE, spec §3.9).

**New item (h) for the gluing, owner this thread.** D, as Part I uses it, must not contain cells whose `inv` comes only from those two sources. Otherwise a cell is in D on the syntactic side, but its displayed image in C need not be an equivalence. There are two readings:
- (h1) Define D for C5⁺ as the cells marked `inv` by finite evidence, or by clauses that pass (a′)/(b′). Read tower-sourced marks as Inv-tower marks, which the gluing treats like the clock: relative to the syntactic instance, as in Part II.
- (h2) Keep them off the displayed side.

(h1) is the general one. It needs Part II's relative localisation to cover entailment certificates and fixE projections, and not only the clock. I'll attempt that: both are tower conclusions read by precomposition with a syntactic certificate, which is the shape Part II §2 uses.

Clause-by-clause recheck of `marks-soundness.md` §3 in C: open, owner "Settle the kernel mark judgment".

### 38.8 §37.2 item 4: slot-head (HR) clause merged (`slot-coherence.md` §2.5, PR 1599, S40)

The independent review gave PASS WITH FIXES, and the fixes are applied. The clause is the rewriting form of (SLOT-coh): inv 2-cells between composites are read as rules on planar trees, which must be LPO-oriented with no critical pairs. Lowest maps are compared by normal form.

Over the cylinder Cyl(Π) of a bare Π it gives:
- the squares S_m : m₁ ⇒ e∘m₀;
- (HR) for each bare head c : s ⇒ t, as the cell c₁ ; S_t ⇛ S_s ; (c₀ ▹ e).

That is exactly what marked-gluing analysis §5.3 uses, with arbitrary object legs and slot functoriality only on invertible squares.

The squares and the head-level 3-cell are Agda-checked (`cyl-kernel`, `cyl-type`, `hr-head`), together with the refusals. Soundness is at argument level: Alg_P ≃ Fun(Δ¹, Alg_{O_Π}), discrete, by an operadic Squier argument.

**Item 4 is closed for bare Π.** Still open (S40): heads over a Π that has inv cells. Their cylinder needs 3-cell fillers for the critical pairs between α₁ and s_g. The gluing needs that case only if a slot head's signature itself carries inv cells, so it stays a listed input of C5⁺ with S40 as owner.

### 38.9 (R4′): DESC at unmarked index cells of dimension ≥ 2 (`archive/reviews/desc-lax-index-cell-check-2026-12-22.md`, PR 1625)

The correction's former-5 wording allowed any lax cell over an unmarked index cell of dimension ≥ 2. That rule is unsound: it proves ∅ ≃ ⊤. Spec §9.2 after PR 1605 has the same defect.

The response's proof survives with one more reading, **(R4′): the family's cell over any index cell of dimension ≥ 2 is pseudo-natural in the fibre**. Part III §2 already works with functors into the cartesian-enriched classifier, and nothing else uses descent at such cells. (R1) is still needed for marked cells. (R4′) is in the answered/ corrections file.

**Kernel:** "Settle the kernel mark judgment" is restating spec §9.2. Once the new statement lands, I reread the DESC row (row 21 of the table, and route (B)'s DESC lines) and §38.3's argument for §32.4 against it. I expect no change to §38.3: its components sit at marked entries, and a pseudo-natural cell at an unmarked index cell gives β a component covered by the same (LAM-inv) argument. That reading is unverified until the rule lands.

### 38.10 Reread of the DESC row and §38.3 against restated spec §9.2 (PR 1639) [in-house, by hand, 2026-12-22]

New form. E_v over a variable v : x → y of dimension d ≥ 2 is a map (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y over γ(v). It is pseudo-natural at vertical cells and free at cocartesian lifts, with κ_v inv at marked v. The marked cotensor is defined by maps W × ⟦D¹⟧ → E, and Fib(X) includes the triangle cells of ℓ^♮ ⊣ r^♮. DESC₀, DESC_{k+1}, DESC-cc and the R_μ equivalence are unchanged in form.

- **DESC row (row 21, and the DESC lines of route (B)).** Unchanged. The row's argument goes through the R_μ equivalence, which is step 2 of the new text with the corrected target. Pseudo-naturality at unmarked index cells is a constraint on the family, so the semantic family classified by DESC still exists (Part III §2: functors into the cartesian-enriched classifier), and the restriction only removes the unsound families.
- **§38.3, K_α components of β.** κ_v sits at the top cell of Dᵈ⁻¹, not on a restriction to its boundary.
  - Pullback part: unchanged, covered by (LAM-inv) for the pullback lift.
  - Transport part: inv by (OP-inv) alone. ℓ^♮ is a map, and the two points it compares are joined by an inv cell. Pseudo-naturality at vertical cells plays no role here, and an inv cell of the pullback need not be vertical.
- **(B2).** The mark on κ_v^J at marked v stays, and no mark is needed at an unmarked v. Two new lines are needed, both for declared marks: E_v's one boundary identification, and the triangle τ_ℓ, the only triangle kept since PR 1644.
- **Triangle τ_ℓ in Fib(X).** It is inv because Fib(X) declares it. ℓ^♮ ⊣ r^♮ is not an equivalence at the cones, since ε^♮ is not inv.

**Verdict, checked 2026-12-22** (`reviews/desc-by-construction-check-2026-12-22.md` §6, PR 1646): there is no change to the conclusions of §32.4 or §38.3. The reasons above are the checker's replacements.

## 39. The four kernel items left by the marked gluing [in-house, 2026-12-22, argument level, unchecked]

Setting: the marked gluing of the filed response (`conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`, "A" below), over E_D in C, with triples (S, X, s : S → GX), s right. A §1 is the criterion, A §3 signatures, A §4 point dependence and Full/Sub, and A §§5–6 spans and BREP.

Two pending rule changes are allowed for throughout:
- η in FULL, SUB and BREP becomes derived, with a triangle (`comparison-triangles.md` §4);
- (O-init) and (PW) are being repaired (ledger S82, D2 and D3).

§39.5 says what each change does to the four items.

### 39.1 Nested sources (PAR)

> **Checked 2026-12-22 (`reviews/kernel-soundness-39-1-39-4-check-2026-12-22.md` §1): the conclusion holds, check 3 does not.** S′ is not cartesian along change of algebra (counterexample there, with the pseudo join ⊤ ⋆ X ⋆ ⊤). A §3 needs only the forward comparison for sources, which displayed recursion gives. The parameters are the whole displayed earlier telescope, not only its carriers.

**Statement.** In A §3's recursion, a source μΔ′(X) (outer sorts occurring only in the sources of Δ′, spec §9.3) has a displayed value S′(μΔ′(X))(U) over G(μΔ′(M)) satisfying A §3's three requirements: accessible, functorial on strong maps of the earlier telescope, and cartesian along change of algebra.

**Construction.** Let S′(μΔ′(X))(U) be the displayed initial Δ′-algebra over the syntactic μΔ′(M), with the displayed outer carriers U as fixed parameters. It is built by A §3 applied to Δ′, by induction on nesting depth. Δ′'s own sources are accessible by the induction hypothesis, and its targets satisfy the target condition. So A §3's adjoint-functor argument gives the initial object in the slice over G(μΔ′(M)).

**Checks.**
1. *Accessibility.* This is (PAR)'s left-adjoint argument run in the slice, as the PR 1550 check corrected §34.11 item 1: initial algebras as a left adjoint to the forgetful functor from algebras with parameter, which is accessible. It does not rely on filtered colimits commuting with initial algebras.
2. *Functoriality on strong maps.* The parameters are the whole displayed earlier telescope, not only its carriers, since cell boundaries and diagrams in Δ′ may use outer operations (PR 1675). A strong map U → U′ of the earlier telescope makes the displayed initial Δ′-algebra at U′ an algebra at U, by restriction. The space of strong maps out of the initial one is contractible (A §3, last bullet), which gives the map and its coherences.
3. *Change of base* along f : M₀ → M is displayed recursion over μΔ′(f), which gives the forward comparison. **It is not cartesian** (PR 1675, counterexample in posets: the pseudo join ⊤ ⋆ X ⋆ ⊤, M = ⟦D¹⟧, U = {0}, M₀ = {1}). A §3 needs only the forward comparison for sources, so this is enough.
4. *Marks.*
   - A marked **operation** with a nested source would need its source to preserve limits (A §3, the correction to former 4). μΔ′(–) does not in general, and spec §9.3's target condition does not let a (PAR) source carry an operation-level `inv`.
   - Marked **higher cells** with a nested source are allowed: precomposition preserves equivalences (A §3). So are `ps` and `mix` on them, under §39.4.
5. *Transport (A §4).* An equivalence of parameters in D gives inverse changes of the Δ′-telescope. Both transported initial Δ′-algebras are initial in the same category, as in A §4's algebra bullet, so the transport is an equivalence in D, built from INIT's comparison cells.
6. *Spans (A §5, route (B)).* Lemma P's nested case is §34.11 item 2, checked: (h, μΔ′(h)) is a strong morphism of the joint signature, and its graph is a span model by induction on depth. A §5.2's diagram signature on spans takes the nested source to μΔ′ on the span of parameters, which is again a (PAR) source of the span signature. So A §5.3 applies unchanged.

**Status:** checked 2026-12-22 (`reviews/kernel-soundness-39-1-39-4-check-2026-12-22.md` §1, PR 1675). The conclusion holds. Check 3 is corrected above. Marks inside Δ′ use the induction hypothesis with §39.4.

### 39.2 Sorts over fixed bases (signatures by construction, PR 1532)

**Statement.** Let Δ be a signature built with its base model t_Δ (spec §9.3). A §3 holds for Δ when the carrier of a based sort r with base B_r is a right map
U_r → G(M_r) ×_{G(B_r)} S_{B_r},
where (S_{B_r}, B_r, s_{B_r}) is the glued interpretation of the fixed object B_r, and the displayed terminal algebra is the glued t_Δ.

**Construction.**
- *Bases are fixed closed objects.* Their glued interpretation exists by induction on the derivation of the signature, which builds t_Δ entry by entry. The glued t_Δ is a displayed Δ-algebra, because its marks are derivations, interpreted by displayed equivalences (A §1 item 2).
- *Limits of displayed algebras.* A diagram of displayed algebras over a diagram of models gives the carrier X_r := B_r ×_{lim B_e} lim X_e in the slice over the base. Here lim B_e is constant at the fixed S_{B_r}, so X_r = S_{B_r} ×_{S_{B_r}^{I}} lim X_e, which is the limit in the slice. This is the formula of the PR 1583 check §6, and with it A §3's creation of limits runs in the slice.
- *Fixed objects as targets over a base.* For d : S → T over s : S → T♭ with T relatively good, T′(U) ≃ G(TM) ×_{G(T♭)} T♭′(S_B), and d_U is defined by the two components of §34.10. If d is marked, S is relatively good too, and d_U is a pullback of equivalences (checked in `archive/reviews/init-base-rule-check-2026-12-22.md` §5, now over E_D).
- *Object marks on based sorts* are relative. The displayed test is U_r → G(M_r) ×_{G(B_r)} S_{B_r} right orthogonal to Dᵐ → Dᵐ⁻¹ for m ≥ k (PR 1550's relative test). The class contains identities, is closed under limits in the slice and under base change, and is replete.

**Checks.**
- *Change of base* along a strong f : M₀ → M is the identity on bases, since bases are fixed. So the carrier pullback of A §3 is a pullback in the slice over S_B.
- *Transport (A §4)* acts on carriers over a fixed base, so the base component of every transport is an identity.
- *Spans:* the base model is constant at every vertex. Lemma P for based sorts holds because a strong h's base component is the identity. The graph of h is then a span model over the constant base.
- (PW) is used for cells only, as narrowed by PR 1532's check.

**What the gluing proves about (O-init) (S82 D3), corrected by `archive/reviews/kernel-soundness-39-2-3-5-check-2026-12-22.md` (F4).** The relative test is always glued. When B carries `grpd_k`, the absolute mark is glued too, by composition through the pullback of S_B → GB. So the gluing matches the repaired rule exactly.

**Fixes from the check (PR 1669).**
- *F1, companions.* d° and r° are marked cell entries, glued by A §3. The glued t_Δ is a model because s[t] ≅ d♭ is inv. d_U's second component lies over the glued s, which may be any s, not only S(!); d♭.
- *F2, ⋆^{≤n} on a sort over B.* This is the §9.1 telescope in the slice, with a relative test on U_r → G(M_r) ×_{G(B_r)} S_{B_r} made of two conditions (corrected, PR 1677):
  - k-conservative, with k = max(n+1, 1);
  - right orthogonal to ∂Dᵐ → Dᵐ for m ≥ n + 2.

  Orthogonality alone is n-truncation for ∞-groupoids but not in (∞,ω): over ⊤, the walking arrow D¹ passes it at n = 0 and is not trunc 0. The intersection is replete and closed under slice limits and base change, so it is a mark in the sense of §39.4's lemma, and A §3's existence step goes through with it. Condition (d) is the `trunc` row's datum transport.
- *F3, `grpd_k` on a unary operation* (S lim, p♭ relatively `grpd_k`). The displayed test is that S′(U) → G(SM) ×_{G(TM)} T′(U) is right orthogonal to σ_m : Dᵐ → D^{m−1} for every m ≥ k. That is exactly "u is inv as soon as u ▹ p is", and joint detection makes this comparison the right test. The class is replete, contains identities, and is closed under limits and base change, so this is a mark in the sense of §39.4's lemma, with (d) from the `grpd_k` row's map-level datum.

**Read 2026-12-22** (PR 1677): F2 is corrected as above and F3 is correct. Both take (d) from the `grpd_k` and `trunc` rows of §39.4, which PR 1675 proved from the datum.

**Status:** checked 2026-12-22, correct with fixes (PR 1669); F2 and F3 are new.

### 39.3 Sub(T; π) as a target

Spec §9.3 (via `grpd-datum.md` (i)) lets X occur in a target under Sub(T; π), for T satisfying the target condition and π an inv profile.

**Two facts used (from the PR 1669 check).**
- G = E(⊤, –) commutes with Sub, since [⊤, Y] = Y. With a general weight, G(Sub) would have non-invertible lax cells and empty fibres.
- ι is mono, since replete wide inclusions are (−1)-truncated.

**Displayed target.** Write T′(U) for T's displayed target over G(TM). Set
Sub(T; π)′(U) := core_π(T′(U)) ×_{G(TM)} G(Sub(TM; π)).
Here core_π is the wide sub-object of cells invertible at the levels π names, with all retained faces. This is A §4's wide case ("the indicated core of S with retained faces") applied to the target.

**Checks.**
1. *Right over G(Sub(TM; π)).* By A §4's tower test for the wide case: an equivalence with retained boundary is never missing.
2. *Limits.* core_π preserves the conical limits in U, since a cell of such a limit is invertible exactly when its components are (joint detection, A §1). This fails for T's own lax cotensors (core[D¹, Y] ≠ [D¹, Y^≃]), which are not among the limits A §3 takes in the slice. Pullback preserves limits. So the target preserves limits in the slice, as A §3's second bullet requires, and it is accessible.
3. *Covariance on strong maps* is Sub(F) := ⟨F ∘ ι⟩ (`grpd-datum.md` (i)). Displayed, it is core_π applied to the displayed F, which keeps π-invertible cells.
4. *Change of algebra.* core_π commutes with pullback, because it is a right adjoint on the relevant slices. So the new displayed target is the pullback of the old one, as A §3's change of algebra needs.
5. *Marked entries with a Sub target.* A displayed cell into core_π T′(U) is an equivalence exactly when it is one in T′(U): the wide sub-object contains all equivalences and is replete. This is marks-soundness §12 case (b′). So a marked operation into Sub(T; π) is handled as into T.
6. *Transport (A §4).* This is the wide case of A §4's Full bullet, on retained disks.
7. *Spans.* Route (B)'s SUB needs no test at the ends (§28, (B0)). At the apex, core_π of the span target is the span of cores, because core_π preserves limits.

**Status:** checked 2026-12-22, correct with fixes, which are applied (PR 1669). The check also covers non-full profiles.

### 39.4 Marks other than `inv`

> **Checked 2026-12-22 (`reviews/kernel-soundness-39-1-39-4-check-2026-12-22.md` §§2–3): right approach, repairs needed.** (c) must be soundness *in the gluing*, not in C; that is open for (T-init) and (O-pd). A condition (e) is missing, that G sends m-derivations into P_m; it holds for every mark. (d) must include moving the boundary; it then holds for `ps`, `mix` (by `cut`, (×-out) and `conj`), `grpd_k`, `linv_p` and `trunc`, given that FULL-uni accepts a datum as evidence (spec §6.8, added). The user-scheme row is wrong: repleteness is automatic in C, and (d) needs a certificate or a general conjugation form.

**Lemma (mark transfer).** Let m be a mark of the kernel, read semantically as a class P_m of cells (or maps, or objects) of C. Suppose:
- (a) P_m is replete: invariant under equivalence, in the arrow category for maps.
- (b) P_m contains identities, is closed under the limits and base changes of A §3, and is detected on the relative pullbacks: the test on S′(U) → G(SM) ×_{G(TM)} T′(U), or on the base slice for based sorts.
- (c′) Every kernel clause concluding m is sound **in the gluing**: from premises that hold on triples, it gives P_m on the displayed part over the syntactic conclusion. Soundness in C is not enough, because the displayed part of μΔ or of a colimit is a displayed initial algebra or a right reflection, not that former in C (PR 1675 §2).
- (d) The kernel is closed under transport of m along D, including moving the boundary: a derivation or evidence form concludes m at a conjugate by `inv` cells, and at the image under a D-change of faces. For `mix` this uses cut, (×-out) and conj together. Evidence suffices. The lemma transports evidence, as A §4 does for `inv` and `ps`, and every cell of D carries finite evidence.

- (e) G respects m: a syntactic m-derivation puts the image under G in P_m. It holds for every mark in the table, because each has a use rule giving `inv` on closed cells: (PS-fac); (OBJ-k) and the relative rule with `rel`; `linv_p`'s datum use rule; `grpd` and the filler for `trunc`; (×-out) with (LAM-inv) for `mix`. It fails in the unmarked gluing, which is why PR 1550 needed the relative test.

Then the marked gluing, with "m" read on a triple as "the syntactic m-derivation, and the displayed component in P_m relative to the specified output", meets A §1's criterion for every former whose premises or conclusions use m.

*Proof.*
- A §1 item 2 reads a mark as the syntactic mark plus a displayed property, and (c′) supplies the displayed property at each concluding clause. (e) passes between the relative and absolute readings and gives (b)'s base change of a marked cell.
- Rules that *read* m: (PS-fac), (OBJ-k) and (OBJ-seg) are cellwise. (×-out) and marked evaluation need C1′ in C (`gray-cartesian-locality-classes`, Theorem 1.1). A displayed `mix` map factors through S_A × S_W over the syntactic factor, because the localisation is an epimorphism (PR 1675).
- A §3's existence step needs (b).
- A §4's transport assertion for terms that mention m needs (d) on the syntax and (a) on the displayed side. With both, the m-test in a Full body is a union of components, as for `inv`.
- Spans: (d) makes the span translation of an m-derivation a derivation at each vertex (route (B)'s (B2) lines).

∎

**Per mark.**

| Mark | (a) replete | (b) limits | (c) clauses in C | (d) transport along D | State |
|---|---|---|---|---|---|
| `ps` | yes, pseudo-ness | yes, factors through an epi natural in S (PR 1550) | cellwise | **yes**, `ps by conj(θ; e_θ, e′)` (spec §3.7) | **covered**: `marks-soundness.md` §3 holds in C (§12.4, checked in PR 1712; Campion Cor. 3.5 is about flagged categories and reaches C through Rezk completion, Cor. 3.15, because the shapes are gaunt) |
| gap `mix(A\|W)` | yes | yes, as `ps` | §12 (owner "Get the groupoid core by comprehension" for the gap clauses) | **yes, by evidence**: `conj(θ; e_θ; m)`, spec §8.1, at any gap and one level up under the cells clause (checked, `reviews/mix-evidence-2026-12-22.md`). θ ∈ D always carries finite evidence e_θ | covered |
| `grpd_k` | yes, orthogonality class | yes, relative test (PR 1550) | (c′): datum terms; (O-init-g) with ⊗ at k = 1 by the core coreflection; (T-init) §39.7 | **yes**, from the datum (PR 1675). FULL-uni accepts a datum as evidence (spec §6.8) | covered, (T-init) by §39.7 and §40 row 17 |
| `trunc n` | yes | yes | (c′) by datum terms for the per-former lemmas; **open for (T-init) and (O-pd)**, §39.7 | yes, from the datum (Lemma Tr) | covered: (T-init) and (O-pd) by §39.7, and (T-init) is also derived (§40, rows 17–18) |
| `linv_p` | yes | yes | (c′) via its datum terms | **yes**, from the datum (PR 1675) | covered (the carrier clause of S82 D4 is with its owner) |
| user schemes | automatic in C | per scheme, Theorem 9.5′'s hypotheses (`mark-schemes.md`, the natural reading: the ∀-factor is a space of natural sections over the core of the parameter object, closed under the limits and base changes of A §3) | (c′) per clause and per evidence form, below the table | **what can fail**: closure of the scheme's clauses under transport along D; with (CYL-ind), conj also carries ind, as the pasting of ind(d) with the interchange of the two conjugations; (S-∀-nat) is the instance | covered exactly when (d) holds for the scheme (PR 1675). |
| `inv` from towers (entailment certificates into Inv, cyclic fixE projections, (INV-clock)) | — | — | fail in C (§12, Lemma T ⇒) | — | item (h), §38.7: read as Inv-tower marks relative to the syntactic certificate, as A II does for the clock |

**User schemes with (CYL-ind), and its instance (S-∀-nat): (c′) at every evidence form.** For a general invariant A, the displayed part of ind(d) is the transport of d's displayed part along the contraction of the glued E_δ (Theorem 9.5′ item 8, *Gluing*), and the forms below are the case A := the cylinders of inst(e, −) (drafted against R1–R4 of `reviews/s-forall-nat-check-2026-12-22.md`; in house). For each form, how inst(e, −) and nat(e; d) are given in the gluing:
- *Neutral:* `!`, hyp(x) of (S-mark), (S-sub), and their (S-proj) and (S-∀) instances. nat is primitive. Its displayed part is the action of the displayed natural section on the glued path.
- *(opq-mark):* neutral in the syntax. The C5⁺ corollary is stated for unfolded terms, and a model interprets o as its body. No cell joins o[σ] to its body.
- *Computed* (evidence at a ∀-clause is defined as the recipe's natural section, `mark-schemes.md` Theorem 9.5′ item 9):
  - (S-coh′) and coherence cases: nat is a coherence comparison.
  - Closure and entailment certificates: these conclude only schemes without ∀-parameters (`mark-schemes.md` §9.2), so they have no ∀-instance of their own. Where a recipe uses a ∀-instance, its nat is the natural section of Theorem 9.5′ item 6′ (by finality over the core of the template's generic context, S2 of PR 2409), as in §46.4.
  - conj(c; e_c, e): the pasting described in the table row.
  - (DES) forms inv(…), dinv, dλ and dρ: inverse data, unique up to contractible choice.
  - Trunc fillers fill_C and ctr: unique up to contractible choice.
  - (S-intro) witnesses, (GRPD-intro) and (TRUNC-intro) with their (GLB) restrictions, and (GRPD-intro-rel): the witness term's action on d.
- *Property-valued R:* can, rel(p; e), cut(m; s), intro(e) and the other gap-mark forms. nat is a mark, so nothing is computed.
- *Tower-sourced:* clock (INV-clock), cyclic fixE, entailments into Inv. These are allowed as the evidence e, read as in item (h) of §38.7. They are allowed in the cells of a parameter cylinder d too (no R1, PR 2195). There the gluing displays them as equivalences (§46.3 step 1). In C's own interpretation they are not paths (§46.1).
- *Q-comparisons on d* are the primitive judgment e ≈_c e′, at every user scheme, glued as paths over c (§46.3 step 2).


**Status:** the lemma and table are written. Two inputs are asked of owners: the lemma for transport of `grpd_k` / `trunc` data along D (requested in grpd-datum §4), and (K2) for the map-level use rule. `mix` is covered by spec §8.1's conj evidence. `linv_p` waits on S82 D4. Item (h) is attempted in §39.6.

### 39.5 Effect of the pending rule changes

- **η derived (FULL, SUB, BREP), `comparison-triangles.md` §4.**
  - FULL's and SUB's (higher) clauses become fully faithful in the general form: lifts of α : u ; ι ⇒ u′ ; ι for arbitrary u, u′.
  - In the gluing, the displayed Full is a full sub-object on passing points (A §4), so its inclusion is fully faithful and the general lifts exist displayed, with identity comparisons.
  - For SUB the general lift carries its premise on u ; ι, since SUB's ι is not fully faithful (F5). Only FULL's lift is premise-free. The argument uses only lifts of inv ε, which meet the premise and lie in core_π. So derived η is glued with no new argument, and the triangle is the lift's comparison, in D.
  - For BREP, η := Λ(β_{π∘f}) is Λ on cells, glued by A §6 with (LAM-inv).
  - §36.2's θ_c = η ∘ (Λκ)⁻¹ stays a term in D, with η now that composite.
  - None of §§39.1–39.4 uses η as a primitive.
- **(PW), S82 D2.** None of §§39.1–39.4 uses (PW) beyond its narrowing to cells (PR 1532). §39.1 item 6 uses INIT at the strong level only.
- **(O-init), S82 D3.** The relative mark is always glued. The absolute mark is glued when B carries `grpd_k`, through S_B → GB (F4 of the PR 1669 check). So the gluing matches the repaired rule.
- **DES inverses (PR 1647).** The primitive ε⁻, η⁻, β⁻ and cone⁻ are replaced by DES inverses. This has no effect on the gluing, since DES is glued.

### 39.6 Item (h): `inv` from towers, relative to the syntactic certificate [in-house, 2026-12-22, argument level; independently checked, holds with A1–A4 of `reviews/kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md`, applied]

**Claim.** Let a cell c be concluded `inv` by a tower-sourced clause: an entailment certificate into Inv, or a projection onto an Inv-marked clause cell of a user scheme with a cyclic certificate (fixE, spec §3.9). Then in the marked gluing, the displayed cell over c is an equivalence. So such cells may stay in D, and reading (h1) of §38.7 holds without a separate Inv-tower mark.

**Proof.** It follows the pattern of A II §3, but it is simpler, because every entry of the tower is itself marked.
1. *The syntactic tower.* A cyclic certificate is a finite presentation of a reversal tower for c. Unfolding it gives terms
   - c = t₀, with inverse candidates t₁ˡ, t₁ʳ, which are the **recipe's own** clause cells s, s′ and not the (DES) heads at c (those are interpreted only after step 4);
   - cancellation cells t₂, …, at every level.

   Each is a term over the same context. Each marked entry is `inv` by its member: complete evidence, or an instance of an Inv-named template of the same family. Membership is syntactic (`mark-schemes.md` §9.2), so the entry itself is in D. The candidates s, s′ are equivalences in E_D because c, l and r are.
2. *Its image in E_D.* By Part I, every entry is an equivalence in E_D.
3. *The displayed tower.* Interpreting the terms gives, over each entry, a displayed cell in the hom H((S, X), (T, Y)) at the displayed faces, with the tower's laws interpreted as displayed cells (A §1, last paragraph: every closed cell has a displayed cell with a relative path). These form a reversal tower upstairs on the displayed cell over c. The relative paths are chosen as packages, compatible along the tower, by A §1's relative fibre argument applied entry by entry. The induction is on the evidence term, and its statement is: for every Inv-named template and every displayed interpretation of its context, the displayed root is an equivalence. The recipes' terms and `plain` members are proper subterms, so the tower is built without using the conclusion.
4. *Rightness.* The projection of H onto E(X, Y) is right (A §1, by Part II §2). By Part II §2's characterization of R, a reversal tower in an iterated hom of the domain whose whole image consists of equivalences has an equivalence as its root. Steps 2 and 3 supply such a tower, so the displayed cell over c is an equivalence.

∎

**Why this does not contradict Lemma T ⇒ failing in C.** Lemma T ⇒ is the absolute statement that a tower gives invertibility, and it fails in C because C is not coinductively complete. Here the tower is tested only relative to a right map whose target has every entry already an equivalence, which is exactly what R reflects.

**Difference from the clock.** For (INV-clock), Part II §3 had to show that the new cancellation cells built by the clock also project to equivalences, via the strengthening in the base. Here the certificate marks every entry, so that step is immediate.

**Scope (2026-12-22, `reviews/cyl-ind-attack-2026-12-22.md` §2).** The clock is not covered here but in Part II §3. If (CYL-ind) is added, projections πᵢ at ind evidence of a proof-relevant scheme need a line of their own, given here. *Projections at ind evidence* [sketch, from the review]: πᵢ(ind(A; e; δ′, c, q⃗)) is a new head, so by A3 it needs a cell in D joining it to a treated one. Apply (CYL-ind) to the telescope (a′, c, e′, q) at A := the cylinders from πᵢ(e) to πᵢ(e′), with base the identity cylinder. This turns the comparison q into an `inv` cylinder between the projections, clause by clause, each over the cylinders before it. The base is the identity cylinder for the first clause only. Later clauses' bases are moved along comp. So πᵢ(ind(e)) is joined to πᵢ(e) at the base, and the action of terms along c does the rest. Its displayed value is the transport of the displayed πᵢ(e) along these cells. For a cyclic scheme the later cylinders use the earlier ones literally, so the infinite family is compatible by construction. *Grammar condition* (`reviews/cyl-ind-final-text-check-2026-12-22.md` §1): a certificate member is `plain e` or `inst j σ`, with e and the evidence in σ complete. So the member `inst` (a call to a certificate still being checked) never occurs under ind, conj or any other form. *Finished* certificate evidence fixE is complete evidence and may occur anywhere, also in the cells of c, where §39.6's own row reads it. The condition is decidable (`inst` is a constructor of `Mem`, not of `Evd`) and stable under substitution.

**Inputs.** (i) For entailment certificates, closure of the certificate under the tower's entries, as in step 1. It holds by the certificate grammar, with syntactic membership. (ii) For fixE, the scheme's substitution clause, so that each projection is natural in the scheme's parameters and the unfolded terms live over one context. It holds: (fixE F ok j σ)[τ] = fixE F ok j (σ[τ]). (iii) Projections of a certificate are the recipe's cells (spec §3.9, (S-proj)). As separate heads they would have no displayed value for a proof-relevant scheme.

**Status:** written and checked. Projections at (S-conj) evidence of a proof-relevant scheme are covered by `mark-schemes.md` §9.6 (argued, unchecked). If (i) fails for some certificate form, that form's conclusions get the Inv-tower reading instead, relative to the syntactic certificate as for the clock. The proof above still applies, provided its step 1 is replaced by Part II §3's strengthening.

### 39.7 (c′) for (O-pd) and (T-init) [in-house attempt, 2026-12-22]

> **Later, 2026-12-22:** (T-init) is now a lemma, Theorem T of `truncation-of-initial-models.md` (PR 1718; its §2 step 3 and §3 step 4 are checked in `archive/reviews/truncation-of-initial-models-steps-2-3-and-3-4-check-2026-12-22.md`). It allows `inv` operations X → X only, and counts nested sorts as sorts of Δ. Its datum is a term, so (c′) for it follows from the gluing of INIT, DESC, SUB and chapter 8.
>
> The Proposition below is a second, independent argument. It needs only that μ_C, the semantic initial model with its marks, is `grpd_m`, so it is not tied to any list of cases. **Capped sorts inside a free signature are covered.** A capped sort carries ⋆^{≤m}, m ≤ n, so its displayed carrier has the mark by the lemma's induction on triples. μ_C's capped part Q₀ is `trunc m` in C by (O-init), so it is `grpd`, hence coinductively complete. Step 3 then applies to every sort, and step 5 works with marked models (G1). This uses the soundness in C of Theorem T's final form (PR 1720). That form requires that an operation into a capped sort marked `inv` or `grpd_k` has no free sort in its source, and that free sorts have no marked operations except X_i → X_i `inv`. Without this, soundness in C fails: with Q : ⋆^{≤0}, P : ⋆, i : A → P and p : P → Q marked `grpd_1`, P becomes the classifying space of A. Read with that clause, the remark holds. (O-pd) is unchanged.

> **Checked 2026-12-22 (`reviews/kernel-soundness-39-7-check-2026-12-22.md`): correct, with three additions to (T-init).** G1: at `inv` operations S′(V) = S(V), because the source is a finite product. G2: G(μΔ) is a marked model for the displayed parameters because parameters in `inv` sources are contractible; over a base use G(μΔ) ×_{GB} S_B. G3: nested sources go by induction on depth. The semantic input of (O-pd), n-truncation of lax mapping objects, is proved there (§1).

**(O-pd): reduces to soundness in C.** The glued ⟦Γ′⟧ is the free-shape triple (P, ⟦P⟧, e_P) of A §1 item 1, so its displayed part is the pasting shape itself. A cell of level ≥ n + 1 of H((S, X), (P, ⟦Γ′⟧)) = [S, P] ×_{[S, G⟦Γ′⟧]} E(X, ⟦Γ′⟧) is an equivalence when its components are (joint detection, A §1).
- The E-component is in D by the syntactic (O-pd), so it is an equivalence by Part I.
- The [S, P]-component is a cell of a lax mapping object into the n-dimensional shape in C, which is (O-pd)'s soundness in C.

So (c′) for (O-pd) is exactly the open semantic input of `object-marks.md` §8.1: n-truncation of the lax mapping objects, now inside T-hom⁻'s soundness. There is no new gluing obligation.

**(T-init), for the restricted rule (spec §9.1 after PRs 1667 and 1680, `t-init-inv-operations.md`).** The rule now holds in three cases, all with X carrying no object mark:
1. n = 0, any `inv` operations;
2. at most one `inv` operation;
3. every `inv` operation has source X.

When X carries `grpd_k` (k ≤ n) or `linv_p`, every parameter must carry the same mark (§5 there).

**Proposition.** Under the restricted rule, the displayed initial algebra over the syntactic μΔ is U₀ ≃ μ_C with its comparison to G(μΔ). Here μ_C is the initial algebra in C of the displayed signature, with parameters at their displayed values S_A. So (c′) for (T-init), both its `grpd_{max(n+1,1)}` half and its filler half, is (T-init)'s soundness in C, applied to μ_C.

*Proof.*
1. *Parameters.* Each parameter A is `trunc n` syntactically. Its displayed part S_A is `trunc n` in C, by the lemma's induction: premises hold on triples, so the mark's displayed property P_m holds on S_A.
2. *μ_C is `trunc n`.* This is the restricted rule's soundness in C, given by the L(A) colimit formulas of `t-init-inv-operations.md` §2. `trunc n` objects are closed under coproducts, finite products and filtered colimits, case 2's argument covers directed parameters, and the §5 parameter condition makes the marked and unmarked initial models agree. In particular μ_C is `grpd_m` for m = max(n+1, 1).
3. *`grpd_m` objects are coinductively complete.* In a reversal tower, the entries of level ≥ m are invertible, so by descending induction every entry is bi-invertible with invertible cancellations, hence invertible. By Part II §2's last remark ("a map with coinductively complete domain is right, regardless of target"), μ_C → G(μΔ) is right, and no factorization is needed. The same holds for S(μ_C), which is `grpd_m` because it is built from coproducts, finite products and `trunc n` parameters. So S(μ_C) → G(S μΔ) is right, and the displayed source S′(μ_C) of A §2's table equals S(μ_C).
4. *μ_C is a displayed algebra.* The comparison μ_C → G(μΔ) is the unique map of C-algebras into G(μΔ), whose structure is S′(GμΔ) → G(SμΔ) → GμΔ. It is right by 3, and over each syntactic operation it gives the required square.
5. *Initiality.* Let V be a displayed algebra. Then V is a plain C-algebra by S(V) → S′(V) → V, where the first map is the unit of the right reflection. Since S′(μ_C) = S(μ_C), a displayed map μ_C → V over G(μΔ) is the same as a plain algebra map compatible with the maps to G(μΔ), by naturality of the unit. The space of plain maps is contractible by initiality of μ_C, and compatibility over G(μΔ) is a contractible choice, since both composites to G(μΔ) are algebra maps out of μ_C.

So U₀ ≃ μ_C, and it is `trunc n` by step 2. ∎

**Recheck of the earlier `grpd` half (PR 1679).** It assumed that the parameters are `grpd_m`, which holds because `trunc n` includes `grpd_{n+1}`. It concluded only `grpd_{max(n+1,1)}`. The counterexamples of `t-init-inv-operations.md` §§1 and 5 refute `trunc n`, not `grpd_{n+1}`: S² and the π_{n+1} example are groupoids. So the earlier `grpd` argument does not conflict with them. The Proposition supersedes it, because U₀ ≃ μ_C gives both halves at once. (L1) and (L2) are not needed. Step 3 replaces (L2): the factorization is trivial because μ_C is complete. Step 5 replaces (L1).

**Where the restriction enters.** Only in step 2, the soundness in C. For the excluded signatures μ_C need not be `trunc n` (§1's π_{n+1} ≠ 0), and then step 3 also fails, since μ_C need not be `grpd_m`.

**Additions from the check** (`reviews/kernel-soundness-39-7-check-2026-12-22.md`, PR 1698):
- *G1, step 5.* V must be a plain model *with its marks*. At an `inv` operation this holds because its source is a finite product, where S′(V) = S(V).
- *G2, parameters of G(μΔ).* G(μΔ) has parameters GA, not S_A. For `inv` sources this is harmless, because their parameters are contractible (unbased X). Over a base, use G(μΔ) ×_{GB} S_B.
- *G3, nested sources.* A nested source μΔ′(X) is a displayed initial algebra, not a right factor. So step 3 goes by induction on nesting depth, with X as a parameter valued at μ_C. The Proposition at depth d − 1 gives S′(μ_C) = S(μ_C) for that source.

**(O-pd)'s semantic input is proved** (review §1). Dʲ ⊗ (∂Dᵐ → Dᵐ) is built from attachments of cells of dimension ≥ m, so [X, C] is `trunc n` when C is, relative to the pasting theorem for Dʲ ⊗ Dᵐ (`strict-equals-weak-steiner.md`, Theorem A and its Remark). Case 1 of `t-init-inv-operations.md` §2 has also been read and holds.

**Status: checked 2026-12-22, correct with additions G1–G3, which are applied.** The §39.4 gap at (T-init) and (O-pd) is closed, relative to (T-init)'s soundness in C for the rule as finally fixed. Status of that input:
- Cases 2 and 3 of `t-init-inv-operations.md` §2 are checked, in Cat_ω too (`archive/reviews/t-init-inv-operations-check-2026-12-22.md`).
- Case 1 rests on Step 1 (L of a set is a set). The PR 1698 reader read the new proof and found it holds, but the t-init review records Step 1 as unproved, so §39.7 stays relative to it.
- That review found a further leak through nested sources (List(A × X) → X), and "Verify coherence for homwise Steiner diagrams" is fixing it, possibly as one compositional judgment.

§39.7 does not use the leaky form. Its only use of (T-init)'s semantics is step 2, "μ_C is `trunc n`", which is the rule's soundness in C. G3's induction on depth carries nested sources through the same step, so a repaired rule enters only there. The final form is to be agreed with that thread.


**§39.4 (d) for `grpd_k`, `linv_p` and `trunc`: Lemma Tr** (`grpd-datum.md` §4.1, PR 1683, checked, fixes applied). It covers objects (`grpd_k` and unbased `linv_p`), `trunc`, and maps for every relative datum. The transported object gets the datum and enters entries through (S-sub), not as an atom. Three caveats:
- **Evidenced joining cells.** D contains cells that are `inv` only by evidence, so the gluing does not get repair (i) for free. It needs (iii), Lemma C for evidenced P, P′, which is the general form, or failing that (ii), an evidence form conj(θ; e_θ, e′) for `inv`. **Settled by (iii)** (`grpd-datum.md` §3.1, PR 1697, checked, fixes applied). It needs one evidence form, dinv(e): from t inv by e, linv(e) and rinv(e) are inv. This is (DES-inv) at the evidence layer, and it also makes conj for `inv` admissible. Adoption in spec §3.7, Theorem M and the Agda MarksG checker is pending with "Derive groupoid marks from the core" and "Settle the kernel mark judgment". With it, Lemma Tr (a) holds along any D-cell.
- **`trunc n` for n ≥ 0:** the filler's existence step is argued but not written out. **Owner: "Prove the whole kernel sound".** Written 2026-12-22 in `grpd-datum.md` §4.1 (b). **Checked (PR 1725):** the statement holds. The β cells are shared literally, also at n = 0. My conjugation step had the right type only at n = 0, since at faces of dimension ≥ 1 the component is a naturality cell, so the reviewer replaced steps 1–5 by an induction, the lid lemma. The relative version, where the filler must be vertical over B and which §39.2 F2 needs, is argued in `grpd-datum.md` §4.1 (b): transport along b first, then run the absolute proof in the slice hom over B′. **Checked** (`archive/reviews/lemma-tr-relative-filler-check-2026-12-22.md`, correct with fixes, applied), relative to the lid lemma, which is under independent reading.
- **Maps above level k:** the relative use rule waits on (K2).

## 40. C5⁺ for the kernel as it stands (2026-12-22)

This section puts the argument in one place. It is checked against `spec/kernel-summary.md` at commit 1a00ee49 (re-pinned after `reviews/c5plus-consolidated-reading-2026-12-22.md`, PR 1923; first pinned at 3053fe3d, PR 1731). The sheet now lists (SLOT-coh⊗) and the class 𝒮. Every row of the table below names the current form of its rule. Five rule families changed today, and each was reread against the section cited for it:
- BREP's cone rule, which now has two cases, and Λ;
- the derived η of FULL and SUB;
- the descent rule: E_v, κ_v at odd d, (CF-hom) at the generic pair, and DESC-tr as a lift schema;
- (T-init), with capped and free sorts;
- the evidence forms dinv, dλ and dρ.

§40.2 gives the arguments for the rows that no earlier section covers in their current form.

### 40.1 The theorem

**Setting.** Let Θ be a pasting context. F(Θ) is the free CaTT model on Θ. N⟦Θ⟧ is the CaTT model of the closed derivable cells of 𝒦(⊤, ⟦Θ⟧) in the kernel of `spec/kernel-summary.md` without opaque definitions: every other rule of §§1–9 there, with marks, evidence and declared schemes. e_Θ : F(Θ) → N⟦Θ⟧ is the comparison. D is the class of closed derivable cells that are `inv`, by the judgment or by evidence.

The rewriting form of (SLOT-coh) is not in the kernel. It is an optional extension (`slot-coherence.md` §2.8, PR 1930), and (SLOT-coh⊗)'s base test does not admit it. **With the optional rewriting extension, the theorem and its corollaries also hold, at argument level and with no condition:** Claim D is proved (`slot-coherence.md` §2.6; checks `reviews/planar-operad-squier-comparison-check-2026-12-22.md` and `reviews/planar-operad-squier-branchings-check-2026-12-22.md`). The extension stays out of the kernel.

**Displayed boundaries (spec §1.1).** The theorem and every row below are unchanged by writing each term argument with its type. The gluing, the span translation (§32) and Lemma C (§38.6) proceed by induction on derivations. Where they compare terms, they compare them up to identity, and two terms are identical exactly when their erasures are, because types are unique. Erasure is a bijection on derivable judgments, and it commutes with substitution. So the syntactic model, its marks and the term models at span vertices are isomorphic under erasure. Opaque arguments are compared literally only in the surface (Q0.3), which is outside this theorem. The corollary for opaque definitions unfolds them first. No row reads an argument's raw form beyond its identity.

**Theorem C5⁺ (marked form).** Let k ≥ 0, and let w, w′ be parallel CaTT terms over Θ of dimension k − 1. (At k = 0 there are no ends.) Then every closed derivable k-cell a : e_Θ w → e_Θ w′ of the kernel is joined to e_Θ v by a cell in D, with fixed ends, for some CaTT term v : w → w′ over Θ.

**Corollary (spec §8.5's form).** e_Θ is an ω-weak equivalence. It is essentially surjective at fixed ends by the theorem. It is injective up to equivalence by C5-full (§15, which replaced the withdrawn §10, and §40; used in §26.4), : a cell in D between e_Θ v and e_Θ v′ gives a CaTT cell between v and v′.

**Corollary (opaque definitions).** Let a : e_Θ w → e_Θ w′ be a closed derivable k-cell that may use opaque definitions, and |a| its unfolding. Then |a| is joined to e_Θ v by a cell in D, for some v : w → w′. It has the same ends, because they contain no opaque symbol. For a itself this is false: with o opaque of type ⊤ → ⟦D¹⟧ and body η_x, no cell of D joins o to η_x or η_y (`reviews/kernel-soundness-40-check-2026-12-22.md` §2). The corollary uses the conservativity of opaque definitions (spec §1.5, S76).

**Proof.** Glue along G = 𝒦(⊤, –) over the marked presentation E_D in C, the inductive (∞,ω)-categories. This is the filed response A (`conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`), read with (R1)–(R4′) and with the repairs of §§38–39. Each triple is (S, X, s : S → GX) with s right. A §1's criterion asks every rule for a displayed solution over the rule's syntactic output. Every mark used in a premise or conclusion must also meet §39.4's lemma. The table in §40.3 gives, for each rule, the section that supplies this. A §1's last paragraph then gives the theorem: a closed cell a has a displayed cell over it with a relative path, the displayed part of ⟦Θ⟧ is the free shape, and the path is in D by Part I. ∎

**Global assumptions.** These are used by every row.
- (G-a) Unit condition r4/r5: Mod(CaTT)[W⁻¹] ≃ ∞Cat^coind, with natural chart comparisons and right frames in the inductive presentation. Verified (§38.4).
- (G-b) Parts I and II of A: E_D presents the marked core in C, and C has the factorisation (L, R). Checked (§38.4, PR 1579).
- (G-c) The strictification of §34.3 and Lemma C (§38.6), with strictness on end faces only. Checked: PR 1595 is an independent reading of the external answer's steps.
- (G-d) FULL's ms is a property: Inv, Ps, an object mark, or a user scheme with a property certificate, read by (PROP) (spec §3.9). This is how the spec restricts FULL. The certificate replaces S35's semantic criterion (row 54).
- (G-e) The cell match for DESC: the kernel's componentwise k-cells of Fib(S) and Desc^μ(Γ; γ) are the cells for which the cited descent theorems hold. Rows 19 and 37 and row 6 at R_μ use it, and it was not listed before 2026-12-22. It is now proved in `desc-cell-match.md` (argument level, checked: `reviews/desc-cell-match-check-2026-12-22.md`), relative to the cited descent theorems. The vertical cotensor lemma that it uses is checked in every degree in the same review.


### 40.2 Arguments for rows whose current form had no cover [in-house, 2026-12-22, argument level; independently checked, correct with fixes, applied: `reviews/kernel-soundness-40-check-2026-12-22.md`]

**(a) BREP-cone at Φ not an X_i: the cells u and w (PR 1731).** The rule now gives two cells, and a general cone_h is notation for a composite of them.
- u : Φ(rec_X)·π_G ≅ π_{X,Δ}, over Γ, Δ;
- w : u[G] ≅ Φ(κ)·π_G.

A §6 already uses u. Its normalisation inverts q = Λ(F(h_var)) by π_M, using "the cone comparison F(h_var)π_M ≃ π_var". Here h_var is rec_X and M is the generic model G, so that comparison is u. A §6 gives its displayed value as the graph calculation of the body π_var g along h_var ("For the body π_var g the graph calculation is the cone comparison along h_σ applied to g").

w is that body's unit law at h_G. The rule gives w as chosen data, so the displayed cell must lie over the given w. Define the displayed leg at σ as F(h_σ)′ applied to the identity chart, moved along u_σ. The displayed u is then F(h_X ▹ κ)′, and it lies over u by F(h_X) ▹ w. The displayed w is the comparison of h_G κ with κ h_G, and it lies over w by the naturality of κ at w and interchange (computation: the check, §1). It works for every choice of u and w, so the uniqueness of the pair (`chosen-cells.md` §3.2) is not needed. The new rule's primitive cells are one instance of the old cone_h, at rec_X, and one unit law. For a general h, cone_h is a term.

**(b) DESC-tr in its lift form (spec §9.2, PR 1713).** The rule says that base change along Y → ‖Y‖_{n+1} is the lift schema for families with n-truncated fibres: a glued object with one `inv` comparison, and lifts of cells with `inv` comparisons. No section covered it in the marked gluing. §26.1 covered it only for the unmarked gluing, and §34.1 routed it through the first response.
1. *The displayed ‖Y‖.* ‖Y‖_{n+1} is μ of a signature with one capped sort and one unmarked operation from the parameter Y. By §39.7's Proposition, with the capped-sort clause of its head note, its displayed part is the initial model in C, ‖S_Y‖_{n+1}. Here S_Y is a groupoid, because the premise `Y grpd_1` holds on triples.
2. *Displayed families.* A family over glued Y is a displayed fibration over S_Y with n-truncated fibres. DESC-tr in C (the cited, verified answer, row 12) gives the family V over ‖S_Y‖_{n+1} and its comparison. Its map to G of the syntactic glued family H: G(H) → G‖Y‖ has n-truncated fibres by (e) of §39.4, so its pullback to ‖S_Y‖_{n+1} is a family of the same kind. The map is given over S_Y, and DESC-tr in C, on all maps, extends it uniquely.
3. *Rightness.* The base ‖S_Y‖_{n+1} is a groupoid and the fibres are n-truncated, so V is `grpd_{max(n+1,1)}`, hence coinductively complete (§39.7 step 3). A map out of a coinductively complete object is right (Part II §2), so V → G(H) is right, and no factorisation is needed. *Lifts of cells:* the hom of triples is a pullback of cells of [V, V′], cells into G(H′) and syntactic cells. Base change is an equivalence on the first two by DESC-tr in C, and on the third by the rule and Part I, so it is one on the pullback, at every prescribed boundary.
4. *The comparison cells.* The `inv` comparisons are equivalences in C, by DESC-tr there, and they lie over the syntactic `inv` comparisons. So they are displayed cells in D.

Base change in Gl is componentwise, since G preserves pullbacks (§26.1).

**(c) The descent data in their current form (PRs 1708, 1713).**
- *κ_v at odd d.* At odd d, κ_v precedes the lift with target E_{w′}(e) instead of following the lift with source E_w(e). A Part III family is a functor into the cartesian-enriched classifier, and its hom maps are fibrations with the variance of their level (Part III). So at odd d the distinguished lift is the one with prescribed target, and the displayed κ_v is the comparison with it.
- *The mark on κ_v* is read as a cell between maps out of E_x, with its components at the cells of E_x of every dimension. At marked v, (R1) makes the displayed κ_v an equivalence in the hom of maps out of the displayed E_x. In that hom, an equivalence has invertible components at every cell, so the reading holds.
- *(CF-hom) at the generic pair only.* The data are given at x, y : E × E → E and pulled back. This is the instance T = E × E of the earlier form, which gave the data at every pair x, y : T → E. The data at the other pairs are now terms.

**(d) The evidence forms dinv(e), dλ(e) and dρ(e) (PR 1709).** These say that if t is `inv` by e, then t⁻ˡ, t⁻ʳ, λ_t and ρ_t, as e supplies them, are `inv`. There are two cases (spec §3.7). For e = inv(t; s, s′, l, r; e_l, e_r) they are e's own components, with their own displayed values. The displayed l and r are equivalences by e_l and e_r, so the displayed t, s and s′ are too. For every other form they are the (DES) operations at t. Their displayed values are chosen over those operations once the displayed t is known to be an equivalence (A §1, the destructor argument). This is (DES-inv) one layer up.

**(e) Opaque definitions and (opq-mark).** They are not glued. A glued value of o[σ] would have to lie over the term o[σ], the value of the body lies over b_o[σ], and no cell joins the two. So the theorem is stated without opaque definitions, and its corollary unfolds them first.

### 40.3 The table

"Checked" means an independent check exists and its fixes are applied. It names the review or the PR. "Argued" means in-house argument only.

| # | Rule (kernel sheet §) | Glued by | Checked | Assumes |
|---|---|---|---|---|
| 1 | Structural rules, (op), mark-preserving substitution, pasting contexts (§1) | A §1; strictification §34.3 with Lemma C (§38.6) | yes: PRs 1579, 1583, 1595 | (G-a)–(G-c) |
| 2 | (coh) with SC in 𝔉(Δ) (§2) | A §§1–2, core | yes: PRs 1579, 1583 | (G-a) |
| 3 | Contexts as bases (§3) | A §2, free objects | yes: PR 1583 | — |
| 4 | (mark), (DES), (DES-inv), (COH) and its clauses (COH-inv), (OP-inv), (OP-ps), (INV-fac), (INV-obj), (PS-fac), (INV⇒PS) (§4) | A §1 item 2 for `inv`; §39.4's lemma for `ps` (cellwise in C) | yes: PRs 1583, 1675; `ps` in C PR 1712 | Part I |
| 5 | (OBJ-k), (OBJ-seg), clauses that read object marks (§4) | §39.4, proof, "rules that read m" | yes: PR 1675 | (e) of §39.4 |
| 6 | (LIFT-inv): (LAM-inv), (FULL-inv), DESC_{k+1} fillers, and its instances at (G-abs) and at tr ((FIB-tr)) (§4; `one-lifting-rule.md`) | `marks-soundness.md` §12 cases (a′), (b′) (§38.7); A §§4, 6; §38.3 for DESC; at (G-abs) by row 51 and at tr by row 47, since both are LIFT-stated and their glued lifts are chosen by A §1's criterion (§32.3), so an `inv` premise gives an `inv` lift as at BREP (unread) | yes: `reviews/kernel-soundness-40-check-2026-12-22.md` §4 (`marks-soundness.md` §12 (1)–(2)); PR 1646 | — |
| 7 | Comparison cells of formers are `inv` (§4) | each former's row below | as the rows | — |
| 8 | Evidence `!`, inv(…), can(…), conj for `inv` (§4) | A §1, §4 | yes: PR 1583 | — |
| 9 | Evidence clock(…) (§4) | A Part II §3, relative to the syntactic instance | yes: PR 1579 | — |
| 10 | Evidence rel(p; e) (§4) | §39.2 F3, the relative test | yes: PR 1677 | — |
| 11 | Evidence dinv(e), dλ(e), dρ(e) (§4) | §40.2 (d) | yes: `reviews/kernel-soundness-40-check-2026-12-22.md` §3 | A §1 item 2 |
| 12 | Evidence for `ps`: conj(θ; e_θ, e′) (§4) | §39.4 `ps` row | yes: PRs 1675, 1712 | — |
| 13 | Evidence for gap marks: intro(e), conj(θ; e_θ; m), cut(m; s) (§4, §8) | §39.4 `mix` row | yes: `reviews/mix-evidence-2026-12-22.md` | C1′ in C (row 33) |
| 14 | Schemes: (S-mark), (S-proj), (S-intro), (S-∀), (S-sub), (S-coh₁) under (COH₁) (P and every scheme its clauses name have no parametrised ∀-clause; `archive/scheme-declarations.md`, PR 2437); all under (SCH); certificates in the one format of spec §3.9 (closure and property, former templates and limit comparisons, mutual greatest fixed point) (§4) | §39.4 user-scheme row; tower-sourced `inv` §39.6; certificates: their recipes are terms, glued as terms, and the certified family is the greatest fixed point of the glued recipes, which contains the glued instances because each template's glued recipe lands in the family (`former-certificates.md` §1, its check §6; mutual cycles are one fixed point over all templates at once) | yes: PRs 1675, 1725 | (d) for the scheme, which (S-conj) supplies (row 15) |
| 15 | (S-conj) (§4) | `mark-schemes.md` §9.6, projections at conj evidence as terms; then §39.6 | yes: PR 1741, with fixes G1–G4 applied in PR 1755; Agda shadow PR 1761 | — |
| 16 | Operation symbols of (DES) (§5) | A §1, Part I | yes: PR 1583 | — |
| 17 | trinit_Δ and the (T-init) filler (§5, §9) | a derived rule: Theorem T (`truncation-of-initial-models.md`) builds it from INIT, DESC, SUB and chapter 8, so its gluing is theirs. Second route: §39.7's Proposition | Theorem T: yes, twice; §39.7: yes, PR 1698 | the current rule (capped and free sorts, `inv` operations X_i → X_i only, nested sorts as sorts of Δ) |
| 18 | *Not an independent row since 2026-12-22.* (T-hom-pt) is a lemma (`rule-replacements.md` Part B), so trhom_C is covered by rows 33 (FULL, with 48), 51 (G-abs), 52 (DESC at v = −) and those of SUB and DESC. (O-pd) is derived from it (`truncation-of-initial-models.md` §5.1) | the lemma: `reviews/t-hom-pt-lemma-check-2026-12-22.md`. For a checker that reads the clause: `reviews/t-hom-pt-soundness-and-gluing-check-2026-12-22.md` §2 | yes: the lemma's check; the clause's gluing in `reviews/kernel-soundness-40-check-2026-12-22.md` §4; the derivation of (O-pd) in `archive/reviews/theorem-p-truncation-check-2026-12-22.md` | none beyond the rows named; for the clause, the pasting theorem for Dʲ ⊗ Dᵐ |
| 19 | glue^μ, gp^μ, the DESC_{k+1} fillers, the (LOC-fib) data (§5, §7) | A Part III; §32.4, §38.3, §38.10 | yes: PRs 1583, 1625, 1646 | (R1), (R4′) |
| 20 | Opaque definitions, (opq-mark) (§5) | not glued; the corollary of §40.1 unfolds them first (§40.2 (e)) | yes: `reviews/kernel-soundness-40-check-2026-12-22.md` §2 | — |
| 21 | Positive contexts: (SORT), (OP), (CELL), base model, companions d°, r° (§6) | A §3; §39.2 with F1 | yes: PRs 1583, 1669 | — |
| 22 | Nested sources μΔ′ (acc) (§6) | §39.1 | yes: PR 1675 (forward comparison only) | — |
| 23 | V_d(T) as a target (§6; the Sub form is deleted, SUB is not a rule), by `reviews/kernel-soundness-50-check-2026-12-22.md` §2 (§50 row), second-read in §50 (agree) | §39.3 | yes: PR 1669 | conical limits only in the slice |
| 24 | Entry marks: `inv`/`ps` on (CELL), `inv` on unary (OP) with S lim, `mix` on a multimap (OP) (§6) | A §3 (correction to former 4); §39.4 | yes: PRs 1583, 1675 | — |
| 25 | `grpd_k` and `⋆^{≤n}` on a sort over B, relative; absolute when B carries the mark (§6) | §39.2 F2, F4; Lemma Tr (b) relative (`grpd-datum.md` §4.1) for (d) | yes: PRs 1669, 1677; Lemma Tr (b) relative PR 1738; the lid lemma PR 1741 | — |
| 26 | `linv_p` on a sort over B, as the entries s_d, ε_d (§6) | entries into V_d targets: row 23's K_A clause (§50); marks §39.4 `linv_p` row | yes: PRs 1669, 1675 | — |
| 27 | Relative `grpd_k` on a unary (OP) (§6) | §39.2 F3 | yes: PR 1677 | the relative mark stays primitive in the spec, so (K2) is not used |
| 28 | BREP: form, leg, intro, β, (higher) Λ on cells, derived η and naturality (§6) | A §§5–6; §36.2; ν coherence §38.6 | yes: PRs 1550, 1583, 1595 | — |
| 29 | (BREP-cone) at Φ = X_i, a cell of model morphisms (§6) | A §3, contractible strong maps out of the displayed initial algebra | yes: PR 1583 | — |
| 30 | (BREP-cone) at Φ not an X_i: u and w (§6) | §40.2 (a) | yes: `reviews/kernel-soundness-40-check-2026-12-22.md` §1 | A §6 |
| 31 | (BREP-mark) (§6) | A §3 for the generic model's marks; §39.2 F4 for the relative `grpd_k` of ∀Δ.X_i → B_i | yes: PRs 1583, 1669 | — |
| 32 | List apices, multimap entries in Δ and Θ (§6) | A §2 (a multimap is a map out of ⊗) with A §6 | yes: PR 1583 | row 34 |
| 33 | FULL: form, mark, uni, lift at any boundary; derived η and ⟨α⟩ (§6) | A §4 (displayed Full is a full sub-object on passing points); §39.5 for the lift at any boundary and derived η | yes: PRs 1583, 1669 | (G-d), now read from the certificate: FULL's ms is Inv, Ps, an object mark, or a user scheme with a property certificate (spec §3.9 (PROP)); see row 54 and §52 item 7 |
| 35 | Fib(X): (CF-1) with τ_ℓ, (CF-hom) at the generic pair, (CF-wh) (§7) | A Part III; §38.10 for τ_ℓ; §40.2 (c) for the generic pair | τ_ℓ yes (PR 1646); generic pair yes (`reviews/kernel-soundness-40-check-2026-12-22.md` §3) | — |
| 36 | Desc^μ: E_v with its boundary identification, κ_v at even and odd d, read with all components (§7) | A Part III with (R1), (R4′); §38.10; §40.2 (c) for odd d and the reading of the mark | E_v and even d: yes (PR 1646); odd d and the reading: yes (`reviews/kernel-soundness-40-check-2026-12-22.md` §3) | — |
| 37 | (DESC₀), (DESC_{k+1}), (DESC-cc), (DESC-univ) (§7) | A Part III; §38.10 | yes: PRs 1583, 1646 | (R1), (R4′) |
| 38 | (DESC-tr) as a lift schema (§7). *No longer an independent row (2026-12-22): it is a lemma from rows for DESC at μ = all and INIT (`archive/truncation-descent-derivation.md`). The direct argument stands* | §40.2 (b) | yes: `reviews/kernel-soundness-40-check-2026-12-22.md` §3 | DESC-tr in C (cited, verified); §39.7 |
| 39 | (LOC-fib) with its functoriality line (§7) | §31 (componentwise, with the comparison into G(Loc) `inv` by the rule's own clause); A §5.3 for the transitions | yes: PR 1583 | — |
| 40 | Multimaps, shape inputs, planar substitution (§8) | A §2, along D | yes: PR 1583 | row 41 |
| 41 | (SLOT-coh) and its (HR) clause (§8) | `slot-coherence.md` §2.5 | bare Π: yes (the independent review of the clause, §38.8, PASS WITH FIXES; soundness of the cylinder in `reviews/kernel-soundness-40-check-2026-12-22.md` §4, reread in `reviews/kernel-soundness-40-second-reading-2026-12-22.md` §1); Π with `inv` 2-cells: **no, sketch** (PR 1719) | (SLOT-coh⊗) (`slot-coherence.md` §2.7) meets §41.2 (`reviews/slot-tensor-check-2026-12-22.md`), and its Theorem B rests on §§41–41.3, which are checked. Shapes are restricted to 𝒮 (PRs 1881, 1887, 1895, brute-force recheck passed). The rewriting test is not a base test (PR 1930). The optional rewriting extension is sound too, since Claim D is proved at argument level (§2.6, two checks). `inv` cells of dimension ≥ 3 in Π are refused by the base test: sound, but incomplete (S40) |
| 42 | (A1), (C1′), (a′) (§8) | A §2; C1′ in C (`gray-cartesian-locality-classes` Thm 1.1), with §39.4's factorisation of displayed `mix` maps; (A1) and (a′): the check, §4 | yes: PRs 1583, 1675; `reviews/kernel-soundness-40-check-2026-12-22.md` §4 | Campion's cube density (cited) |
| 43 | Gap marks: (declared), (target), (source), (closure), (cells), (MIX-intro) (§8) | §39.4 `mix` row; `marks-soundness.md` §§4.6, 12 | yes: PR 1675 and the mix-evidence review | — |
| 44 | ⋆^{≤n} as a telescope; the derived (T-fill), (T-inv), (T-ctr), (TRUNC-intro), ‖A‖_n and closure (§9) | derived: glued as their derivations; (d) for `trunc` by Lemma Tr | Lemma Tr: yes (checks in PRs 1725, 1738, 1741) | — |
| 45 | Derived rules: the instances of BREP in §6; ⊗, residuals, pairing, evaluation, (GB-cut), (GB-dcut) (§8); INIT-lax under (PW), Gray tensors of contexts, tactics (§10) | derived, so glued as their derivations | — | (PW) in its repaired form (ledger S82 D2) |
| 46 | Object marks: the clause of Γ ⊢ D m for each object former, the entailments, the mark on μΔ, and the relative `grpd_k` of a map (§4, §6) | clauses that compute a datum are terms; (O-init-g) with ⊗ by the core coreflection; μΔ: §39.2 F4; maps: §39.2 F2, F3, and k-conservative maps compose | yes: PRs 1669, 1675, 1677; `reviews/kernel-soundness-40-check-2026-12-22.md` §4 | — |
| 47 | (FIB-tr) in lift form: tr_c with one lax lift λ_c, (tr-mark), (tr-lift) at every distinguished χ ((tr-cc) is derived); R_μ defined from it (§7, ledger E25) | §43.5 | **yes**: the lift form with the distinguished premise was checked (`reviews/fib-tr-lift-form-check-2026-12-22.md`, PR 2040); the first form had gap G1 (PR 2019) | Gepner–Heine arXiv:2607.18418 Thm 4.2.5 with Cor. 4.2.7 (§43.6, unchecked); before, the mixed collage form |
| 48 | (INV⇒PS) at evidence, `ps by inv(e)`; and Theorem 2.2′'s criterion in the glued category relative to the syntactic image, which rows 49 and 50 cite. *(The clause for (FULL-mark) at maps is deleted: (INV-pt) is derived from (EQ-pt), itself a lemma, row 53.)* | mark transfer (§39.4) for `inv` with A §1 item 2. (c′): the glued Full is read as in row 33, so the displayed components are `inv` at every glued point by definition; Theorem 2.2′'s criterion applies to the displayed cell in the fibre over the syntactic image. `inv(e)`: row of (INV⇒PS), read at the evidence's meaning | **yes**: the criterion in `reviews/inv-pt-check-2026-12-22.md` §6 and `reviews/inv-pt-independent-check-2026-12-22.md`; the clause in `reviews/inv-pt-full-mark-merge-check-2026-12-22.md` §4 | the criterion's relative form |
| 49 | (GLB): globe restriction of the generic parameter in (MIX-intro) and (GRPD-intro) (the clause for (SUB-uni)'s tail premise is deleted), with 𝔻 → ℕ by INIT; instance (GLB-Σ) (spec §3.9; ledger E27) | row 43 with the glued premise used only at glued globes: a displayed j-cell over a closed syntactic j-cell is a map from the glued 𝔻_j, with U := ⊤; the glued 𝔻 → ℕ is an INIT instance with a fixed base (for (GLB-Σ), the colimit row) | **yes**: `reviews/globe-tests-check-2026-12-22.md` §7 | the reading of generic parameters at points of the glued context; the relative criterion (as rows 43, 48) |
| 50 | (GRPD-intro-rel) (spec §3.9) | syntactic part: the rule; displayed part: u ∘ q′ over the glued globe, the glued premise, then Theorem 2.2′ in the glued category as in row 48 | **yes**: `reviews/globe-tests-check-2026-12-22.md` §7 | as row 49 |
| 51 | (G-abs), abstraction over the points of a `grpd_1` object (spec §6.10; ledger E28) | §44.2: A §1 for a LIFT-stated head; displayed solution the inverse of R̃, an equivalence by Lemma 44.1 (relative descent of sections over a glued groupoid) | **yes**: in house (§44), independently `reviews/g-abs-row-51-check-2026-12-22.md` (PR 2094), with F2 applied | Lemma 44.1 steps 1 and 4; DESC in Cat_ω at a groupoid index |
| 52 | Variance v = − of every rule of spec §9.2 (DESC^−: the D-images of rows 19, 35–39 and 47) (ledger S64(b′)) | by transport along Φ (read by "Prove the whole kernel sound", 2026-12-22, below the table) | **yes**: the reading below, by "Prove the whole kernel sound" (not the row's author); `reviews/kernel-duality-check-2026-12-22.md` (PR 2100) for soundness of the direct rule | `kernel-duality.md` Lemma R and §3 item 5; N(DX) ≅ (N X)^∘ |
| 53 | *Not an independent row since 2026-12-23.* (EQ-pt) is a lemma of the other rules, for every W (`conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`, checked line by line by two threads); `eqpt` names its derived term, with the status of `trhom_C` (spec §3.3, kernel sheet). So it is glued by the rows of the rules its derivation uses: (tr-lift), (tr-cc) and (FIB-tr) (row 47), (MIX-intro) with (GLB-Σ) (rows 43, 49), (G-abs) (row 51), FULL at points (row 33), DESC₀/DESC₁ at both variances (rows 36, 37, 52), limits and cotensors. The earlier direct gluing argument (`reviews/kernel-soundness-50-check-2026-12-22.md` §1) is kept there as history | — | the derivation's checks | none beyond the rows named |
| 54 | (PROP): the side condition "P is a property", read from a certified template for ≈_P at the generic pair (spec §3.9); used by FULL and by (CYL-ind) at certified entries. It adds no term | the certificate's recipe (the cylinder cells ζ_i with `inv` members) is a term over Δ_P², glued as a term. By the gluing reading of certificates (S91 §3; `reviews/prop-exemption-check-2026-12-22.md` §2, PR 2356), the glued recipe gives, uniformly in the glued pair, an `inv` cylinder between any two pieces of displayed P-evidence over one glued cell. So displayed P-evidence is contractible when inhabited. Repleteness of the reading comes from (S-conj) (row 15), not from the certificate. At shape J, "over one glued cell" means over the whole of J (§52 item 7). That is what row 33 needs for FULL at P, and what §46.3 step 2 needs for a supplied q. In C: for tower-free certificates only (X1 of that check) | part: soundness in D and Gl read in PR 2356; this row's form is new | — |
### 40.4 What is not yet checked, with owners

Every row marked **no** is a ledger row:
- **E17** (rows 30, 35, 36, 38) and **E18** (rows 11, 20). **Closed:** checked, correct with fixes, applied (`reviews/kernel-soundness-40-check-2026-12-22.md`).
- **E19**: row 15, projections at (S-conj) evidence (`mark-schemes.md` §9.6). **Closed:** checked (PR 1741), fixes G1–G4 applied (PR 1755), Agda shadow merged (PR 1761).
- **E20**: row 41, (HR) over Π with cells. **Closed:** (SLOT-coh⊗) over (T0) and (T1) contexts gives every (HR) cell the gluing needs (§§41–41.3, checked), with shapes restricted to 𝒮 (PRs 1881, 1887, 1895). The gluing uses no rewriting-form head.
- **The optional rewriting extension** (`slot-coherence.md` §2.8, PR 1930): not part of the kernel. With it, C5⁺ holds with no condition: Claim D is proved at argument level (§2.6). The researchers' answer is `conjectures/answered/planar-operad-squier-{comparison,branchings}-2026-12-22.md`, and both checks passed with no gap (`reviews/planar-operad-squier-comparison-check-2026-12-22.md`, `reviews/planar-operad-squier-branchings-check-2026-12-22.md`). After the node and group collapses, the slot rule's systems are linear, LPO-terminating and orthogonal, with no generators of dimension ≥ 3 (Q3).
- **E21**: rows 25 and 44, the lid lemma over B. **Closed:** the version over B is the lid lemma in the fibre object H_{B′}, and both the lid lemma (PR 1741) and the reduction (PR 1738) are checked.

**Row 52, read by "Prove the whole kernel sound" (2026-12-22, in house).** The row holds. It should be argued as a transport inside one glued model, not as "the D-image of the glued model is again a glued model". A derivation may use DESC and DESC^− together, so one Gl has to interpret both.

1. *The automorphism.* Gl is the comma 𝒱 ↓ 𝓛N, and its homs are pullbacks of homs. Define Φ(S, X, s) := (S^∘, DX, s^∘), using N(DX) ≅ (N X)^∘. That isomorphism holds because D_{2,3,…} is a symmetry of CaTT (Theorem D2), so it acts on the CaTT model of closed cells as the total duality, and 𝓛 commutes with ∘ since the class D is invariant. The compatibility cells of the comma are invertible, so reversing the cells of the homs sends the comma to itself and not to the other lax comma. So Φ : Gl → Gl^D is an equivalence. This is the content of "C's coop involution is compatible with the gluing". It holds because the gluing is a pseudo comma. A lax comma would fail here.
2. *Marks.* Each P_m, and each relative test (b) of §39.4, is invariant under ∘ (`kernel-duality.md` §1.2), so Φ preserves the marked gluing.
3. *The other formers.* For F outside §9.2, Gl's interpretation of F^D is equivalent to Φ ∘ ⟦F⟧ ∘ Φ⁻¹, because both have the universal property of F^D(X) ≅ F(X^∘)^∘ (`kernel-duality.md` §§1–3). This holds up to equivalence only. D is not a strict involution on syntax: (DES) goes to derived terms (§1.3), and decorations go to equivalent decorations (§3 item 5). So nothing below may use strict equivariance.
4. *DESC^−.* A §1's criterion for a head is invariant under equivalences of Gl. By 3, its Φ-transport for DESC's heads (rows 19, 35–39, 47) is the criterion for DESC^−'s heads. So DESC^− has displayed solutions, and they are universal. Its former structure is then chosen by lifting along the comma projection (§32.3, item 3 of §26), as for every other former. The strict presentation is used only there, so the lack of strict equivariance does not matter.
5. *Lemma R* is right. It represents C(W) by induction on entries, and any composite or coherence of earlier entries is a map out of R_{<e} by Yoneda at the generic family. One addition: if a limit diagram may carry `ps`- or gap-marked generators, R needs one FULL step, Full(R; x. e(x) m), for each such entry. FULL takes any mark (spec §6.8). `inv` generators are handled by (DES), as the note says.
6. *§3 item 5* is right. Base-fixing gives an equivalence relative to Γ, and that is all Lemma R's last clause and step 3 above use.


(G-d) is no longer an assumption: it is read from the property certificate by (PROP) (row 54). (T-hom-pt) used to be a second one. It is a lemma now (row 18), and (O-pd) is derived from it.

**Status.** *Row 47, transport along lax cells (needed for R_μ at a partial marking, E25), was added after the theorem was assembled. It has been checked in lift form (§43.5, PR 2040).* C5⁺ holds at argument level for the kernel as it stands, without opaque definitions, and with them after unfolding. It is relative to (G-a)–(G-d) and the cited inputs named in the table. With the optional rewriting extension it also holds, since Claim D is proved at argument level (§2.6, both checks passed).

**Second reading** (`reviews/kernel-soundness-40-second-reading-2026-12-22.md`, PR 1775): the arguments for rows 41, 42 and 46 are correct, the corrected theorem survived seven attempts to break it, and the four citation fixes are applied above. E19 is closed. E20 is closed since (§40.4).

## 41. E20: the cylinder of a planar presentation (Lemma Cyl) [in-house, 2026-12-22, argument level]

> **Checked 2026-12-22 (`reviews/lemma-cyl-check-2026-12-22.md`): the lemma holds, in every dimension, when all cells are `inv`. It does not close E20.**
> - *Stronger statement.* O ⊗ [1] ≃ O × [1]^⊔, so O_{Cyl(Π)} at (x⃗₀; y₁) is O_Π(x⃗; y). The (HR) cell of a head therefore always has a filler, unique by the side condition over **Π**. S40 has to show only that the rule accepts the cell over Cyl(Π).
> - *The boundary of σ_c* is defined by recursion on the terms in c's boundary, by substitution into one fixed type for the disk (§3 of the check). It is not free to choose when c lies on identities.
> - *A head with a list object as output* is an operation of the monoidal envelope of O_Π, and a head is a path in an operation space.
> - *Open:* (HR) for heads over a Π with **directed** cells on the spine. §5.3 excludes directed squares and not these. The semantic half has a sketch (§4 of the check), the syntactic form is missing.

E20 is (SLOT-coh)'s (HR) clause over planar contexts Π with `inv` cells of any dimension between composites. The work is split with "Settle chapter 8's multimap judgment" (S40).
- *S40's part:* one formulation of (SLOT-coh) for a class of planar contexts closed under Cyl, read as presentations of planar ∞-operads O_Π, and one proof that its side condition decides contractibility of the operation spaces of O_Π.
- *This section:* the statement the gluing uses, that the algebras of O_{Cyl(Π)} are the arrows of O_Π-algebras, for every Π and in every dimension.

(HR) for a head is then (SLOT-coh) over Cyl(Π). It is sound by S40's proof applied to Cyl(Π), and it glues by Lemma Cyl.

**Setting.** Op is the ∞-category of planar ∞-operads. A planar context Π is read as a cell presentation of O_Π:
- a colour for each object;
- a free operation for each node;
- for each `inv` cell c of dimension d ≥ 2 between composites of profile T = (x₁, …, x_n; y), a pushout along Free(S^{d−2}·T) → Free(D^{d−1}·T), attaching a (d − 1)-disk to the operation space at T along the sphere given by c's boundary.

Kernel dimension d corresponds to disk dimension d − 1, because nodes are points of operation spaces and the cells between composites are paths and higher paths. For a planar ∞-operad or monoidal ∞-category Q, Alg_O(Q) is the ∞-category of algebras. Its morphisms are maps of colours with coherently invertible squares, because operation spaces are spaces.

**The cylinder.** Cyl(Π) is the presentation with:
- colours x₀, x₁ and a unary e_x : x₀ → x₁ for each object x;
- nodes f₀, f₁ and a square s_f : e_y ∘ f₀ ≅ f₁ ∘ ⟪e_{x₁}, …, e_{x_n}⟫ for each node f;
- for each cell c of dimension d: its two copies c₀ and c₁, and a filler σ_c of dimension d + 1. Its boundary is the cylinder of c's boundary: the σ's of the faces of c, with c₀ whiskered by e at one end and c₁ whiskered by e at the other.

At d = 2 this is §2.5's σ_α : s_g ; (α₀ ▹ e) ⇛ (e ◃ α₁) ; s_h.

**Lemma Cyl.** For every planar context Π and every Q, naturally in Q,

  Alg_{O_{Cyl(Π)}}(Q) ≃ Fun(Δ¹, Alg_{O_Π}(Q)).

*Proof.*
1. *The tensor with [1].* Q ↦ Q^{[1]} := Fun(Δ¹, Q), with the pointwise structure, is an accessible endofunctor of Op that preserves limits. So it has a left adjoint, written O ↦ O ⊗ [1], and Alg_{O⊗[1]}(Q) ≃ Alg_O(Q^{[1]}) ≃ Fun(Δ¹, Alg_O(Q)). The last step holds because algebras are computed pointwise in a cotensor. As a left adjoint, – ⊗ [1] preserves colimits, and in particular cell attachments.
2. *It suffices to compute the cells.* O_Π is an iterated pushout of free pieces, and so O_Π ⊗ [1] is the same iterated pushout of the pieces tensored with [1]. It remains to show that each piece tensored with [1] is presented by the part of Cyl(Π) that the piece adds, relative to what earlier pieces add. That is a statement about algebras, so it is checked by Yoneda.
3. *A colour.* The algebras of one colour are the underlying ∞-category of Q. Its arrows are presented by x₀, x₁ and e_x.
4. *A free family of operations.* Let K be a space. An algebra of Free(K·T) is a choice of colours together with a map K → Q(a_{x₁}, …, a_{x_n}; a_y). An arrow of such algebras is two of them, maps e on colours, and a map from K to the space of squares, Q(a; a_y) ×_{Q(a; a′_y)} Q(a′; a′_y) with the path from e_y ∘ f₀ to f₁ ∘ ⟪e⟫. So Free(K·T) ⊗ [1] is presented by two K-families f₀, f₁ and a K-family of squares.
   - At K = ⊤ these are f₀, f₁ and s_f.
   - Relative to S^{d−2} → D^{d−1}, the extension consists of two (d − 1)-disks, c₀ and c₁, and an extension of the family of squares from S^{d−2} to D^{d−1}. The family is already fixed on S^{d−2} and at the two ends. So the extension is a d-disk D^{d−1} × I attached along ∂(D^{d−1} × I) = S^{d−2} × I ∪ D^{d−1} × ∂I. In kernel dimension that is a cell of dimension d + 1 with the stated boundary, namely σ_c.
5. Steps 2–4 identify O_Π ⊗ [1] with O_{Cyl(Π)}, as cell complexes, piece by piece. Step 1 then gives the lemma. ∎

**What it gives the gluing.** Marked-gluing analysis §5.3 uses exactly Alg_{O_{Cyl(Π)}} ≃ Fun(Δ¹, Alg_{O_Π}), with arbitrary object legs e_x and invertible squares. The lemma gives this in every dimension. A slot head over Π is an operation of O_Π. Its (HR) cell is the operation of O_{Cyl(Π)} that relates the head at the two ends. It exists and is unique up to contractible choice exactly when S40's side condition holds over Cyl(Π), which is S40's soundness proof applied to Cyl(Π). So the gluing needs from S40 only two things: the formulation, and its closure under Cyl.

**What it does not use.** It does not use the rewriting form of §2.5 or the compatibility of the group collapse with the node collapse. It does not use Squier's theorem, and dimension ≥ 3 is not a separate case. The planar cube-complex proof of the §40 check (§4) is the case of a Π without cells: there O_Π is free, so O_Π ⊗ [1] is the free operad on the cylinder.

**Scope.**
- Directed cells on the spine (§2.3) are not covered. The squares are invertible because operation spaces are spaces. §5.3 does not ask for lax squares.
- Q is the underlying ∞-category of the Gray-monoidal ambient, which is the setting of slot-coherence §4.

**Status:** argued here, checked (see the note at the top of this section), under E20. Agreement on the formulation is pending with S40.

### 41.1 Lemma Cyl with directed cells on the spine [in-house, 2026-12-22, argument level]

> **Checked 2026-12-22 (`reviews/lemma-cyl-directed-check-2026-12-22.md`): Lemma Cyl′ and the closed formula hold, with two arguments replaced.**
> - *Step 4:* C1′ is not needed. J is a point up to equivalence, so K × J relative to its boundary is one `inv` cell directly (§1.2 of the check). "K ⊗ J relative to that boundary is one cell" holds for D¹, not for J.
> - *The Proposition's proof does not hold:* the regular bimodule is not free on the identities, and Higher Algebra 2.4.3.18 is about space-valued operads. §2 of the check proves the formula by reading directed cells as cube inputs, which puts it inside that theorem. That proof was read independently, and its corrections are applied.
> - *Fillers:* they are unique for operation-case heads too (§3 of the check).

This section proves the sketch of `reviews/lemma-cyl-check-2026-12-22.md` §4 (C1), together with the analogue of its closed formula (§2 there). The syntactic form, with `inv` squares and directed spine cells (`slot-coherence.md` §2.3 combined with §2.4), is S40's part.

**Setting.** A planar context Π with spine nodes that carry directed cells (`slot-coherence.md` §2.3) presents a pair P = (𝓜, 𝓔):
- 𝓜 is the planar ∞-operad, equivalently its monoidal envelope, presented by the objects, the nodes and the `inv` cells, as in §41.
- 𝓔 is a category enriched in (Cat_ω, ⊗_Gray). It has the objects of 𝓜, and its underlying ∞-category is 𝓜. It is presented by adding the directed cells of the spine nodes to the hom-objects.
- 𝓜 acts on 𝓔 by L ⊗ –, and the action is a functor of maps of L. This structure has ⟪L, α⟫ and not ⟪α, R⟫ (§2.3's restriction to the spine), and composition along the spine is the Gray tensor of hom-objects (§2.3's device).

A target Q is the Gray-monoidal ambient, read the same way: its underlying monoidal ∞-category acting on Q itself. Alg_P(Q) is the ∞-category of maps P → Q of such pairs. Its morphisms are maps of objects whose squares are invertible in every dimension: an invertible square for each node, an invertible filler for each directed cell, and so on.

**The cylinder.** Cyl(Π) is formed as in §41. Its boundaries are defined as in §3 of the check. For a directed cell c of dimension d, the copies c₀ and c₁ are directed, and the filler σ_c, of dimension d + 1, is `inv`.

**Lemma Cyl′.** Naturally in Q, Alg_{P_{Cyl(Π)}}(Q) ≃ Fun(Δ¹, Alg_{P_Π}(Q)), with the arrows above.

*Proof.* The steps are those of §41.
1. *The cotensor.* Q^{[1]} has as objects the arrows of Q. Its hom-object from a → a′ to b → b′ is the pseudo-square object Q(a, b) ×_{Q(a, b′)} Iso(Q(a, b′)) ×_{Q(a, b′)} Q(a′, b′). Here Iso(X) := X^J is the cotensor by the walking `inv` arrow, and the action is pointwise. Pseudo squares compose under the Gray tensor of hom-objects, because the filler is `inv` and the interchange of an `inv` cell is `inv`. Q ↦ Q^{[1]} is accessible and preserves limits, so P ↦ P ⊗ [1] exists, preserves colimits, and satisfies Alg_{P⊗[1]}(Q) ≃ Alg_P(Q^{[1]}).
2. *Reduction to cells* is as in §41: P_Π is an iterated pushout of free pieces.
3. *Colours, nodes and `inv` cells* are §41's steps 3 and 4.
4. *A directed cell.* Let c be a cell of dimension d in a hom-object, presented by K := D^{d−1}, a free ω-category, attached along ∂K. An algebra gives a functor K → Q(a, b) on the given boundary. An arrow of algebras adds a natural equivalence between e ∘ F₀ and F₁ ∘ e as functors K → Q(a, b′), that is, a functor K × J → Q(a, b′). J is a point up to equivalence, so K × J relative to ∂K × J ∪ K × ∂J ≃ K ⊔_{∂K} K is one disk with its top cell inverted. The piece added is c₀, c₁ and σ_c `inv` (`reviews/lemma-cyl-directed-check-2026-12-22.md` §1.2). Only the copies are directed. The transition is not directed in any dimension, so σ_c has no lax or oplax orientation (§1.1 there).
5. As in §41. ∎

**Proposition (closed formula, directed).** P ⊗ [1] ≃ P × [1]^⊔. Here the right side has colours (x, i), and its hom-object at ((x⃗, i⃗); (y, j)) is 𝓔(x⃗; y) if every iₖ ≤ j and is empty otherwise. So P_{Cyl(Π)} at (x⃗₀; y₁) is 𝓔_Π(x⃗; y).

*Proof* (`reviews/lemma-cyl-directed-check-2026-12-22.md` §2, with F1–F3 of `reviews/lemma-cyl-directed-closed-formula-check-2026-12-22.md` applied). Encode P as a planar ∞-operad P̂ over BM with spaces of operations:
- colours x♭ and x♯ for each object, I♯ for the empty word, and ⟦K⟧ for each Gray cube K;
- P̂(x⃗♭; y♭) = 𝓜(x⃗; y) and P̂(x⃗♭, z♯, ⟦K₁⟧, …, ⟦K_m⟧; y♯) = Map(K₁ ⊗ … ⊗ K_m, 𝓔(x⃗, z; y)), and likewise with I♯;
- the cubes among themselves form □.

A ♯ colour is only the last object input, and cube inputs (time slots) come after it, so §2.3's spine restriction is built into the colours. Maps of pairs are maps P̂ → Q̂ that are the identity on □ (Heine, arXiv:2009.02428, for unary homs; the definition otherwise). Then:
1. Higher Algebra 2.4.3.18 (with arXiv:2304.05796), with the fibre taken over BM, makes arrows of algebras into algebras of P̂ × [1]^⊔.
2. Being constant on □ is a pushout along □ × [1]^⊔ → □, which is the localisation at the e_K.
3. Lowering every cube colour to level 0 is that localisation.
4. What remains has P̂'s operations exactly when every object input level is ≤ j. By the density of cubes (Campion, arXiv:2209.09376, inductive sense), this is 𝓔(x⃗; y) or empty. ∎

**What it gives.** Let h be a head over Π, of either case. The boundary of its (HR) cell lies in the mixed hom-object 𝓔_{Cyl(Π)}(x⃗₀; y₁) ≃ 𝓔_Π(x⃗; y). Under this equivalence e, the squares and the σ's become identities, and h₀ and h₁ both become h. So the identity on h fills the boundary, and the filler is `inv`.
- *Uniqueness, for heads of both cases* (`reviews/lemma-cyl-directed-check-2026-12-22.md` §3). The filler is a path from h to h in the space of cells of 𝓔_Π(x⃗; y) with h's boundary. For contexts that the side condition allows, 𝓔_Π(x⃗; y) is the free Gray device of the collapsed context. Its hom ω-categories are Steiner complexes, whose only invertible cells are identities, so the space of such paths is a point. This uses the soundness of the collapse over Π (`slot-coherence-cells-check-2026-12-22.md` §2), not over Cyl(Π).

In both cases the gluing (marked-gluing analysis §5.3) gets its (HR) cell, `inv`, from the semantic side. S40 still has to show that the rule accepts these cells syntactically.

**Inputs.** Higher Algebra 2.4.3.18 with its repair (arXiv:2304.05796); Heine's equivalence between enrichment and weak action (arXiv:2009.02428); density of Gray cubes (Campion, arXiv:2209.09376). Neither C1′ nor an end formula is used.

**Status:** the semantic half of E20 is complete at argument level. It was checked twice, the second check reading the closed formula's new proof, and F1–F3 are applied.

### 41.2 What the slot rule must accept, for the gluing (a test list for S40)

The semantic half of E20 is done (§§41–41.1). The syntactic half is a formulation of (SLOT-coh) that accepts the cells below whenever it accepts a planar context Π. Each item is something marked-gluing analysis §5.3, or the span translation, uses. Notation: Cyl(Π) is §41's cylinder, with the boundaries of `reviews/lemma-cyl-check-2026-12-22.md` §3.

**A. Cyl(Π) is a planar context of the rule.**
1. *Colours and legs.* x₀, x₁ and a unary node e_x : (x₀ ▸ x₁) for every object x. The e_x are not `inv` (§5.3 takes arbitrary object legs).
2. *Copies.* f₀, f₁ for every node f, including nullary nodes.
3. *Squares.* An `inv` 2-cell s_f : e_y ∘ f₀ ⇒ f₁ ∘ ⟪e_{x₁}, …, e_{xₙ}⟫ between composites for every node f : (x₁, …, xₙ ▸ y). At n = 0 it is e_y ∘ f₀ ⇒ f₁.
4. *Copies of cells.* c₀ and c₁ for every cell c. They are `inv` if c is, and directed if c is directed, on the spine nodes f₀ and f₁.
5. *Fillers.* For every cell c of dimension d, an `inv` cell σ_c of dimension d + 1. Its boundary is the cylinder of c's boundary, defined by recursion on the boundary terms (the check's §3). Its two faces are c₀ whiskered by e_y and c₁ precomposed with the e's, joined through the squares and the σ's of c's faces. At d = 2 this is σ_α : s_g ; (α₀ ▹ e) ⇛ (e ◃ α₁) ; s_h. The cell σ_c is `inv` even when c is directed.

**B. Points of the current form that A tests.**
6. *Linearity.* Cyl(Π) is not linear when Π has an internal wire x: x₁ is the output of e_x and also of the copy g₁ of the node g that produces x, and x₀ is used by both e_x and g₀'s consumer. §2.3 asks for a linear Π when Π has directed cells. So the combined form must allow this, for example by asking linearity of the directed spine only.
7. *The spine of Cyl(Π).* c₀ sits on f₀, which is followed by e_y. c₁ sits on f₁, whose inputs carry e's. Both must count as spine nodes: f₀ is in the last (unary) slot of e_y, and f₁'s e's stand to its left. No directed cell may stand in a slot with R nonempty.
8. *Higher `inv` cells between composites.* A Π with `inv` cells of dimension d has a cylinder with `inv` cells of dimension d + 1 (item 5). So the class must contain all dimensions. This is the case §2.5 leaves open.
9. *Directed cells next to `inv` fillers.* For two spine nodes f, g with directed cells β, α, Cyl(Π) has the tiles σ_β ⊗ α₁ and β₀ ⊗ σ_α (`reviews/lemma-cyl-directed-check-2026-12-22.md` §1.3). These are Gray tiles with one `inv` factor, so the device must accept an `inv` cell against a directed one on the spine.

**C. The (HR) cells as heads over Cyl(Π).**
10. *Coherence-case heads.* For every head h : s ⇒ t over Π that the rule accepts, the cell HR_h : h₁ ; S_t ⇛ S_s ; (h₀ ▹ e) over Cyl(Π) is accepted, and it is `inv`. S_s and S_t are the cylinders of the boundary terms.
11. *Operation-case heads.* The same cell for an operation-case h over Π, for example ⟪L, α⟫, is accepted as an `inv` coherence-case head over Cyl(Π). Both sides have the same image in the device after the squares and σ's are collapsed. Semantically it is the identity on h, and it is unique (§41.1). The current combined form makes a head `inv` "in the coherence case only", so it must classify HR_h as coherence case.
12. *Variables.* HR_h uses exactly the variables of Cyl(Π) over h's variables: their copies, the e's at their colours, their squares and their σ's. The coherence case needs Var(lhs) = Var(rhs) = Var(context), so the context of HR_h is the cylinder of h's own context, not the whole of Cyl(Π).

**D. Cylinders over the shapes of the span translation.**
13. *Spans.* The span translation uses powers of the single span Λ = (0 ← r → 1) (Theorem R, second reading). P ⊗ – preserves colimits, so P ⊗ Λ is two cylinders glued along the copy r. The rule must accept that context, with HR cells along each leg.
14. *Iterates.* P ⊗ (Λ × Λ′) = (P ⊗ Λ) ⊗ Λ′, so the class must be closed under the cylinder construction iterated. That gives the higher (HR) cells: the next dimension, as in row 8 of the tests in `reviews/lemma-cyl-check-2026-12-22.md` §5.
15. *Composites of transitions.* For two consecutive legs, the HR cell along the composite leg and the paste of the two HR cells are joined by an `inv` head over the cylinder over [2] (two cylinders glued end to end, with the composite leg e′ ∘ e and an `inv` 2-cell e″ ≅ e′ ∘ e). This is the composition law that §38.6's coherence of ν uses.

**What would close E20.** A formulation of (SLOT-coh) for one class of planar contexts containing every kernel context Π, and closed under items 1–9 and 13–15, in which items 10–12 are instances. Soundness is needed over Π only, by §41.1's uniqueness. A test that S40 can run is to check items 10 and 11 in Agda at the smallest new cases: Π = (x, y, f, g, α : f ⇒ g directed), and Π with one `inv` 3-cell.

### 41.3 The closed formula for every shape J [in-house, 2026-12-22, argument level; checked, `reviews/slot-tensor-closed-formula-check-2026-12-22.md`, PR 1874, fixes applied in PR 1880]

This is the step that `slot-coherence.md` §2.7 (PR 1842) leaves to this thread. Its Theorem B assumes that P ⊗ J ≃ P × |J|^⊔ for every shape J. Here P is P_Π, the pair presented by Π as in §41.1, Π ⊗ J is §2.7's Leibniz tensor, and |J| is the ∞-category that the unary computad J presents.

> **Checked 2026-12-22** (`reviews/slot-tensor-closed-formula-check-2026-12-22.md`, PR 1874, by hand and by brute force for bare Π). Steps 2–5 hold. Two fixes are applied below.
> - **G1.** Products made with only one `inv` square per pair of arrows do not present the product poset. [1]³ keeps the hexagon, and [2] × [1] lacks the cell (ι, a), so in both cases a hom is S¹. The product of shapes must be their Leibniz tensor J ⊠ J′ (below).
> - **G3.** In step 1, the general-C argument is the pushout along □ × C^⊔ → □, not a localisation.

**Shapes whose |J| is a poset.** [1], Λ and [2] (with its composite arrow and `inv` 2-cell) present the posets [1], Λ and [2]. The product of two shapes is their **Leibniz tensor** J ⊠ J′. It has a generator (j, j′) of dimension dim j + dim j′ for every pair, with the Leibniz boundary, and it is `inv` whenever both dimensions are ≥ 1 or either generator is `inv`. This is §2.7's mark rule applied with Π := J. It presents |J| × |J′|, because Π ⊗ (–) has the algebras of Fun(|J|, –) by the Proposition. So iterating the cylinder, (Π ⊗ J) ⊗ J′ = Π ⊗ (J ⊠ J′). A product with only the squares does not present |J| × |J′|: at [1]³ the 3-cell (a, b, c) is missing. **Theorem B needs |J| to be a poset**, since its hom-objects must be 𝓔_Π or empty. So §2.7's class of shapes should be the closure of [1], Λ and [2] under ⊠ and gluing along objects, stated in the rule (G2 of the check, S40). The closure is contained in the shapes whose |J| is a poset, because ⊠ gives products of posets, and gluing posets along a common object gives a poset with no new composites. That is the class wanted.

**Proposition.** For every shape J (objects, non-`inv` arrows, and `inv` cells of dimension ≥ 2 between composites of arrows), naturally in Q,

  Alg_{P_{Π⊗J}}(Q) ≃ Fun(|J|, Alg_{P_Π}(Q)) ≃ Alg_{P_Π × |J|^⊔}(Q).

So P_{Π⊗J} ≃ P_Π × |J|^⊔. Its hom-object at (x⃗ at levels j⃗; y at level j) is 𝓔_Π(x⃗; y) × ∏ₖ |J|(jₖ, j). When |J| is a poset, that is 𝓔_Π(x⃗; y) if every jₖ ≤ j, and empty otherwise.

*Proof.*
1. *The right-hand equivalence* is Higher Algebra 2.4.3.18 (with arXiv:2304.05796), with the fibre taken over BM for the typed P̂ of §41.1. It holds for every ∞-category C, so it holds at C = |J|. The hom formula is steps 2–4 of §41.1's proof with C in place of [1]. Being constant on □ is the pushout P̂ × C^⊔ ⊔_{□ × C^⊔} □. At a cube input this pushout takes the colimit over the possible levels of that input below the output level j, which is |C_{/j}|. That is contractible, because C_{/j} has a terminal object. So the hom-object is 𝓔_Π(x⃗; y) × ∏ₖ C(jₖ, j) for **every** ∞-category C. For weakly contractible C the pushout and the localisation agree, which covers every shape generated in §2.7, V = (0 → t ← 1) included.
2. *Both sides send cell attachments in J to pullbacks.*
   - On the right, Fun(–, A) does, since |J| is the colimit of its cells in Cat_∞.
   - On the left, Π ⊗ J is defined generator by generator. So attaching a cell j to J adds exactly the generators (c, j), with the Leibniz boundary, and P_{Π⊗(J ∪ j)} is the pushout of P_{Π⊗J} and P_{Π⊗j} over P_{Π⊗∂j}. Then Alg_{(–)}(Q) turns that pushout into a pullback.
   - So it suffices to treat a single cell j relative to its boundary.
3. *An object* of J gives one copy of Π: Alg_{P_Π}(Q) = Fun(pt, –).
4. *An arrow* is Lemma Cyl (§41) and Lemma Cyl′ (§41.1), which are exactly the relative statement over the two end objects.
5. *An `inv` cell j of dimension d ≥ 2*, attached along ∂j. Relative to its boundary, a d-cell of Fun(|J|, Alg) is a homotopy of dimension d − 1 between (d − 1)-cells of arrows of algebras. That homotopy has:
   - at each colour x, an `inv` d-cell (x, j) between the given legs;
   - at each entry c, an extension of the given data from ∂(K_c × D^d) to K_c × D^d, with the top cell of D^d inverted.

   As in §41.1, step 4, with D^d_inv in place of J, that extension is one `inv` cell of dimension dim c + d. This is the generator (c, j), with the Leibniz boundary, and it is `inv` as §2.7's mark rule says. A directed c is covered too, because the extension is read in the cartesian product K_c × D^d_inv. Its j-direction is invertible, so no directed interchange enters.
6. Steps 2–5 give the left-hand equivalence by induction on the cells of J. ∎

**What it gives Theorem B.** The assumption of Theorem B holds for every shape in §2.7's class: [1], Λ, [2], their products, and anything else generated by objects, arrows and `inv` cells. The identification of the non-object generators (c, j) with identities, which Theorem B uses, is the case C → pt of step 1: the map P_Π × |J|^⊔ → P_Π. The (c, j) lie over identities because their j-component does.

**Status:** argued, unchecked. With it, the semantic side of §2.7 has no open step. §2.7 and Theorem B are checked against §41.2 in `reviews/slot-tensor-check-2026-12-22.md`: all fifteen items are met, and Theorem B uses §41.1's uniqueness within its hypotheses.

## 42. r6 Q2 by the semantic route: strict associators and unitors over the whole kernel [in-house, 2026-12-22, argued; checked with fixes, `reviews/kernel-soundness-42-check-2026-12-22.md`, PR 1917, all applied]

*At the coordinator's request.* Q2 asks whether T_≈ (A, U, D₀ and clause (ii), congruent under every former) reflects inhabitation over the two-tier kernel 𝒦, in every finite context and degree (`conservativity-reduction.md` §9; ledger S66). The pure part is reduced to checked inputs in PR 1876. This section tries the semantic route and gives the case list. The syntactic route is with "Settle what the surface may identify" (SID), and the split is in §42.5.

### 42.1 A rule that blocks Q2 as stated: opaque definitions

**Observation.** An opaque definition (spec §1.6) is a head whose only rules are (op) and (opq-mark). That is exactly the head h of `r222-full-kernel.md` Theorem 2.1 (Agda-checked, `CaTTExp.Surface.HeadCongruence`), which has no rule beyond (op).

Take o with arity (x, y : ⋆, f : x → y), type ⋆ and body y, over Γ₀ = (a, b, f, c, g, d, k). Put w₀ = (f ; g) ; k and w₁ = f ; (g ; k).
- o[a, d, w₀] ≈ o[a, d, w₁] by congruence, so 1 inhabits B := o[a, d, w₀] → o[a, d, w₁] in T_≈.
- **Machine-checked** (`tools/researcher-checks/opaque-congruence-2026-12-22/opq.ktt`, kcheck): o seals; B is a well-formed type; the kernel rejects the identity at B; and the body is not visible, since o[a, d, w₀] → d is rejected at 1_d.
- *In the binder kernel, B is uninhabited.* This is Theorem 2.1, item 3, verbatim: h there is any head with only (op), and the mark judgment is a parameter, so (opq-mark) is covered.
- *In full 𝒦.* By `r222-full-kernel.md` Proposition 3.1, Q2 needs a 𝒦-term o[σ₀] → o[σ₁] built without the body. No rule of 𝒦 produces a cell whose endpoints are two applications of one head at different arguments unless that head has an action. Extending Theorem 2.1's colouring to every 1-cell former of 𝒦 would turn this into a proof that B is uninhabited. That is obligation **O1**, and it is mine. The decision below does not depend on O1.

*O1, first attempt (2026-12-22) [argued].* Two obvious proofs fail.
- *A model.* Any model that interprets o naturally in substitutions interprets it by a family over the object of Δ_o-tuples. In a homotopical model ⟦σ₀⟧ ≃ ⟦σ₁⟧, so the family identifies them. In a posetal or (−1)-truncated shadow, ⟦w₀⟧ = ⟦w₁⟧. Neither separates o[σ₀] from o[σ₁], so the separation must read raw syntax.
- *A raw translation into 𝒦 over (Γ₀, P, Q : ⋆).* Send o[τ] to P when τ is literally (a, d, w₀), and to Q otherwise. This commutes with coherences, which are head-free, and with (op). It fails at BREP-β and FULL-uni: a body over Γ, Δ may contain o[a, d, z] with z bound, which goes to Q, while its instance at z := w₀ goes to P.

What rescues it is that a bound argument of o occurs only inside bodies, never in an object position of Φ or Δ, because o-terms are not in the `lim` or `acc` grammar. So an instance can change the colour only of intermediate objects inside a body, not of its type. Turning this into an invariant needs a logical relation over all instances of bodies. That is the open part.

So **Q2 is false for 𝒦 with opaque definitions under full congruence**, at least in the binder kernel, and an always-on surface (S) would accept terms that cannot be elaborated. The same holds for insertion (E): "insertion works everywhere" fails at B.

**Two repairs** (standard 3: a description and a comparison, not a question):
- **(O-i) Opaque arguments are rigid for ≈.** o[σ] ≈ o[σ′] only if σ = σ′. Conversion in the *type* of o[σ] stays, since the type is a template B_o[σ] whose ≈-changes are transported by coherences.
  - *Cost:* none in the kernel. The surface may refuse an identification that a kernel cell does witness, for instance when B_o is a type of maps into ⊤. Nothing is lost that a written cell cannot supply.
  - *Example:* lemma : T[σ] at σ = (…, (f ; g) ; k) is accepted where T[(…, f ; (g ; k))] is expected. The two terms lemma[σ₀] and lemma[σ₁] are distinct, and a type that mentions both needs a written cell.
  - *Conservativity (corrected after the check):* (O-i) is **not** sound outright. It reduces Q2 to **Q2 for 𝒦 with rigid heads allowed in bodies**, which is still open.
    - Lemma 3.3 needs every head rigid, and under (O-i) only o is.
    - An o applied to bound variables of a body is moved by σ in β's type c[σ]. T_≈ gets c[σ′] ≅ c[σ] by congruence of the leg, and T gets it through the (cone) cells, not through any action of o. So that case belongs to BREP's action at a body containing a rigid head.
    - An o[σ] whose σ is typed only by conversion has no T-counterpart to abstract back to. **O2 is false as stated [argued 2026-12-22, `reviews/semistrict-surface-heads-r7-revised-analysis-check-2026-12-22.md` §5].** An opaque map q with a parameter a : u ⇒ u can have a type that contains a but not u, because FULL's body hides the type of a. Then q[σ] with a : f ; 1 ⇒ f typed by conversion has a T-type that T does not inhabit. The arguments of a rigid head must be compared together with the types they are used at.
    - Subject reduction survives (check §1).
- **(O-ii) Each opaque definition exports its action.** A rule (opq-act) gives o[C] for every cylinder C : Γ → Cyl(Δ_o), checked once from the body's action b̃, at every level, with the coherences (C2′)–(C5).
  - *Cost:* the trusted base grows by one schematic rule. The action of b must exist, which is the rest of Q2 for the opaque-free kernel. Every change to the body changes b̃, but the interface stays the same, so S76's goal holds.
  - *Example:* lemma[σ₀] and lemma[σ₁] are identified, as for transparent `let`s.

**Recommendation: (O-i)**, now. It removes the counterexample, costs nothing in the kernel, and introduces no identification. Its conservativity is the reduction above, so it is no worse than Q2 itself, while (O-ii) depends on Q2 for its own soundness. (O-ii) is an extension that can be added once Q2 holds for the opaque-free kernel. **The rule for opaque heads needs a decision in the surface spec (SID).**

### 42.2 What the semantic route is, and what it cannot bypass

The literature form of the semantic route is Hofmann's quotient model, generalised without UIP by Bocquet:
- *Coherence of strict equalities in dependent type theories*, arXiv:2010.14166, Theorems 7.9 and 8.4;
- *Towards coherence theorems for equational extensions of type theories*, arXiv:2304.10343, Theorem 8.1.

Both conclude a Morita equivalence (Isaev, arXiv:1804.05045), which gives conservativity of inhabitation in every context. Their hypotheses:
- weak identity types with J, a cumulative hierarchy of universes and funext;
- acyclicity of the higher congruence that the equations freely generate, on every cellular model.

Neither transfers to 𝒦 as stated.
- *𝒦 has no J and no universes* (standard 5). J is what makes every type former respect paths. In 𝒦 its substitute is a coherent action of each former on `inv` cylinders, which is SID's Conjecture 4.1″. Theorem 2.1 shows this is a real hypothesis, and §42.1 shows one rule of 𝒦 that does not meet it.
- *Acyclicity on cellular models of 𝒦* is the general-context contractibility that every route has met (`r222-full-kernel.md` §4.6 and §4.9's conclusion). For the pure part it is the follow-up's weak equivalence HD → UV_∞D (PR 1876, conditional on its inputs). With heads it is (MIX).

So the semantic route does not bypass the hard step. What it adds is a uniform way to discharge (MIX-body), below. §40's gluing does not help directly. It reflects marks and canonical forms from a glued model, and conservativity needs a model whose terms are raw terms. The only such model is the syntax, which is Bocquet's setting.

### 42.3 (MIX-body) from fibre uniqueness [argued]

**Fibre uniqueness (FU) for a former F.** Let Prem_F be the space of F's premise data and Out_F the space of F's outputs with their structure (Kan complexes of raw terms with `inv` cells, as in follow-up §3.1). F has (FU) if Out_F → Prem_F is essentially ω-surjective and essentially ω-injective (FHM Def. 3.1.1–3.1.2), relative to any fixed boundary. Then its fibres are contractible. This is the form that `r222-full-kernel.md` §3.4 proves for DES and argues for BREP.

**Proposition M (restated after the check).** Let c be a body over Γ, Δ, built from variables, pure coherences, rigid atoms and applications of formers that have (FU). Let σ ⇝ σ′ be a **decorated** change of presentation of the computed telescope, in the sense of follow-up §5.1 (the record fixes the image in V, and its space is contractible). Assume the change is **constant on the arguments of every rigid atom**. Then the space of decorated comparisons between the readouts c[σ] and c[σ′] is contractible relative to their **lifted ends**. Comparisons from changes and from word conversions both count. This holds given follow-up §1 for the pure part. So two such paths p and q are homotopic relative to the ends **when their end lifts coincide**, or when a comparison of the lifts is supplied at the index, as in follow-up §5.2's slice construction (hypothesis **(E-lift)**).

*What fails without (E-lift).* In follow-up §3.3, p runs in the K factor and q in the hofib factor. They share their ends in M, not in the source, so contractibility gives only p ≃ e(γ₀) · q · e(γ₁)⁻¹, for loops e(γᵢ) at the readouts. This is §3.3's own caveat about two prescribed ends.

*Proof sketch.* Induct on c. The induction carries the statement about spaces, not about pairs.
- **A pure word in atoms.** Here follow-up §3.3 applies, once its hypothesis holds: a contractible space K of choices of the atoms' arguments and changes, mapping coherently to assignments. Each atom is F(args). By the induction hypothesis its argument paths are determined up to a contractible choice. By (FU) the space of output comparisons over a given premise comparison is contractible. So K is the iterated fibre product of contractible spaces, which is contractible. §3.3's evaluation then gives a contractible source over the space of comparisons, and (E-lift) puts both p and q over the same ends.
- **A binder atom** (Λ, ⟨–⟩ of FULL or SUB, glue). Its premise datum is a body over a larger context. The induction hypothesis on that body gives the premise comparison up to contractible choice, and (FU) at the binder lifts it.
- **A variable.** Its changes are constant.
- **Rigid atoms.** By hypothesis the change is constant on their arguments, so they are constant along it. If a change moves a rigid atom's arguments, then there is no word conversion between the readouts (rigidity), and no change path either (no action). That case is covered by the binder's own cells (§42.1). The assembly must show that every comparison a T_≈ derivation needs is of the constant kind (obligation **O3**).
- **What could fail.** The induction stops at an atom without (FU), or at a pair of paths whose end lifts are not comparable. ∎

So **(MIX-body) reduces to (FU) for each former**, in the relative form. That turns the one mixed obligation of `conservativity-reduction.md` §9 into the per-former list below, which SID's program already builds as actions. (FU) is the statement those actions must meet: contractible fibres, not only existence.

### 42.4 The case list: one entry per binding rule

The column (FU) says where fibre uniqueness stands. "Argued here" means this section, unchecked.

| Rule (spec) | What (FU) asks | Where it stands | Owner |
|---|---|---|---|
| coh (pure part) | follow-up §1: HD → UV_∞D a weak equivalence, every finite pure D | conditional on the AU inputs and the D₀ resolution (PR 1876 check) | SID |
| DES t⁻ˡ, t⁻ʳ, λ, ρ | contractible left and right inverse data | `r222-full-kernel.md` Prop. 3.4, sketch, checked; Lemma G checked | SID |
| BREP-form, at a change of θ | transport of cones T essentially bijective | §3.5, every finite Θ, sketch, checked by two readers | SID |
| BREP-form, at a change of Δ | translation of models with (C3)–(C5) | §3.6, sketch, checked; (C3)–(C5) open (§4.7, item 3) | SID |
| BREP-leg, -cone, u, w | P_θ = π ∘ − essentially bijective | from Λ (surjective) and η (injective), §3.4 | SID |
| BREP-intro, -β, (higher) | body action, all levels | §§4.2–4.3, sketch, checked; list apex (E1) open (S40(e4)) | SID, S40 |
| BREP-mark | marks transfer | (E) of §4.7; mark judgments agree on ≈-classes | none needed |
| INIT, colim, ⊗, I, residuals, LOC-fib's pushout | instances of BREP | as BREP; LOC-fib's Fib(C)-data open (§4.7) | SID |
| FULL-uni, -lift, -mark, at fixed L and c | ι ∘ − : K(W, Full) → K(W, L) full and faithful at every level | **checked** (check §3): ⟨h⟩ with ε gives surjectivity, and FULL-lift with its mark clause gives injectivity at each level. **Open:** invariance of the premise c(w ; h) ms along `inv` paths h ⇒ h′. It needs c's action along the change, which is Proposition M again, and ms closed under conjugation by `inv` cells, which holds for inv by evidence | this thread |
| FULL-form, at changes of L and c | transport of Full(L; x. c ms) along L ≃ L′ and c ⇝ c′ | from FULL-uni once the premise transfers; **open** | this thread |
| SUB-form, -uni, -lift, -tail, -cons | ι ∘ − full and faithful on cells meeting the premises; all `inv` cells lift | **checked at levels 0–1** (check §3), with SUB-cons for `inv` comparisons between maps. **Open:** levels ≥ 2 through Proposition H (`groupoid-core.md` §2.2), which reduces (higher) to SUB-cons; and premise transfer for profile marks other than inv, which needs those marks to be replete under conjugation by `inv` cells of L, or the row restricted to inv profiles | this thread |
| DESC₀, DESC_{k+1} | R_μ essentially bijective along cocartesian cells | §4.9, argued, two checks; DESC_{k+1} at every k | SID |
| DESC-cc, DESC-univ, DESC-tr | marks, and a template result type | §4.7 (DESC-tr "easily"); marks by (E) | SID |
| trinit, trhom and the fillers of ⋆^{≤n} | contractible filler spaces | §3.2 (Trunc), argued, every level by fill | SID |
| Sorts over bases: companions d°, r°, ε | BREP's action at changes of base models | §4.7 (i)–(iv), open | SID |
| (PAR), nested μ | change of Δ with coherence | §4.7 item 3, open | SID |
| SLOT-coh, multimap cut | slot actions with (C1)–(C5) | §4.7 (a) open; multimap cylinders not defined | SID, S40 |
| (op) at an opaque head | none: no action | **blocks Q2**, §42.1; rigid under (O-i) | this thread (O1); SID (surface rule) |
| Computed shapes P, Tr_n | (MIX-glue) at cones over finite Θ | `conservativity-reduction.md` §9, argued; HSS | SID |
| Computed shape Desc^μ | (MIX-glue) on Γ's Gray cylinder | open for Γ with loops or identity boundaries | SID |

### 42.5 Split with SID, and what is left

**This thread** takes:
- O1, B uninhabited in full 𝒦 (a colouring, or a substitution-stable model in which the two bracketings differ, check §1);
- O2 and O3, the reduction of (O-i) to Q2 with rigid heads in bodies;
- Proposition M's hypothesis (E-lift);
- (FU) for FULL and SUB: premise invariance, FULL-form, SUB above level 1, repleteness;
- the assembly: Q2 ⇐ (FU) for every former, the pure part, and (MIX-glue).

**SID** keeps:
- the per-former actions and their (FU) form;
- the pure inputs;
- (MIX-glue) for Desc^μ;
- the surface rule for opaque heads.

**Assessment.** The semantic route gives Proposition M and the opaque obstruction. It does not reach the step every route has met: (FU) for BREP at changes of Δ, companions and multimaps, and (MIX-glue) on looped Γ, all of which reduce to general-context contractibility. That is not progressing clearly in house. A general prompt should ask for conservativity of T_≈ over a kernel whose formers satisfy (FU), with opaque heads rigid, or for a counterexample.

## 43. R_μ at a partial marking: the transport rule (FIB-tr) [in-house, 2026-12-22, argued; first form checked in PR 2019; rule restated in lift form (§43.5), which is unchecked]

*At the coordinator's request, after `reviews/invertibility-cores-exactness-r6-response-check-2026-12-22.md`, consequence 2. Ledger E25.*

### 43.1 The gap, confirmed

Spec §9.2 called R_μ : Fib(S) → Desc^μ(Γ; γ) a substitution map. At an unmarked arrow f : x → y of Γ, R_μ(E) needs a map E_f : E_x → γ(f)*E_y over γ(x) for every fibration E over S. The cocone cell at f is a lax cell ι_f : ι_x ⇒ ι_y ∘ γ(f) between maps γ(x) → S, a map γ(x) ⊗ ⟦D¹⟧ → S. The only lifting operation is (CF-1)'s ℓ^♮. Its domain (p ↓ X)^♮ = E ×_X [⟦D¹⟧, X]^♮ admits a family of arrows only when it factors through γ(x) × ⟦D¹⟧, because maps W → [⟦D¹⟧, X]^♮ are maps W × ⟦D¹⟧ → X. A Gray cell does not factor that way unless it is pseudo. So (CF-1), (CF-hom) and (CF-wh) give the transport point by point, as the target of a chosen lift at each point, but not as one map over γ(x). The check's decorated structure satisfies items 1–6 and every other former and has no such map, so the transport is not derivable.

**Did C5⁺ treat R_μ as derived? Yes.**
- §40's rows 36 and 37, §38.10 and §2.1 (row 12) read R_μ as restriction along the legs: as given in syntax, and as the straightening equivalence in C.
- No row gave a displayed solution for E_f at an unmarked f, because no kernel rule produced E_f.
- So the "whole kernel" of C5⁺ was a kernel in which R_μ u, and so DESC₀'s and DESC_{k+1}'s conclusions at a partial μ, were not well-formed terms. The semantic soundness of DESC (row 12) is unaffected, since R_μ was always interpreted by restriction.
- With (FIB-tr) added, C5⁺ needs one more row, row 47. Row 47 is checked in lift form (§43.5), so C5⁺ covers the whole kernel again at argument level.

### 43.2 The rule

Spec §9.2 now has (FIB-tr) with four clauses. Its most general form is any base X, any parameter object B, and any lax cell c : c₀ ⇒ c₁ between maps B → X. R_μ is defined from it:
- E_x := ι_x*E;
- E_v := tr_{ι_v}(E) along the cocone cell at v, read over B_v;
- E_v's boundary cell by (tr-nat) and (tr-comp);
- κ_v `inv` at a marked v by (tr-ps).

The higher-dimensional entries need no separate rule, because B_v = γ(x) ⊗ Dᵈ⁻¹ absorbs the dimension. On cells, R_μ uses (tr-map). The comparison of (tr-map) is not `inv` for a map u that does not preserve cocartesian cells (it is the cell tr′ ∘ u ⇒ u ∘ tr that the cocartesian universal property gives), so DESC_{k+1}'s restriction to cocartesian θ is unchanged.

### 43.3 Soundness in C

c*E is a fibration over B ⊗ ⟦D¹⟧, which is the one-arrow lax colimit of 1_B. By spec §9.2 step 2 (the mixed collage form, §9.0 row G⁺; the corollary cited here before does not state it, see §43.6, which has a direct proof), such a fibration is a triple (E₀, E₁, any map E₀ → E₁ over B). tr_c is the third component, the restriction of the straightened functor along c.
- (tr-nat) holds because the equivalence commutes with base change in B and in X.
- (tr-comp) holds by DESC at μ = all for the pseudo pushout of two cylinders along an end.
- (tr-ps): a pseudo cell gives a fibration pulled back from B × ⟦D¹⟧, whose transport is ℓ^♮'s.
- (tr-map): a map of fibrations over B ⊗ ⟦D¹⟧ restricts to a lax square of triples, which is pseudo exactly when the map preserves cocartesian cells.

The status is citation level, with the same citations as row 12.

### 43.4 The gluing (row 47) [sketch]

tr_c is an operation head. Under A §1's criterion C′(a), it needs a displayed filler at each point and at each cell of the displayed tower.
- *Points.* Take a displayed point (b, e) of c₀*E. b ∘ c is a lax cell from ⊤, and every such cell is pseudo, so (tr-ps) at B = ⊤ identifies tr_c(b, e) with the target of the chosen lift ℓ^♮(e, c(b)). The same holds semantically. ℓ^♮ is already glued (rows 36–37). So the displayed filler is the displayed lift's target, and its identification is the (tr-ps) cell, which is `inv` and in D.
- *Cells of B.* For a cell β : ⟦Dᵏ⟧ → B, (tr-nat) reduces tr_c on β to tr along c ▹ β, over the base ⟦Dᵏ⟧. Its lax-naturality cell at a point e is, pointwise, a transport in the level-k fibration of the (CF-hom) tower along the corresponding cell of c ▹ β. That transport is the tower's lift structure at points, which is glued (row 36) and identified in D by (tr-ps) at that level. Induct on k.
- *Vertical cells of E.* At fixed b, tr_c is the fibre transport, and (tr-ps) at B = ⊤ identifies it with ℓ^♮'s action on fibres.
- *The clauses.* (tr-nat), (tr-comp) and (tr-ps) are declared `inv` cells between maps with sound marks (§43.3), so they are in D by the head-mark clause, as for BREP's comparison cells. (tr-map) is `inv` only at cocartesian u, and there its pointwise form is again (tr-ps) at the ends.
- *Span translation (route (B), §32).* (B2) gets one more line: tr at J applies the head to the translated arguments, and its transition cell is the (tr-nat) cell along the transition, which is in D.

**What needs checking.** The step from pointwise fillers to a displayed map over B, which is the step that fails in syntax without the rule, must hold in the glued model. The claim is that it does because the S-component is the semantic tr, which is a map over the semantic B, and A's criterion asks only for fillers at points and at cells of the tower. That reading of C′(a) for a map-valued head over a non-discrete B is the point to check.

### 43.5 The lift form, which replaces §43.2's clauses (2026-12-22) [argued, unchecked]

Two findings on the first form:
- the independent check (`reviews/fib-tr-check-2026-12-22.md`, PR 2019) found gap G1. The naturality cells of tr_c at cells of B were unconstrained, so the gluing had no displayed filler there;
- the r7 reading (`reviews/semistrict-surface-heads-r7-rigid-reading-2026-12-22.md` §6, PR 2021) found that the cells of (tr-ps), (tr-nat) and (tr-comp) were chosen separately and joined by nothing. For example, υ : tr_1 ⇒ 1 from (tr-comp) and the cell from (tr-ps) at the degenerate ĉ.

The check's proposed fix, a fifth clause (tr-cell), would add one more separately chosen cell. *Heuristically*, (tr-cell) does not follow from the four clauses of the first form. No countermodel is given, and nothing below depends on this (check, `reviews/fib-tr-lift-form-check-2026-12-22.md`). (tr-nat) along β only moves the question to the base ⟦Dᵏ⟧, where c ▹ β is still lax. (tr-comp) composes along D¹ only. (tr-map) is about maps of fibrations. None of them mentions E's hom fibrations, and lifting the family of mixed cells c(β) from (CF-hom) meets the same product-only obstruction as E_f one level up.

**Decision: the lift form (repair (a) of the r7 reading, form (F) of `chosen-cells.md`).** The lift form gives tr_c together with one lax lift λ_c : pr₀ ⇒ pr₁ ∘ tr_c over c, with the three rules below. *Since 2026-12-23* the spec states (tr-lift) at every distinguished χ and derives (tr-cc). The two forms are equivalent (`kernel-shortcuts.md` §4, checked), so what follows covers both: for a distinguished χ with filler v, `inv` by (tr-cc), R_{χ,–} is R_{λ,–} after precomposition with v, and the displayed fillers at χ are the inverses of that equivalence.
- (tr-mark): λ_c is distinguished (components at points cocartesian, naturality cells distinguished in the CF-hom tower);
- (tr-lift): LIFT, for every s and T, for R_{s,T} := (pr₁ ▹ –) ∘ (λ_c ▹ s), from cells tr_c ∘ s ⇒ T over B to 2-cells pr₀ s ⇒ pr₁ T over c ▹ π s;
- (tr-cc): the LIFT₀ filler at a distinguished 2-cell is inv.

**Derived, not declared.** Each of the following is a LIFT₀ filler at a candidate lift, inv by (tr-cc). Any two fillers over one lift are joined by LIFT₁, which joins every pair in the reading's table:
- (tr-ps), at the ℓ^♮ lift of a pseudo c;
- (tr-nat), at λ_{c ▹ h} and at base change along φ;
- (tr-comp), at the identity cell and at the pasting of two lifts;
- (tr-map), at u ▹ λ_c, every k. The higher form is LIFT₀ at W := c₀*E ⊗ ⟦D^{k−1}⟧, with faces joined to tr_c(∂u) by LIFT₁, not equal to it (check H2);
- (tr-cell), which is now part of (tr-mark).

The pair υ and d of the reading are both fillers at the identity lift, so LIFT₁ joins them.

**Soundness in C.** tr_c and λ_c are the collage's third component and canonical lax cell (§43.3). (tr-lift) is the collage's universal property for families: pointwise it is the cocartesian property, and at cells of W it is the hom fibrations' cartesian property. Its statement over B ⊗ ⟦D¹⟧ for families is argued, not cited. That is the point to check.

**Gluing (row 47), for the lift form.** (FIB-tr) is now a head with a universal property, stated by LIFT, like DESC and FULL-lift. So A §1 applies as it does there. Choose the semantic tr_c and λ_c as the displayed solution. The (tr-lift) fillers are the inverses of the semantic equivalence R_{s,T}. Their marks hold because those maps are equivalences. (tr-cc) holds at a **distinguished** lift, where the filler is invertible at points and at each cell of W, since its naturality cells compare two cartesian lifts of one base cell. *Corrected 2026-12-22* (`reviews/semistrict-surface-heads-r7-rigid-reading-2026-12-22.md` §7, PR 2036): as first merged, (tr-mark) and (tr-cc) asked only for cocartesian components at points. That made every 2-cell `inv`: at c = 1 over ⊤, any θ with identity components and a non-invertible naturality cell α. The premise is now the whole family, distinguished, and the five derivations meet it (spec §9.2). Checked (`reviews/fib-tr-lift-form-check-2026-12-22.md`, PR 2040): (tr-lift) is sound, the five derivations meet the distinguished premise, and G1 disappears: the naturality cells of tr_c at cells of B are part of the universal solution, not free terms, and (tr-cell) is a derived statement about them.

### 43.6 Soundness of (FIB-tr) in C from one theorem, without the collage [2026-12-23, argument level; **checked** in `reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md`, with P1–P3 and U1 applied]

*By "Check the strict inner interchange proof". It answers the item of `detection-rules.md` §5: is the kernel's `cocart` Gepner–Heine's notion in the sense that (FIB-tr) needs? It is. Read from the paper itself: Gepner–Heine, "Fibrations in Oriented Category Theory", arXiv:2607.18418v1 (below: GHF).*

**A wrong citation.** §43.3, row 47 and spec §9.2 cited "Gepner–Heine 2608.02592 Cor. 2.3.24" for the mixed collage form. That corollary (of "Colimits in Oriented Category Theory") says that Fun^lax(B, C) → Fun^lax(B, D) is a cocartesian fibration when C → D is. The corollary with the same number in GHF is the hom formula of Fun^lax(D¹, B). Neither is the collage. But the first is what (FIB-tr) needs, and it gives a shorter proof.

**The theorem used.** GHF Theorem 4.2.5, in the dual form of its Corollary 4.2.7 (1):

> If p : E → X is a cocartesian fibration and W is any object, then p_* : Fun^lax(W, E) → Fun^lax(W, X) is a cocartesian fibration. An n-cell of Fun^lax(W, E) is p_*-cocartesian iff, for every m ≥ 0 and every m-cell of W, the associated (n + m)-cell of E is p-cocartesian.

*How the dual is obtained, and what "cocartesian" means in it.* By GHF Cor. 2.2.38, Fun^oplax(C, D)^co ≃ Fun^lax(C^co, D^co). Apply Theorem 4.2.5 to p^co over W^co, and then co. So "p-cocartesian" here and below means cocartesian in GHF's sense **for the cocartesian fibration p**, that is, p^co-cocartesian. Since co applies op to the homs, these 2-cells are *cartesian* on homs. Definition 3.2.2 applied to p itself gives another class in dimension ≥ 2.

An n-cell of Fun^lax(W, E) is a map W ⊠ Dⁿ → E. So its 1-cells are the kernel's 2-cells between maps W → E, and the condition on them is exactly `dist`: m = 0 is the components, and m ≥ 1 the naturality cells at every level.

*Orientation.* The naturality square of θ at β : w → w′ has a filler g(β) ∘ θ_w ⇒ θ_{w′} ∘ f(β). When θ is lifted, θ_{w′} ∘ f(β) is known and g is wanted, so the filler is lifted with a given target. That is the cartesian variance of (CF-hom). In the other tensor order the filler would be reversed and would need a given source. So the variance of the hom maps fixes the order, in the kernel and in GHF alike.

**Proof of (FIB-tr), (tr-mark) and (tr-lift).** Let c : c₀ ⇒ c₁ be a 2-cell between maps B → X.
1. *tr_c and λ_c.* Put W := c₀*E, with π : W → B. The map pr₀ is an object of Fun^lax(W, E) over c₀ π, and c ▹ π is an arrow of Fun^lax(W, X) from it. It has a p_*-cocartesian lift λ_c : pr₀ ⇒ t. Here p t = c₁ π, so t = pr₁ ∘ tr_c for a unique tr_c : W → c₁*E over B.
2. *(tr-mark).* λ_c is p_*-cocartesian, so it is `dist`, by the second half of the theorem.
3. *(tr-lift), at every distinguished χ : pr₀ s ⇒ pr₁ T over c ▹ π s.* By the second half, χ is a p_*-cocartesian arrow of Fun^lax(W, E), for the W of s. By GHF Definition 3.2.2 (1) the square

       Mor(pr₁ T, pr₁ T′)   →   Mor(pr₀ s, pr₁ T′)
              ↓                        ↓
       Mor(c₁ π s, c₁ π s)  →   Mor(c₀ π s, c₁ π s)

   is a pullback of (∞,ω)-categories. Its fibres over the identity and over c ▹ π s are the cells T ⇒ T′ over B and the 2-cells pr₀ s ⇒ pr₁ T′ over c ▹ π s, with their higher cells. So R_{χ,T′} is an equivalence, at every level at once. ∎

(tr-cc) follows as in the spec. No straightening, no collage and no fibration over B ⊗ ⟦D¹⟧ is used, and the case of families, which §43.5 marks as argued, is covered. The mixed collage form is still cited for DESC₀ at an unmarked variable (spec §9.2, step 2), which *builds* a fibration from a map.

**The kernel's `cocart` is GHF's notion.** GHF defines: p is a cocartesian fibration if p^co is anticocartesian, that is, every k-cell of X^co lifts to a cocartesian cell with given source (Definitions 3.2.6, 3.2.9).

*What soundness of (FIB-tr) needs: `cocart` evidence in C gives a GHF fibration.*
- *(CF-1).* The marked cotensor and comma are Fun(D¹, E) and E ×_X Fun(D¹, X) for the *cartesian* functor object, because maps into them are maps out of W × ⟦D¹⟧. In C an `inv` unit and a pseudo counit with the triangle τ_ℓ are a fully faithful left adjoint to r^♮. By GHF Corollary 3.2.11 this says that p is 1-cocartesian, and that the arrows with ε^♮ `inv`, the colocal objects, are the p-cocartesian ones.
- *(CF-hom) and (CF-wh).* GHF Proposition 3.2.12 characterises the notion by induction: 1-cocartesian, the maps on homs are fibrations of the dual variance, and pre- and post-composition with arrows preserve their cocartesian cells. Under co, the variance on homs is `cart`, since (p^co)_{x,y} = (p_{x,y})^op and `cart` is defined through op. Restrict the kernel's clauses at the generic pair and the generic triple to points. This gives the three conditions at each n, and p is a fibration iff it is an n-fibration for every n.
- *`dist`.* A k-cell is GHF-cocartesian iff all its whiskers with arrows are cocartesian in the hom fibrations (Definition 3.2.2 (2), read for p^co). With (CF-wh) that is the case as soon as the cell itself is.

So the pseudo premise and the lax conclusion fit together: the pseudo clause is asked at every level of homs, with whiskering, and Theorem 4.2.5 turns this into lax families.

*The converse,* which DESC₀, (LOC-fib) and the heads need because they conclude `cocart`: a GHF fibration has the kernel's clauses *over* T := E × E and not only at points. Apply the theorem at every W.
1. p_* is a cocartesian fibration. Corollary 3.2.11 for p_* gives the adjoint of (CF-1) at families W → E, for lax cells. Take for W the generic object of the clause.
2. Pseudo cells lift to pseudo cells: a naturality cell of the lift is cocartesian over an invertible cell, so it is invertible (Remark 3.2.5 with Example 3.2.4). This gives the marked form.
3. The lifts are stable under W′ → W, because the p_*-cocartesian cells are described pointwise.
4. Proposition 3.2.12 for p_* gives (CF-hom) and (CF-wh) at W.

Corollary 4.3.15 of GHF states the same for arrow objects: Fun^{oplax,cocart}(D¹, E) → Fun^oplax(D¹, X) ×_{Fun^oplax({0}, X)} E is an equivalence. Maps W → Fun^oplax(D¹, E) are maps W ⊠ D¹ → E, so this is the universal lax cell ℓ : p ↓ X → [⟦D¹⟧, E] of `detection-rules.md` §3.

**From GHF's ambient to the models.** GHF works with ω-categories that need not be complete (univalent). C and the coinductive model D are full subcategories of complete objects. The restriction needs two facts: complete objects are closed under limits, and Fun^lax(W, E) is complete when E is. Both are in `marks-soundness.md` (the 𝒱 paragraph: completion is a strong monoidal reflector, Campion Cor. 3.15).

## 44. (G-abs), abstraction over the points of a groupoid: row 51 [in-house, 2026-12-22, argument level; the rule is checked (`reviews/g-abs-check-2026-12-22.md`, PR 2078), this row is not independently checked]

The rule is spec §6.10, in LIFT form, with the side condition (repairs R1–R3 of the check applied):

```
(G-abs)   G grpd_1,  q : Y → G,  r : P → Y,  G, Y, P not mentioning g
          R : Sect_Γ(P → Y) → Sect_{Γ, g : ⊤ → G}(P_g → Y_g),  restriction      ⟹  LIFT for R
```

### 44.1 Lemma (relative descent of sections over a glued groupoid)

Let G̃ be a glued object whose mark `grpd_1` holds in the gluing: the syntactic derivation, and the displayed component in P_{grpd_1} relative to G(SG) (§39.4). Let Ỹ → G̃ and P̃ → Ỹ be glued maps. Then the glued restriction R̃, from sections of P̃ → Ỹ to families of sections of the fibres over the glued generic point, is an equivalence in the fibre over the syntactic image.

*Proof.*
1. *The total is a groupoid.* G(SG) is a groupoid, because G sends the syntactic `grpd_1` derivation into P_{grpd_1} ((e) of §39.4). The displayed component is relatively `grpd_1`: its cells are `inv` as soon as their images are. So the total |G̃| is a space.
2. *Descent in Cat_ω.* A map to a space is a cocartesian fibration, because equivalences lift. Straightening exhibits the total Ỹ as colim_{g ∈ |G̃|} Ỹ_g. So, by the adjunction, maps out of Ỹ over P̃'s base, and with them sections of P̃ → Ỹ, are lim_{g ∈ |G̃|} of the sections of the fibres. Call this restriction R^•.
3. *The point variable.* A glued term in Γ̃, g is interpreted over the glued comprehension, so it is a family over all of |G̃|, functorial along its paths. That includes the displayed points over each closed syntactic point. This is the reading that rows 33 and 48 use for point binders, here for a term premise. So a glued family over g is exactly an element of the limit in step 2.
4. *Relative to the syntactic image* (corrected after `reviews/g-abs-row-51-check-2026-12-22.md`, F2). A glued section is a triple: the syntactic section, its image under G, and the displayed section over that image. So R̃ is the fibre product of three restrictions:
   - R_syn, on syntax, an equivalence by the rule itself (LIFT);
   - R_G, for the sections of G(SP) → G(SY) over the groupoid G(SG), an equivalence by Cat_ω descent over a space, the argument of step 2 for G(SG);
   - R^•, on the displayed parts, from step 2.
   A fibre product of equivalences is an equivalence, so R̃ is one in the fibre over the syntactic image. ∎

### 44.2 Row 51, in full

The criterion is A §1 for a head with a universal property stated by LIFT, as for DESC, FULL-lift and (FIB-tr) (row 47).

1. *Existence of the displayed operation.* For a glued t in Γ̃, g, the displayed abs(t) is the inverse of R̃ (Lemma 44.1) applied to t's displayed component, over the syntactic abs(t). β_t is the counit of that equivalence, which is `inv`.
2. *The higher lifts.* LIFT_{k+1} fillers are the inverse of R̃ on k-cells of the section objects. Lemma 44.1 is stated for the whole section ω-categories, so they exist at every k, with `inv` comparison cells.
3. *Universality (C′(a)).* The chosen displayed solution is the inverse of an equivalence, so any other displayed solution is joined to it by a contractible choice. That is "choose the universal one", as in row 47. No cell is chosen separately, because LIFT₁ joins abs(t) with every section whose restriction is t.
4. *Marks.* β_t and the LIFT comparisons are `inv`: they are comparison cells of an equivalence, and A §1 item 2 applies.
5. *(d), transport along D.* The operations are inverses of an equivalence natural in (G, Y, P). So conjugating the inputs by `inv` cells conjugates the outputs, and terms that mention abs transport.
6. *Substitution.* g is discharged and never substituted. Under σ : Δ → Γ, the glued G̃[σ], Ỹ[σ] and P̃[σ] satisfy the lemma's hypotheses again, since `grpd_1` is stable under substitution.
7. *Spans (route (B)).* An (G-abs) term at each vertex of a span is given by the rule, and the comparison between vertices is by LIFT₁. This is as for (FIB-tr).

| # | Rule | Gluing | Checked | Depends on |
|---|---|---|---|---|
| 51 | (G-abs) in LIFT form (spec §6.10; ledger E28) | A §1 for a LIFT-stated head; displayed solution = the inverse of R̃, an equivalence by Lemma 44.1; items 1–7 above | in house, not independently | Lemma 44.1 steps 1 (relative `grpd_1` gives a groupoid total) and 4 (componentwise limits); DESC in Cat_ω at a groupoid index |

### 44.3 The standing constraint, and a check of the existing rules

*This section is the one statement of the constraint. It is a condition on the rules of the kernel, to be met by the soundness proof of every rule that produces a term. It is not a condition on terms, no checker tests it, and the spec and the kernel sheet do not list it as part of (G-abs). A proof for a new term rule must say which of (a), (b) below it meets.*

(G-abs) fixes the reading of a **term** judgment in Γ, g as a family functorial along the paths of G (step 3). That is the reading every term former already has: terms are maps out of the context object, and substitution of a moving point w := p must be sound. The pointwise reading is used only for **mark** premises at point variables: FULL-uni (and through it (INV-pt)), and the (GLB) premises. Marks are properties, so there the two readings agree on what they conclude.

So the constraint is: **no rule may produce a term in a context with a point variable g whose soundness rests only on the pointwise reading.** The standard example is a path b → g at a generic point of a connected G. Over BZ, with (G-abs), it would give a section of the universal cover.

**The criterion** (after the check, F3). At each instantiation, every term a rule produces is either
- (a) built functorially from its term inputs, or
- (b) unique up to contractible choice, given its premises.

Under (b), a pointwise choice is automatically functorial. A rule that meets neither condition could produce a term that is correct at each point separately and still not functorial along the paths of G.

Every former, classified (check §3):
- *(a):* (COH) and the operations, LOC-fib, schemes (proof-relevant ones are already excluded, which is the same constraint), and opaque definitions;
- *(b):* the truncation fillers (T-hom-pt), (T-fill) and (T-ctr), even when C depends on g; SUB and FULL, whose lifts are unique lifts into monos; (DES), linv/rinv/λ/ρ(e), dinv and the object-atom data; the LIFT-stated heads BREP, DESC, (FIB-tr), INIT, and (G-abs) itself.

(T-fill) at n = −1 and (T-ctr) are safe because their output is unique up to contractible choice at each instantiation. Families over G need not be constant.

No existing rule violates the constraint. Ledger E28 points here.

**(EQ-pt) against the criterion** *(history: (EQ-pt) is a lemma since 2026-12-23, row 53)* (row 53; `reviews/eq-pt-check-2026-12-22.md` §4). (EQ-pt) concludes a mark. The terms it makes available, v⁻ by (DES) and its cells, are unique up to contractible choice, since v is fully faithful and so the space of lifts (j, e) at each point is empty or contractible. That is clause (b). Its inputs j and e are terms at a generic point w, so they are already families along the paths of Core(W), as (G-abs)'s step 3 reads terms. At the test case BZ the rule produces no path b → w: its first premise fails there (Hom_⊤ = ⊤, Hom_{BZ}(b, b) = ℤ). Like (INV-pt), it moves information from Core(W) to W, and the full-faithfulness premise is what makes that sound. v⁻(w) is joined to the supplied lift j[w] by w ; v⁻ ≅ j[w] ; v ; v⁻ ≅ j[w], an `inv` cell, not a reduction.

## 45. Fib(X) as a finite context: the cocart scheme, and the rows that read it [in-house, 2026-12-22, argument level, unchecked]

The defect, found while encoding DESC in Rocq: Fib(X) was an infinite context, because (CF-hom) is a tower. So DESC₀'s input Desc^μ(Γ; γ) and the (FIB-tr) row's (E, p, …) were not finite judgments. The repair, now in spec §9.2: `cocart`/`cart` are mutually declared proof-relevant schemes, `dist`, `dist-pres` and `cc` are property schemes, and Fib(X) := (E, p cocart). Ledger E29.

**Same meaning.** Tow_cocart(p) is the final coalgebra of the clause functor (`mark-schemes.md` Theorem 9.5), and its elements are the infinite instances of the old entries. The clause cells and marks are the same, so the interpretation is the same in every model. In C, `inv` clauses inside the evidence are read as item (h) of §38.7 reads tower-sourced `inv`, exactly as the old `inv`-marked entries were.

**Finite certificates and R1.** The certificates that conclude cocart are base change and maps between groupoids. Their recipes use only (DES) and coherence evidence for their `inv` clauses: pullbacks of `inv` cells, and the equivalence r^♮ for groupoids. So the towers they produce are genuine in C, with no tower-sourced `inv`. The primitive evidence heads of DESC₀, (LOC-fib) and DESC^− are interpreted by the data that rows 19, 35–39 and 52 already construct.

**The rows.**
- *Rows 19 and 35–39 (DESC), 47 ((FIB-tr)), 52 (v = −), and (LOC-fib).* Each row constructs the displayed ℓ^♮, η, ε^♮, τ_ℓ and the CF-hom tower for its outputs. Those are now read as the displayed projections of the evidence head. Mark transfer (§39.4) applies to cocart as a scheme:
  - (a) fibrations are replete;
  - (b) they are stable under limits and base change, by the certificate;
  - (c′) holds by the rows' constructions;
  - (d) fibrations are invariant under conjugation by `inv` cells, through (S-conj);
  - (e) G sends cocart evidence to fibrations, because the projections are interpreted.
  No row changes its argument.
- *`cc` and `dist`* are properties. They are transported cellwise as `ps` is (§39.4 table), and their recursion runs through the cocart evidence.
- *FULL-mark and unfolding* are unaffected. Unfolding treats cocart evidence like any scheme evidence, and FULL takes `cocart` through its property certificate (`property-certificates.md` §4.1, 2026-12-23), with the test read over the whole of j/J (§52 item 7); F4 predates certificates. Mark transfer (d) for cocart rests on (S-conj) for former schemes, which needs the formers' action on `inv` cells, (Core) (F7).
- *Check:* `reviews/fib-finite-form-check-2026-12-22.md` passes with F1–F9, all applied here and in spec §§3.9, 9.2 and 9.4, except the owed parts of F3 (the certificate theory for former templates, and the closure of grpd_1 under the comma and the cotensor) and F6 (pinning the mate citation).

**Truncated objects.** *Withdrawn* (F5): Hom_E(x, y) is a hom of [⟦D¹⟧, E], which is not a groupoid, so the hom maps above level n + 1 are not maps between groupoids. A fibrewise version is not needed, because the mark is already one finite premise.

**Open.** An independent check, by "Review the Rocq port". Also: whether (S-∀-nat) is needed for `cc` and `dist`, which have ∀-clauses over generic `dist` cells. They are properties, so nat is trivial there.


**The parameter condition S1 at `cocart`** (PR 2409). (CF-wh) is dist-pres, a ∀-clause whose parameter is marked dist, and dist is read from the same declaration's evidence. That is a name of the declaration in a parameter context, which S1 forbids in general. It is fine here because dist uses only ε^♮, which comes from the ∃-clauses: form the towers without (CF-wh), define dist from ε^♮, and then impose (CF-wh) as a property of those towers. So `cocart` and `cart` are a two-stage declaration, each stage satisfying S1.

## 46. Tower-sourced `inv` in C: a counterexample to (S-conj), the rules it reaches, and the gluing case for (CYL-ind) [in-house, 2026-12-22, argument level, unchecked]

Asked by the recheck of (CYL-ind) (`reviews/cyl-ind-recheck-2026-12-22.md` §3) and by the coordinator. Ledger E30.

> **Checked 2026-12-22 (`reviews/kernel-soundness-46-check-2026-12-22.md`); corrections applied below.** §46.1 is correct. §46.2: every former that takes an `inv`-marked entry (INIT, BREP, FULL-uni, SUB-uni, marked limits and colimits) belongs in row (II), and (GB-cut) in row (I). What C models is the kernel without the tower sources. §46.3 holds with three repairs: the comparisons read as a primitive path, a comparison at every user scheme, and a row for ind under a binder.

### 46.1 (S-conj) is unsound in C at tower evidence

C is Loubaton's inductive (∞,ω)-categories (§22.2). ℰ is ORW's walking coinductive isomorphism (arXiv:2603.11005, Def. 5.14). Its tautological arrow f : 0 → 1 has a tower of inverse data (ℰ → ∗ is ∞-surjective, so the data lift against boundaries) and is not invertible in C (ORW Remark 5.15, by Lemma 5.10).

*The main example: P := ps.* Suspend once, so that f has hom-dimension ≥ 1. 1_x is `ps`, and conj along the cylinder c below gives f `ps`. By Theorem 2.2′ that says x ⊗ f is invertible for every x, and for generic x that means f is. `ps` is not a tower, so there is no weaker reading to fall back on. So (S-conj) fails in C whatever is propagated.

*The example at Inv, which shows that the flag is lost.*
- Context: Γ := (E : ⋆, x, y : ⊤ → E, f : x → y P).
- P is the proof-relevant user scheme of coinductive inverse data, which is cyclic: P(f) := ∃ g : y → x, ∃ η : 1_x → f ; g carrying P, ∃ ε : g ; f → 1_y carrying P.
- The cyclic entailment certificate P ⊑ Inv gives f inv by cert(…). It has two templates, because P's η points the other way from Inv's r: the root t, with s = s′ = π_g(t), l := ε, r := the P-inverse of η; and the P-inverse π_g(t), with s = s′ = t, l := the P-inverse of η, r := ε. This is tower-sourced, and item (h) of §38.7 flags it.
- c is the cylinder from 1_x to f: its sides are 1_x and f, and its filler is the unitor. Its cells are `inv` by can, by cert(…) and by (S-coh′).
- (S-conj) gives f inv by conj(c; e_c, can).

*Why this is false in C.* The evidence head is conj, which is not on §38.7's list of tower sources. So the conclusion is read as the kernel judgment `inv`, and spec §3.9 justifies conj by "in C, an `inv` cylinder is a path". Interpret Γ in C by E := ℰ, f := the tautological arrow, and P's evidence := ℰ's canonical tower. This interpretation exists, because P-marks are interpreted as P-towers (Theorem 9.5), in every model. Then the conclusion says that f is invertible, which is false in C. It is true if conj passes on the flag, since f does have a tower. So this example shows only that the flag is lost. The `ps` example above shows the failure that no flag repairs.

*Conclusion.* (S-conj) is sound in C only when e_c uses no tower, and §3.9's scope sentence is wrong as stated. Item (h)'s flag does not propagate through conj, or through any evidence form that takes `inv` evidence as input. So (CYL-ind) without R1 is unsound in C for the same reason, and its soundness rests on the marked gluing alone, as for (S-conj) (§46.3).

### 46.2 Every rule that reads `inv` as an equivalence in C, and whether tower evidence reaches it

Tower evidence reaches every rule with an `inv` premise. (S-sub), inv-intro and the evidence forms do not track the source, and a variable marked `inv` can be instantiated by tower evidence.

**(I) Rules whose conclusion is again `inv`.** These are (OP-inv), (INV-fac), (INV-obj), (DES-inv), dinv, inv-intro, (LIFT-inv) and (LAM-inv) at FULL (not at SUB, which is row (II)), (SUB-tail), can and rel. Also in row (I): (S-conj) at a P all of whose clause marks are Inv or schemes of the same kind, since P is then read as a tower throughout and §9.6's projections build the transported tower from cells that exist in C; and (GB-cut_{ρ,n}) at the five unmarked rows, where r : H → B is an equivalence that lifts towers (check §3). In C, a functor sends a tower to a tower, so the conclusion holds in C *as a tower*. These rules are sound in C exactly when their output inherits the flag. Without the flag, each one launders tower `inv` into kernel `inv`, as conj does in §46.1. (DES) itself is sound at tower evidence: its outputs are the tower's components, which exist in C as data. Its `inv` outputs inherit the flag.

**(II) Rules that conclude an absolutely-read mark, or data in a sub-object.** These fail in C at tower input, whatever is propagated:

| Rule | What it concludes | Failure in C at ℰ's arrow |
|---|---|---|
| (S-conj) at a P with an absolutely-read clause mark | P at the far end | §46.1 (`ps`) |
| (CYL-ind), (S-∀-nat) | transport along c | c is not a path |
| (INV⇒PS); (FULL-mark) with `ps by inv(e)` (row 48) | t ps | ps means "x ⊗ t is invertible for all x" (Theorem 2.2′); x ⊗ f is only a tower |
| (SUB-cons) | a lift ē into Sub(L; π) with ē inv | the k-core contains only genuinely invertible cells, so there is no lift |
| (GRPD-intro), (GRPD-intro-rel), (TRUNC-intro) | X grpd_k / trunc | X := ℰ, with inverse data from (DES) on tower evidence; ℰ is not a groupoid in C |
| (MIX-intro), (target) | t mix | the same, at the square |
| DESC₀ at a κ_v or a marked comparison that is `inv` by a tower; DESC_{k+1} at θ inv; (DESC-cc) | glue, or fillers | descent (GH, Loubaton) is for genuine equivalences |
| (LOC-fib) ("up to inv cells") | a localisation that is a fibration | as for DESC |
| **every former with an `inv`-marked entry in its input**: INIT recursion and BREP's legs at (f : x → x)^inv, marked limits and colimits, localisations | the recursor | Y := ℰ with 0 and 1 identified, f the image of u. μΔ is Bℤ, and a map Bℤ → Y sends the generator to an invertible loop, i.e. 1ₓ, which is not joined to f (no tower joins them: Y's completion is Bℤ) |
| (FULL-uni) at c(p) := p `inv` | a lift of the point f into Full(Hom_Y(x, x); p inv) | a lift is an invertible loop joined to f |
| (SUB-uni) at the profile `inv`; (LIFT-inv)/(LAM-inv) at SUB | a lift of Bℕ → Y (given by f) into the core | the core of Y at x is a point |
| (GB-cut) at (×-out) and marked evaluation, when b's `mix` came from (MIX-intro) or (INV⇒PS) at a tower | the cut | the failure belongs to those two rules |
| (EQ-pt) (row 53) | v inv | v : {0} → ℰ, with θ : const₀ ⇒ 1 lifted against boundaries: both premises hold by towers, and 0, 1 are distinct points (`reviews/eq-pt-check-2026-12-22.md` §2). Sound in D for all evidence, in C for tower-free evidence, and in the gluing | *Since 2026-12-23 (EQ-pt) is a lemma; its scope in C is that of the rules it uses, of which (MIX-intro) and (tr-cc) at `inv` premises are row (II).*

Rules that take *grpd_k* as premise, such as (OBJ-k), (OBJ-seg) and (G-abs), are consumers. They are affected only through a grpd_k concluded by a row (II) rule.

**(III) No `inv` premise:** (COH-inv), (T-fill), (T-inv), (T-ctr), (U-⊔), (U-∅), (A1), (C1′), (a′), (T-loc), and BREP-β and the INIT rows at signatures with no `inv`-marked entries.

**BREP at an `inv`-marked entry of Θ.** Row (II), by the INIT row of the table (the legs). The separate question of BREP-cone between two given models with tower components is open, and not needed: it arises only with tower sources, where C is not used as a model.

**What C still models.** *Corrected:* C models the kernel without the tower sources (INV-clock, cyclic certificates and fixE for `inv`, and entailments into Inv, which covers a user scheme shaped like Inv with an entailment into Inv; §51). Property certificates with a tower-sourced `inv` member are therefore not in that kernel either (X1 of `reviews/prop-exemption-check-2026-12-22.md`), and FULL and (CYL-ind) in C depend on this. "Every row-(II) rule restricted to tower-free evidence" is not closed under substitution, since an `inv` variable may be filled by a tower. The full kernel, with tower evidence reaching row (II), is modelled only by the marked gluing over C, in which every `inv` cell, tower-sourced included, is displayed as an equivalence (§39.6), and by D, where Lemma T ⇒ holds. So "C as a model" in the earlier soundness claims means one of two things: the restricted kernel, or the 𝒱-base of the gluing. Spec §3.9's scope sentence for (S-conj) is corrected accordingly.

### 46.3 The gluing case for (CYL-ind): ind(d) at c is the transport of d, tower-sourced c included

Gl is the pseudo comma 𝒱 ↓ 𝓛N, with 𝒱 = C (§23), read with the marked realization of Part I, in which every cell of D is realized as an equivalence. D includes the tower-sourced cells, by (h1).

1. *Every cell of c is an equivalence of Gl.* Its syntactic component lies in D, so the marked realization makes 𝓛N(c) an equivalence. Its displayed component is an equivalence by §39.6 (and by Part II §3 of the marked-gluing answer for the clock), relative to the right map s, which every interpretation of a type satisfies. A cell of a pseudo comma is invertible when both components are.
2. *The glued E_δ is contractible.* Both components are based path spaces of cores: the syntactic one in the marked realization, and the displayed one in C. A pseudo comma of contractible objects over a contractible object is contractible. Three points (check R1, R2):
   - *Comparisons as a primitive path (R1).* The adopted rule has a primitive judgment e ≈_c e′. On the displayed side, q is read as a path over c between displayed towers, so (e′, q) ranges over a based path space. On the syntactic side, a closed point (δ′, c, q) is joined to (δ, 1, refl) by (CYL-ind) itself, at A := the cylinders from (δ, 1, refl) to (δ′, c, q) with d := 1. That is a derivation in the syntax, so it is not circular, and the same argument one level up gives contractibility.
   - *Every user scheme is compared (R2).* Without a comparison at a property-certified user scheme, E_δ is contractible on the displayed side only if the scheme is a property there, and a certificate that rests on the coinductive reading does not give that (`reviews/cyl-ind-attack-2026-12-22.md` §1). So step 2 needs the comparison at every user scheme, property-certified ones included. The built-in marks are fine. This is a change to draft §5.1, owned by S66.
   - *Supplied comparisons (spec §3.9, X4 of PR 2356; G1 of `kernel-coverage.md`).* The rule now distinguishes two kinds of compared entry. At an entry whose scheme Q has a property certificate, q is **supplied** as cert_Q(conj(c; e), e′), not free. At `trunc n`, `linv_p`, the gap marks' compared entries and every uncertified user scheme, q is free. In both cases E_δ is a based path space. At a free entry, (e′, q) ranges over a based path space as above. At a supplied entry, the certificate makes Q-evidence over one cell contractible in D and in Gl (row 54), so the pair (e′, q) with q supplied ranges over a contractible space too, and the centre (δ, 1, refl) is the instance at e′ := e. So R2 now reads: every user scheme is compared, by a free q or by the certificate's q. On the syntactic side the supplied q is a term, so substitution stability is syntactic.
   - *Object entries.* A point is a closed object Z′ with an `inv` map from Z, and contractibility there is the univalence of the gluing at objects. It holds, because triples are taken over a univalent base.
*(Core_J)* (stated once, used in steps 3 and 5 and in §46.4; final-text check §4). For every J in □_Λ, the interpretation of each former in J-diagrams is natural on the core of its parameters in J-diagrams, evidence and binder bodies included, compatibly with end faces (E) and projections (I).

3. *The glued A is a family over the glued E_δ.* Its formers are interpreted in Gl functorially on cores, or unique up to contractible choice. This is §44.3's criterion, which Gl's formers meet because they are chosen by lifting along the comma projection (§32.3). Its marks satisfy transfer (d) along D-cells. For `grpd_k`, `trunc` and `linv` this is Lemma Tr along any D-cell (§39.4). For `inv` it is item (h). For `ps` and user schemes it is the §39.4 table. Gap marks and the bare atom are excluded by the scan.
4. *ind(d) is the transport.* Gl interprets ind(A; d; δ′, c) as the pair: the syntactic term, and the transport of d's displayed part along c's displayed part. The criterion of A §1 asks that s of the displayed part agree with 𝓛N of the syntactic part. Both are sections of the family 𝓛N(A) over the contractible 𝓛N(E_δ), and both have the value 𝓛N(d) at the centre, up to 𝓛N(comp). Sections of a family over a contractible base with a fixed value at the centre form a contractible space. So the two agree, up to contractible choice, and comp is displayed as the transport along the constant path. This is "choose the universal one" (A §1) for a head whose universal property is the contractibility of E_δ. It needs p ↦ 𝓛N(ind(d)[p]) to be a *section*, natural along the paths of E_δ. That comes from the syntax: ind(d) at the generic point is a term over Γ, E_δ, so it acts on cylinders between points of E_δ and on their composites, by (CYL-ind) itself (`cylinder-induction.md`, Lemma 2 and Theorem 5). So step 4 is at a point, and step 5 uses it.
5. *ind under a binder (R3)* [sketch, from the check; second reading by "Review the Rocq port"]. A term ind(…) may occur in the body of a BREP, and then Theorem R needs its value at diagrams of models, whose legs are arbitrary strong maps.
   - For a diagram shape J, the translated cylinder c^J has `inv` cells at every vertex and `inv` transitions, so it is an equivalence of J-diagrams.
   - Based path spaces in a category of diagrams are contractible for every J, since equivalences of diagrams are detected at the vertices. So steps 2–4 apply in Gl^J, with A a family by (Core_J).
   - *End faces.* Write M_J for the compatible data on the end faces. A(J) → E_δ(J) ×_{M_J E_δ} M_J A is a fibration by §21's Reedy fibrant presentation, and the centre is a trivial cofibration into E_δ(J). So a section with the prescribed centre and faces exists, unique up to contractible choice. At a degenerate cube, take the section of its root. This gives (E) and (I) of Theorem R.
   - On the syntactic side, the vertices are given by the terms ind(…), which are natural sections (step 4). Over a leg, the two composites are sections of one family over the contractible E_δ at the apex, and d's square joins them at the centre. So a square exists, unique up to contractible choice, and it is `inv` when the data is.
   (S-conj) needs no such row, because §32.3 (B2) translates conj componentwise.

*Where a failure was looked for.*
- (i) A displayed cell over a tower-sourced cell that is not an equivalence. Excluded by §39.6, but only for objects in the right class. An object of Gl that is not the interpretation of a type is never a fibre of A, so it does not arise.
- (ii) A mark in A whose transfer (d) fails along a tower cell. The table of §39.4 gives (d) along every D-cell for every mark except the gap marks, which the scan excludes.
- (iii) The 𝒱-component alone. ⟦c⟧ in C's standard interpretation is not a path, which is §46.1, but Gl never uses that interpretation.
- (iv) Q-evidence at the far end that is not compared. Excluded by the primitive comparison e ≈_c e′ (R1), at every user scheme (R2).
- (v) Lax cylinders. Excluded by the rule.

I found no case where the ind case fails and (S-conj)'s case holds: (S-conj) is the instance A := the evidence of P, by the same steps. The check agrees. **The decision of `s-forall-nat-draft.md` §5 stands, given R2 at user property schemes.**

*Status.* Checked with R1–R3, which are applied here (`reviews/kernel-soundness-46-check-2026-12-22.md`). Step 5 and the §39.6 line on projections at ind evidence are sketches, and "Review the Rocq port" second-reads them. It rests on §39.6 and Part II §3 (checked), on Part I's marked realization, and on the criterion of §44.3.

### 46.4 Naturality on invertible changes: BREP with an open body, and ∀-clauses [in-house, 2026-12-22, argument level, unchecked]

This is what step 3 of §46.3 uses, namely (Core) at the two cases the coordinator named and at the residue of the second reading (`reviews/cyl-ind-check-2026-12-22.md` §11 item 2).

- **BREP with an open body** (corrected by the final-text check §4). The problem includes BREP-β at every model, and β at x is built from ⟦c⟧ at the span shape Λ on the graph of the recursor (§14). So the induction hypothesis is (Core_J) of §46.3, at every shape. For BREP at J, let d be a path in the core of Γ at J, and pull it back along J × Λ → J.
  - By (Core_{J×Λ}) for the body, ⟦c⟧ at J × Λ moves along it.
  - By (E), the action at the two ends is the action on the cone and on c at x. By (I), the apex over the constant part does not move. This is strict for values in C. In Gl, where §46.3 reads the rule, (I) holds up to the cell κ_t in D (§32.1, Lemma C; §47.1 item 4), so the apex moves by the identity conjugated by κ_t. κ_t is given by a term, so it is natural along the path d, and the conclusion is unchanged.
  - So the cone, the recursor and β move together. Higher paths are the same with a higher path in the core. Λ on cells uses the body α in place of c.
  - If Δ depends on Γ, the initial models μΔ_x form a family over the core, since INIT is unique up to contractible choice.
  - Status: that of Theorem R: a full argued proof, including (Core_J) by 𝔼-factors (`theorem-r-proof.md` rev. 3, PR 2296). Checked in `reviews/theorem-r-proof-check-2026-12-22.md` (PR 2284), with a second reading in `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` (PR 2344). (Core_J) uses only H6a, the interval 𝔼, which holds in every model. H6b is used in ind and `conj`, not here.
  - Tower-sourced d adds nothing: in Gl, d is an equivalence (§46.3 step 1), and the argument uses only that.
- **∀-clauses.** The interpretation of evidence at a ∀-clause is a natural section. For a variable it is given (`mark-schemes.md` Theorem 9.5′ items 3′ and 8a). For a computed form it is *defined* as the recipe's values with the naturality data that (Core) gives the recipe, and for ind and conj it is the transported section. So inst at a neutral form, after substitution of computed evidence, is the recipe's value by definition, and so is its action: this is the substitution lemma, and `can` is not used (its interpretation would presuppose it). Certificates have no ∀-clauses (`mark-schemes.md` §9.2); Theorem 9.5′ item 6′ covers the clauses below. Parameter-free mark clauses, such as cocart's, are single instances, where natural and product readings agree.
- **Residue of the second reading.** The second reading reduced the gluing step to "A's transport is given by a term over Γ, E_δ". What was left were neutral ∀-instances and formers whose action term is not written. Semantically, neutral ∀-instances are the previous bullet. A former whose action term is not written is covered by (Core) through its interpretation, (a) or (b) of §44.3. That is what soundness needs. The syntactic action term is Lemma 2's output and is not used by the soundness proof.

*Open:* Theorem R's status bounds the BREP case and step 5 of §46.3. It is checked twice (PRs 2284, 2344). What remains is folding PR 2344's repairs into `theorem-r-proof.md` (the centre of the composite graph, §1.1 there, and the path of P10 in E_δ, §1.3), and a reading of the two new pieces, the package Gr_n and the path in E_δ for ind. Second reading of this section: `reviews/cyl-ind-final-text-check-2026-12-22.md` (PR 2249), repairs of §§1, 3, 4 applied here; reread after those repairs (2026-12-22), holds at argument level relative to Theorem R.

## 47. H3 and H5 for Gl^J: Theorem R in the gluing (T5 of `reviews/theorem-r-proof-check-2026-12-22.md`) [in-house, 2026-12-22, argument level; checked with repairs, §47.1]

`theorem-r-proof.md` states H3 (formers in 𝒱^J) and H5 (initial models in Mod_J(Δ)) for a presentable 𝒱. Gl is the pseudo comma 𝒱 ↓ G, G = 𝓕̂(⊤, –), and its syntactic component ranges over closed syntactic objects, so Gl is not presentable. Presentability is used only for *existence* (Adámek–Rosický). This section gets existence vertexwise from the Gl rows instead, and assembles J-diagrams by the proof's Lemma S, which needs only Reedy fibrancy.

**0. Set-up.**
- *Diagrams of a comma.* Fun(J, –) preserves pseudo commas, so Gl^J ≃ 𝒱^J ↓ G^J. An object is (S, X, s), with S : J → 𝒱, X : J → 𝓕̂ (strong transitions), and s : S ⇒ G X, pseudo-natural. G^J is G applied vertexwise.
- *Presentation.* Y_Gl is the comma of Y_𝒱 and Y_𝓕 along a strict model of G, with π : Y_Gl → Y_𝓕 a fibration (§26.3 item 3). The proof needs (a) mapping spaces with lifting of equivalences along fibrations (its Lemma 2.3, standard in any model category) and (b) J ↦ Gl^{(J)}, the pseudo cotensor, Reedy fibrant over □. *Input (G-pres):* Y_Gl carries the gluing model structure along a right Quillen strict G, simplicial, with fibrant objects the triples with s a fibration. This is what §26.3 already assumes. It is the one hypothesis here that is not a rule row, and it is recorded below as open.
- *Lemmas 1.2 and 1.3* (end faces, projections) hold in Gl^J. The cubes are finite, so Ran and constant diagrams need only finite limits and colimits, which Gl has componentwise (limits) or with the canonical comparison (colimits).

**1. The principle: vertexwise existence plus contractible packages.** *[Corrected in §47.1 item 1: only for formers computed vertexwise.]* Let F be a former whose solution space at a single object of Gl is contractible (every former is, by §44.3's (a)/(b) and the proof's packages P1–P9). Then F exists in Gl^J:
- At each vertex j, the Gl row gives a solution F(j).
- Over each transition λ : j → j′ (a strong map), the comparison of λ_*F(j) with F(j′) is a solution of the problem at j′ restricted along λ, so it lies in a contractible space.
- The cells between composites are again in contractible spaces.

So the data form a package over J with contractible solution spaces, and Lemma S gives a strict section of Gl^{(J)}, with prescribed end faces by the Reedy lifting of its inductive step. This replaces "𝒱^J is presentable". The output is *pointwise* the Gl former, which is what Lemmas 1.2 and 1.3 need.

**2. H3 for Gl^J, former by former.** The syntactic component of each is the kernel's own former applied at each vertex of X, with transitions by the former's action on strong maps. Like INIT and limits at the apexes, this is as in §26.2 and `parametricity.md` §6.4.
- *Limits, cotensors, homs, residuals.* *[Corrected in §47.1 items 1–2: homs and residuals are not vertexwise and G does not preserve them.]* G preserves them (it is representable, §§26.1, 27, lax cotensors by disks). So they are componentwise in Gl, and in Gl^J they are computed vertexwise, which is the limit in a diagram category. No package is needed.
- *Colimits and ⊗.* Displayed part colim S (resp. S ⊗ S′) with the composite comparison to G(colim X) (resp. G(X ⊗ X′)). At a vertex this is Gl's row (§23 step 2, §24). Its transitions are induced, so this is a package of type (a).
- *INIT.* See H5 below.
- *FULL and SUB.* *[Corrected in §47.1 items 1 and 4: FULL is an end over j/J, not vertexwise, and its syntactic side is the span translation.]* Componentwise sub-objects, at each vertex by Gl's rows. In Gl^J this needs (E_FULL) and (E_SUB) in 𝒱^J *and* in 𝓕̂^J. The syntactic side is the kernel's own FULL and SUB, which are natural along strong maps by FULL-uni and SUB-uni. The displayed side is row 10. Status: row 10's.
- *DESC at every k.* At a vertex, rows 19 and 35–39 in Gl. Naturality in base change, which H3 asks for: the glued DESC-univ (row 37) gives that glue commutes with base change along any map of Gl. Along a strong transition λ, base change of the glued descent data is the glued descent data of the base change, by the same row. So the vertexwise equivalences Fib(colim^μ γ(j)) ≃ lim Fib(γ(j)) assemble, and the solution space of §4's DESC package is a fibre of an equivalence at each vertex, hence contractible.
- *The LIFT-stated heads and (G-abs), (FIB-tr)* (and formerly (EQ-pt), now a lemma). Each is chosen in Gl by lifting along the comma projection with A §1's criterion (§32.3). The criterion is a universal property at each vertex, so it gives a contractible package, and principle 1 applies.

**3. H5 for Gl^J.**
- *At a point* (§§34.7–34.10). μ_Gl := (μ′, μ_𝓕, s): μ_𝓕 is the syntactic initial model, and μ′ is the initial Δ′_{μ_𝓕}-algebra in the slice 𝒱/G μ_𝓕, built with the displayed signature S′, T′ (§34.7, corrected) and the displayed terminal t_Δ for based sorts (§34.10). For a glued model σ = (σ′, σ_𝓕, s), Map_{Mod_Gl}(μ_Gl, σ) is the space of pairs: a syntactic recursion μ_𝓕 → σ_𝓕, and a displayed recursion over it. The first is contractible by the kernel's own INIT, with η and the higher (C1)–(C4) as cells (§9 (i)). The second is contractible by §34.7's displayed recursion, Map_{Δ′}(U₀′, f*U). The fibration of the first over the second has contractible fibres over a contractible base, so the total is contractible.
- *At J.* Mod_J(Δ) has strong morphisms. Let μ_J be a J-diagram whose vertices are μ_Gl at the parameters of each vertex, with transitions given by rec along the strong transitions of the parameters. These exist and are assembled by principle 1, because rec has a contractible solution space at each vertex.
- *μ_J is initial in Mod_J.* For σ in Mod_J, Map(μ_J, σ) is the homotopy limit over J (a finite Reedy limit, by (b) of §0) of the spaces Map(μ(j), σ(j)) and of the spaces of naturality cells over the transitions. Each Map(μ(j), σ(j)) is contractible by the point case. A naturality cell over λ : j → j′ is a cell between two model maps μ(j) → σ(j′) (σ_λ ∘ f_j and f_{j′} ∘ μ_λ), and the space of such cells is a path space of the contractible Map(μ(j), λ*σ(j′)), so it is contractible. A finite homotopy limit of contractible spaces is contractible. ∎
- *Marked and nested signatures.* §34.11 ((PAR) sources, `grpd_k` on operations) is vertexwise as well. Its graph construction (§34.11 item 2) is the proof's §4.6 graph lemma at a point, so it is unchanged at J.

**4. What this gives.** *[Corrected in §47.1: (G-pres) is proved as (G-pres′), and Theorem R in Gl is the relative form.]* With §§1–3, Theorem R holds in Gl^J at the status of `theorem-r-proof.md` with T1–T4, T6 and T7 applied, relative to (G-pres) and row 10 (FULL, SUB). So (CYL-ind) with tower evidence (§46.3), C5⁺ and conservativity inherit the same status, and not a sketch. (Core_J) holds in C without restriction (T6, H6a). H6b, the extension of `inv` cells to 𝔼, is needed only where an `inv` cylinder is read as a path (ind, conj), and it holds in Gl by §46.3 step 1.

**Open.**
- (G-pres): *replaced by (G-pres′), proved in §48*: Y_Gl is an algebraically fibrant object of 𝓜_or presenting Gl, with π a fibration, which is all that Lemmas 2.1 and 2.3 and §26.3 item 3 use. §26.3's step 1 (an injective replacement) is a separate open point.
- An independent check of this section.

### 47.1 Repairs after the check [applied 2026-12-22]

Checked in `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` (PR 2344), §2. The conclusion of item 4 stands, at argument level, with these four repairs.

1. **Principle 1 only for vertexwise formers.** The vertexwise construction of item 1 applies to formers computed vertexwise in J-diagrams: limits, colimits, ⊗, INIT, glue and localisation. Homs, residuals and FULL are not computed vertexwise, because a strong map gives no map between the homs at the two ends. At j they are finite ends over j/J (filed answer, `conjectures/answered/` A §5.2; `theorem-r-proof.md` Lemma 1.2). Right maps are closed under these ends, so the Gl rows still apply to them.
2. **G does not preserve homs or residuals.** Their glued interpretation uses the displayed forms of A §2, not G applied to the hom. For colimits and ⊗, the displayed part is the right factor of the composite colim S → G(colim X) (resp. S ⊗ S′ → G(X ⊗ X′)). For INIT, the displayed algebra is initial among algebras whose carrier is right over Gμ (A §3).
3. **INIT in Mod_J.** The initial model is right when models restrict along the parameter transitions. Its homotopy limit is taken over all chains of J, not only over vertices and arrows. For signatures without that restriction, A §5.2 is cited.
4. **The syntactic side is the span translation.** The syntactic component of a glued J-diagram is the span translation of the term, not a solution chosen at closed points. FULL, (MIX-intro), (GRPD-intro), (G-abs) and ind (and formerly (EQ-pt), now a lemma) have premises at a generic point, which closed points do not detect. So (I) holds only up to the path of Lemma C (§32.1, κ_t), and Theorem R in Gl is the relative form. (E) and (S) stay strict. The relative Lemma S chooses only the displayed part, over the translation. Its match with the kernel's β is A §6.

**Status.** Theorem R in Gl^J holds at argument level in the relative form of item 4, with the plan checked (PR 2344). It rests on the package Gr_n and the path in E_δ for P10, now in `theorem-r-proof.md` rev. 4 and second-read there (PR 2355), and on row 10 for FULL. (G-pres) is no longer an assumption: §26.3 only assumed it, and §48 with §48.1 proves the weaker form (G-pres′) that is used.

## 48. (G-pres) as a theorem: a fibrant presentation of Gl [in-house, 2026-12-22, argument level, unchecked]

> **Checked 2026-12-22 (`reviews/kernel-soundness-48-check-2026-12-22.md`): the construction holds, with repairs to fold in.** (1) Step 3 needs that − × N[1] preserves local equivalences (Lemma A there). (2) The Gl below is §23's unmarked comma. C5⁺ (§40) and (CYL-ind) (§46.3) use the marked gluing: C, E_D, and s right. The same proof works, since the right triples form a fibration over it. (3) Over the cubes one needs a Reedy fibration over the syntax: use the powers Y^{NJ} (Lemma B there). (4) One universe suffices, so H7′ is not needed. (5) The injective replacement of §26.3 item 1 is not open: §27 withdrew it.

§47 recorded the input (G-pres): "Y_Gl is a simplicial model category with Reedy-fibrant pseudo cotensors". That is more than §§26.3 and 47 use. What they use is the following weaker statement, which is provable.

**What is used.** `theorem-r-proof.md` asks two things of its ambient 𝒱:
- H1, that 𝒱 is presented by an algebraically fibrant object Y of 𝓜_or;
- H2(b), that J ↦ 𝒱^{(J)} is an ∞-functor □^op → ∞Cat_ω.

From these, its Lemma 2.1 builds the Reedy fibrant strict presentation Y_•, and its Lemma 2.3 lifts equivalences along fibrations between fibrant objects. No model structure *on* Y is used: 𝓜_or is the model category, and Y is one fibrant object in it. §26.3 item 3 asks in addition that the projection π to the syntax be a fibration. So (G-pres) can be replaced by:

> **Theorem (G-pres′).** There is an algebraically fibrant object Y_Gl of 𝓜_or that presents the pseudo comma Gl = 𝒱 ↓ G, together with a fibration π : Y_Gl → Y_𝓕 that presents the projection to 𝓕̂, and a map Y_Gl → Y_𝒱 that presents the projection to 𝒱.

With it, H1 holds for Gl. H2(b) holds for every (∞,ω)-category, Gl included. So Lemmas 2.1 and 2.3 apply to Gl verbatim, and so do §47 and §26.3 item 3.

**Proof.**
1. *The pieces.*
   - Y_𝓕 is the fibrant object that presents 𝓕̂ (§26.3 item 1). *[2026-12-28: in the corrected 𝓜_or of `diagram-models.md` §1 a fibrant object is univalent, so Y_𝓕 (or Y_{E_D}) presents the univalent completion of the syntactic category. The completion is fully faithful and essentially surjective, so G and Gl are unchanged up to equivalence, and the strict syntactic data go through the strict pullback M of §27 and §49.1, which carries the syntax as data. Nothing below uses that equivalent syntactic objects stay distinct (`reviews/diagram-models-independent-reading-2026-12-28.md`, D-5).]*
   - Y_𝒱 is a fibrant object that presents 𝒱 (H1). 𝒱 is the large (∞,ω)-category of small ones, so Y_𝒱 lives in the copy of 𝓜_or built in a larger universe. *Size:* this uses a second Grothendieck universe U ∈ U′ in the metatheory (H7′). This is metatheory only; the kernel gets none. Alternatively, Y_𝒱 can present the full sub-(∞,ω)-category of 𝒱 on a set of objects that contains the interpretation and is closed under the formers. That is a set because the syntax is countable. Then H7 alone suffices, at the cost of restating initiality inside that sub-object, which every package of §47 does anyway.
2. *G as a map.* G = 𝓕̂(⊤, –) is an ∞-functor 𝓕̂ → 𝒱. Every object of 𝓜_or is cofibrant, because the cofibrations are the monomorphisms (H2(a)), and Y_𝒱 is fibrant. So G is presented by a map G̃ : Y_𝓕 → Y_𝒱, unique up to homotopy.
3. *The arrow object.* Let P := Y_𝒱^{(Δ¹)} be the cotensor of Y_𝒱 by the walking arrow, for the cartesian internal hom of 𝓜_or. This internal hom is what presents Fun(Δ¹, 𝒱) with pseudo-natural squares. It is the J = Δ¹ instance of H2(b), and it is fibrant, by Lemma 2.1's argument at the poset Δ¹. The inclusion ∂Δ¹ ↪ Δ¹ is a monomorphism, so (ev₀, ev₁) : P → Y_𝒱 × Y_𝒱 is a fibration. This is the matching map of Lemma 2.1 step 3 at this shape.
4. *The comma.* Put Y_Gl := Y_𝒱 ×_{Y_𝒱} P ×_{Y_𝒱} Y_𝓕. Concretely, Y_Gl := P ×_{Y_𝒱 × Y_𝒱} (Y_𝒱 × Y_𝓕), along (ev₀, ev₁) and 1 × G̃.
   - It is a strict pullback of a fibration between fibrant objects, so it is fibrant and a homotopy pullback. So it presents the pseudo comma 𝒱 ↓ G, whose objects are (X, S, s : X → GS).
   - π : Y_Gl → Y_𝓕 is the pullback of the fibration ev₁ composed with a product projection, and it is a fibration. The same holds for the projection to Y_𝒱.
5. *Algebraic fibrancy.* Choose lifts against the generating anodyne maps. Y_Gl is fibrant, so such a choice exists. It may be taken compatible with π: choose the lifts in Y_𝓕 first, then lift along the fibration π.
   - This is what §26.3 item 3 needs: Gl's former structure is chosen over the syntactic one by lifting along π.
   - It also makes π a map of algebraically fibrant objects, so S_L(π) is a strict L-model map (Theorem L's functoriality, H1). ∎

**What it replaces, and what it does not.**
- §47's open input (G-pres) is replaced by (G-pres′), proved here with the repairs of §48.1. One universe suffices (§48.1 item 4).
- "Simplicial model category *on* Y_Gl" is not needed anywhere. The simplicial structure used is 𝓜_or's (H2(a), SM7 in Lemma 2.3).
- §26.3 item 1 (u : 𝓕 → S_L(Y_𝓕) injective on cells) is not needed. §27's strict pullback M replaces it (§49.1).

**Status.** Argued, using only H1, H2(a), H2(b) (in the form of Lemma 2.1) and H7′. Checked, with the repairs below (`reviews/kernel-soundness-48-check-2026-12-22.md`, PR 2307).

### 48.1 Repairs after the check [applied 2026-12-22; Lemmas A and B second-read here]

1. **Step 3: the evaluation is a fibration, by Lemma A, not by Lemma 2.1.**
   - Δ¹ means N[1], the walking arrow y(S(∗)). It is not the simplicial interval of 𝓜_or, whose power is the path object, and with which the comma would become the space of equivalences.
   - *Lemma A (check §1).* For an ordinary category J, L(X × NJ) ≃ LX × J, naturally in X. So − × NJ preserves local equivalences, and for a finite union K of face nerves, Y^{NJ} → Y^K ×_{Z^K} Z^{NJ} is a fibration whenever Y → Z is one. At J = [1], with K the two endpoints, this is step 3.
   - *My second reading of Lemma A.*
     - Both sides preserve homotopy colimits in X. The left side because L does and products of presheaves preserve colimits. The right side because 𝒱 is cartesian closed. So reduce to X = yθ.
     - There yθ × N[n] = N(θ × [n]) by the nerve preserving products. θ × [n] is a gaunt strict oriented category, and its nerve is local (as for representables, B.3 (H1)). The ∞-categorical product θ × [n] is the strict one, because the inclusion of gaunt strict categories preserves limits.
     - For general J, NJ = p*(N_Δ J) is the homotopy colimit of the N[n] over its simplices. p* preserves colimits. In 𝒱, J is the colimit of its simplices, because (∞,1)-Cat → (∞,ω)-Cat has a right adjoint (the maximal (∞,1)-sub-object) and so preserves colimits.
     - The pushout-product step is two-out-of-three with left properness.
     - **I agree with the lemma.** Its input is cartesian closedness of 𝒱, at the level of H2(b).
2. **Present the marked gluing** (check §2). C5⁺ and (CYL-ind) use the gluing in C over the marked presentation E_D, restricted to triples with s right (Part I–II; §§40.1, 46.3), not §23's. So in steps 1–5, read C for 𝒱, E_D for 𝓕̂, and E_D(⊤, –) for G. Then let Y_Gl^r ⊂ Y_Gl be the simplices all of whose vertices are right triples. The inclusion is a fibration: "right" is invariant under equivalence, and every object of B is equivalent, after localisation, to one of A, for a trivial cofibration A → B. So Y_Gl^r is fibrant, it presents the right triples, and Y_Gl^r → Y_{E_D} is a fibration. §47 is to be read over this gluing, with the marked rows of §40.3 and closure of right maps from Part II. "Review the Rocq port" is checking §47 in that form.
3. **Cube diagrams strictly over the syntax: Lemma B, in place of Lemma 2.1** (check §3). Put Y_J := Y^{NJ}. This is a strict functor □^op → 𝓜_or. It is Reedy fibrant, it presents J ↦ 𝒱^{(J)}, and for a fibration π the map π_• is a Reedy fibration.
   - *My second reading of Lemma B.*
     - The matching object at J is the limit over proper end faces. Faces of a power of spans meet in a face or not at all, so this limit is Y^{∂J}, with ∂J the union of the face nerves.
     - The relative matching map is a fibration by Lemma A's consequence at K = ∂J.
     - Y^{NJ} presents 𝒱^{(J)} by Lemma A and adjunction.
     - Powers preserve pullbacks, so (Y_Gl)_J is literally the comma of the diagram objects, which is §47's Gl^J ≃ 𝒱^J ↓ G^J, and the same holds for right triples.
     - **I agree.** One addition: for the 𝔼 factors of `theorem-r-proof.md` rev. 3, the faces of 𝔼 are its two objects, and N𝔼 is locally a point, so the same matching computation applies. Fillers and packages are then chosen over the syntax by the relative form of Lemma S, along the Reedy fibration π_•, with Lemma 2.3 as stated for a fibration.
   - *[2026-12-28: this is for one input. For lists of inputs and cells in every gap there is no literal power; `multimap-presentation.md` §7 uses a Reedy replacement relative to the syntax (Theorems 6 and 7 there, read).]*
4. **Size: one universe** (check §4). The full 𝒱 of U-small objects, with H7 only. §49.2 becomes a remark.
5. **Strict lifts.** Lifting along Y_Gl → Y_𝒱 × Y_𝓕 makes both projections strict at once. The structure on Y_𝓕 is fixed first, so the unit is not disturbed.

## 49. §26.3 step 1: an injective strict unit, and the small-set form of §48 [in-house, 2026-12-22, argument level, unchecked]

> **Checked 2026-12-22 (`reviews/kernel-soundness-48-check-2026-12-22.md` §§4, 6): §49.1 fails as written; §49.2 holds after corrections.** In §49.1 the proviso is false: B.3 interprets a head by a chosen cell, which need not be a lift of its own. Also, the maps i_h are not anodyne (for the unary composite, i_h goes from one arrow to two parallel arrows), so Y does not present 𝓕̂. A repair is given there, but injectivity is not needed: use §27's strict pullback M. In §49.2 the closure is small and initial models stay initial. The stages must also range over the maps and cells that the formers take, include the values at every cube shape, and leave out the slices 𝒱/GM. One universe also suffices with the full 𝒱.

### 49.1 u : 𝓕 → S_L(Y_𝓕) injective on cells — withdrawn

*Withdrawn after the check (`reviews/kernel-soundness-48-check-2026-12-22.md` §§5–6).* The argument failed in three places:
- its proviso is false: B.3 interprets a head by evaluating a chosen cell R_L(h) of the free algebra, not by a lift against an i_h;
- the maps i_h are not anodyne: for the unary composite, i_h adds a second arrow parallel to f, which changes the homotopy type;
- ℜC is not defined in presheaves when a neutral cell's boundary is a composite.

**Not needed.** §27 already replaced the injective unit by the strict pullback M := 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl), which carries the syntactic inputs as data and needs only that the unit and S_L(π) are strict. M was read twice (§28 item 1), and it works for any strict unit, E_D's included. The main line uses M. A repaired injective unit (cylinder generators j_h recording Sp Γ, built up by dimension) is in the check's §6.2. It is a remark, unchecked, and nothing uses it.

### 49.2 The small-set form of §48 (no second universe)

§48 step 1 offered two ways to present 𝒱. This takes the one with a small set of objects.

- *The set.* Let 𝒪₀ be the objects G(A), for A a closed syntactic object, together with ⊤ and the shapes ⟦Dⁿ⟧ and R_L(Γ). Let 𝒪_{n+1} add, for each finite tuple of objects of 𝒪_n and each former kind, one chosen output in 𝒱. The former kinds are: finite limits and colimits; cotensors and tensors by finite shapes; ⊗ and residuals; INIT at each of the countably many admitted signatures with parameters in 𝒪_n, including the slice initial algebras of §34.7; FULL and SUB; DESC glue; and the slices 𝒱/GM used in §34.7. Put 𝒪 := ⋃_n 𝒪_n, closed under equivalence.
  - 𝒪 is essentially small. Each stage adds at most |𝒪_n|^{<ω} · ℵ₀ objects up to equivalence. The syntax is countable.
- *The sub-object.* 𝒱_𝒪 is the full sub-(∞,ω)-category of 𝒱 on 𝒪. It is small, because 𝒱's homs are small, so it is presented by a fibrant object Y_𝒱 of 𝓜_or in the universe of H7.
- *Universal properties are unchanged.* Every former output above is computed in 𝒱 and lies in 𝒪. Its universal property in 𝒱 restricts to the full sub-object 𝒱_𝒪. Conversely, every object that a package or a soundness argument quantifies over lies in 𝒪:
  - models σ in H5;
  - displayed carriers in §34.7, which are pullbacks and slices of 𝒪-objects;
  - the J-diagrams of §47, whose vertices are in 𝒪.

  So H3 and H5 hold in 𝒱_𝒪 exactly as in 𝒱. Existence uses 𝒱: Adámek–Rosický is applied in 𝒱 or its slice, and the result is in 𝒪 by closure.
- *What changes in §48.* Step 1 uses 𝒱_𝒪, and H7′ is not needed. Steps 2–5 are unchanged. G lands in 𝒪₀ ⊂ 𝒪.
- *What it costs.* The model is no longer "all of 𝒱". It is the closure of the syntax's image. For soundness, canonicity and conservativity, this is enough: every statement concerns interpretations of syntax, or objects reached from them by formers.

*Corrections after the check (§4), if this form is kept.* Each stage adds an output for each finite tuple of *parameters* (maps, cell parameters, bodies), not only of objects. The closure is still U-small, because homs are U-small and Full/Sub objects are choices of components or cells. "The slices 𝒱/GM" are struck: a slice is not an object of 𝒱. What is added is the initial algebras found in them. The closure must also contain the vertex values of the formers at every cube shape J, the middle objects of the (left, right) factorisation, and the test shapes: globes, their Gray products, and U ⊗ 𝔻_n.

**Main line: one universe, the full 𝒱** (check §4). 𝒱 (or C) is the category of U-small objects. Y_𝒱 is a presheaf in the ordinary sense, and 𝓜_or is a model category with a proper class of objects, as usual. Nothing forms a set of all its objects. So H7 suffices, and neither H7′ nor this small-set form is needed. The form is kept as a remark.

**Status.** §49.1 withdrawn (M is used). §49.2 is a remark, corrected. Checked: `reviews/kernel-soundness-48-check-2026-12-22.md`. Ledger E11.

## 50. The target kernel K_A (no SUB): soundness, canonicity and conservativity, addition by addition [in-house, 2026-12-22, argument level; checked, F1–F6 applied 2026-12-22]

> **Checked 2026-12-22 (`reviews/kernel-soundness-50-check-2026-12-22.md`): the additions are sound and glue, (EQ-pt) included, with repairs F1–F6 to apply.** F1: row 48 must stay for `ps` by inv(e) and for the criterion that rows 49 and 50 cite. F2: V_d as a *target* needs its own row in place of row 23; the check supplies it. F3: "no new term head" does not give conservativity; over CaTT it follows from canonicity (§40.1), and over the kernel without (EQ-pt) it is not claimed. F4: (EQ-pt) does bind a variable. F5: some lines are behind the spec on main. F6: rows 17 and 18 rest on proofs that name SUB; the replacements are listed there.

K_A is `groupoid-core.md` §1.30, with its spec text on main (PR 2294, merged). Relative to the kernel of §40.3 it removes SUB and (FULL-mark) at maps, and it adds or changes the items below. For each, the table says what interprets it:
- *Sound:* in C (the kernel without tower sources, §46.2) and in the coinductive model D;
- *Canonicity:* in the marked gluing over C, restricted to right triples (§§40, 46.3, 48.1);
- *Theorem R:* whether the item affects bodies of BREP, and through (Core_J), (CYL-ind).

*Conservativity (F3 of the check).* The last column of the table records only whether an item adds a term head. That does not by itself give conservativity: (EQ-pt) makes new maps `inv`, and (DES) then gives inverses that may not have existed before, so an item can add inhabitants without a new head. *(Since 2026-12-23 (EQ-pt) is a lemma of the other rules, so this concern no longer separates two kernels: the kernel with and without it derive the same judgments.)* What holds is **conservativity over CaTT at pasting contexts**: every closed cell of ⟦Θ⟧ between CaTT terms is joined to a CaTT term. That is C5⁺ (§40.1), from the canonicity column alone, with opaque definitions unfolded by the second corollary of §40.1. Conservativity over the kernel without (EQ-pt) is now the same statement, because (EQ-pt) is derivable. Not claimed: conservativity of the surface T_≈ (`conservativity-reduction.md` §11), a separate theorem with its own open steps.

*C.* "In C" below means C models the kernel without the tower sources (§46.2). The restricted reading "for tower-free evidence" is not closed under substitution, and is used below only as shorthand for that.

| Addition | Sound (C, D) | Canonicity (Gl) | Theorem R / (Core_J) | Conservativity |
|---|---|---|---|---|
| **(EQ-pt)** | *a lemma since 2026-12-23* (`conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`): sound by the rules it uses; in C for the kernel without tower sources | derived, so glued by the rows of the rules it uses (row 53) | derived; the rules it uses have their Theorem R cases (§52, `theorem-r-proof.md`) | evidence head only; no term head |
| **(INV-pt) from (EQ-pt)** (replaces only row 48's clause at maps; row 48 stays for `ps` by inv(e) and for Theorem 2.2′'s criterion, F1) | derived | derived (from a lemma) | — | none |
| **V_d(C) := Full([⟦Dᵈ⟧, C]; θ. (λ ∘ θ) inv)** and `linv_p` as the datum s_d, ε_d | FULL at the replete mark `inv` on a constructed body: row 33 (A §4) | row 33. The test (λ ∘ θ) inv is a mark of a term at the point variable, so its displayed reading is the displayed `inv`, replete. Transfer (d) for `linv_p` is transport of the data terms, since V_d is functorial and FULL is invariant | FULL bodies: row 10's status ((E_FULL) in 𝒱^J), as `theorem-r-proof.md` §8 says | data terms and FULL. Lemma V's derivation uses no SUB |
| **V_d(T) as a target of INIT and BREP** (new row 23 of §40.3, replacing the Sub target, F2) | a full sub-object of a lax cotensor on a replete test | `reviews/kernel-soundness-50-check-2026-12-22.md` §2: V_d(T)′(U) := the full sub-object of [Dᵈ, T′(U)] ×_{G[Dᵈ,TM]} G(V_d(TM)) on points with invertible d-cell. Right over G(V_d(TM)); conical limits in the slice preserved (not lax ones); covariant; commutes with change of algebra; marked entries by (FULL-inv); computed at vertices since the test is `inv`; relative source a limit with fixed last factor. **Second reading (this thread, 2026-12-22): agree.** Items 2–7 are as stated. Item 1 needs one remark: rightness also asks for lifts of equivalences on objects, and these stay inside the full sub-object because the test (an invertible d-cell) is replete, so a point equivalent to a passing point passes. Item 6 uses that transitions are strong maps, so they preserve `inv`; for a non-replete or non-`inv` test (e.g. `ps`) it fails, as the check says | P8 (FULL), at vertices | none |
| **`grpd_k` as the cotensor datum** s_C : C_kC → C_{k−1}C, ε_C : d_C s_C ⇒ 1 inv | the datum exists iff C ∈ Cat_{k−1}, and its space is contractible (spec §3.9). The terms are limits (lax cotensors) | the data are terms, so they are glued as terms. The glued ε_C is `inv` in Gl, so the displayed C is in Cat_{k−1}. Transfer (d): transport of a section along the induced equivalence of cotensors, which is functorial in C on equivalences. This replaces Lemma Tr's SUB-form | data terms; contractible, so (Core_J) clause (b) | data terms only |
| **(OBJ-k)**; (OBJ-gap) at the last gap, for inputs on the left, for free shapes ⟦Θ⟧ on the right, and at k ≤ 2 (spec §3.3) | admissible from the datum: θ ≅ u_C ∘ (θ̂ ⊗ 1) and u_C `inv` (Lemma U), then (INV-fac) and (S-conj) | derived | — | none |
| **(OBJ-gap)**, k ≥ 3: *now derived* (`reviews/globe-test-gt-check-2026-12-22.md` §§2–3, second reading `reviews/gt-prime-second-reading`), so this row is kept only as history; the derived rule has the rows of the rules it uses | Cat_{k−1} is an exponential ideal for both Gray homs (F4_C, `marks-soundness.md` §12.4; Campion Cor. 3.15). In C, if ε_C is `inv` by a tower, C need not be in Cat_{k−1}, so this is row (II) of §46.2 | the glued C has a displayed datum whose ε_C is an equivalence in Gl. So the displayed C is in Cat_{k−1}, and the displayed cell is `inv` by F4_C. The syntactic side is the rule, and the glued cell is `inv` The displayed tensor is the right reflection of S_X ⊗ S_{X′} over G(X ⊗ X′), and right objects are closed under [Dʲ, –], so maps out of it into S_C are maps out of S_X ⊗ Dʲ ⊗ S_{X′}; then F4_C (check §4). | a mark clause | none |
| **(GRPD-intro)** at full parameter | a substitution X := C_kC, α := u_C, then Lemma U: derived | derived | — | none |
| **(GRPD-intro) in (GLB) form**, at every k: *now derived* (same check and second reading), kept only as history | `grpd-locality.md` §9.3′: invertibility at globes U ⊗ 𝔻_n detects Cat_{k−1} | as row 49 for (MIX-intro): the glued premise at glued globes gives the displayed C invertibility at globes, so the displayed C is in Cat_{k−1} by locality, and the displayed κ_C is an equivalence. The datum s_C := r_C is a term | the conclusion is a datum, unique up to contractible choice: (b) | data terms |
| **Core(Y) := Core_def**, an opaque limit term, with the derived (CORE-uni), (CORE-cons), (CORE-η), (CORE-tail), (CORE-grpd) | derivations, sound with the rules they use: limits, (×-out), marked evaluation, `conj`, the target clause, DESC₀, DESC₁, (FIB-tr). In C for tower-free evidence (spec §6.9), because `conj` and (MIX-intro) are in row (II) | derivations, so they are glued by the rows of the rules they use. Core_def is opaque, interpreted as its body, and C5⁺ is stated for unfolded terms | Core is not lax-functorial, but Theorem R needs only strong maps and cores. Its body is a limit term, so its package is P2 (limits) | an opaque definition, unfolded (C3) |
| **T_k, k ≥ 2** (when exported) | from (EQ-pt); the lifting rule for each body is proved in `k-core-theorem.md`, checked with fixes K1–K3 | as for its body | INIT and coequalisers, packages P2 and P4 | opaque definitions |
| **INIT sorts marked `grpd_k`, every k** (on an unbased sort, or one whose base is `grpd_k`: the entries s_X : C_kX → C_{k−1}X and ε_X; on a based sort the mark is relative, row 25) | INIT row 11 with the corrected hypotheses: the datum is a limit-target operation | §34.7 slice formulation, with the limit target relatively good (§34.10) | P4 | none new |
| **(CYL-ind)**, ind(A; d; δ′, c, q), a term head of K_A | in D, and in C for tower-free evidence: c with its inverse data is a path (H6b), and ind is transport along it, P10 of `theorem-r-proof.md` with the E_δ repair (PR 2344 §1.3). Tower evidence in C is row (II) of §46.2 | §46.3, on Theorem R in Gl^J in the relative form of §47.1 item 4. It uses a comparison at every user scheme (R2) and no gap mark or bare object atom on δ′, c, q in A | package P10: the path in E_δ from (δ, 1, refl) to (δ′, c, q), prescribed constant at the centre. (Core_J) from the 𝔼 factors (`theorem-r-proof.md` §7). §46.3 step 4 shows ind(d) is the transport at a point, and step 5 is the case under a binder | a term head: canonicity in Gl gives conservativity as for BREP; the §39.6 grammar condition keeps `inst` out of its evidence |
| **(GRPD-intro-rel)**, relative `grpd_k` of a map p : S → T (spec §3.9, E27) | a substitution into the relative reading of `grpd-locality.md` §9.3, through the collapse q′ : Dʲ ⊗ Dᵏ → Dʲ⁺ᵏ and Theorem 2.2′ of `invertibility-markings.md`. In C for tower-free evidence of its premise | row 50, which covers it (F1) | a mark clause | none |
| **Entailments** grpd_k ⇒ grpd_{k′}, grpd_1 ⇒ linv_p, linv_p ⇒ linv_{p′} | (GRPD-intro) with (OBJ-k); FULL-uni at 1 into V_d with (OBJ-1); forgetting entries: all derived | derived | — | none |
| **(O-colim), (O-init-g)** at every k, lemmas without SUB-uni | two routes on main (spec §9.1): (O-colim) over a finite Γ by the closure theorem of `k-test-closure.md` at h := 1 (GRPD-intro's premise; sketch); (O-colim) over an object I, and (O-init-g), by T_k's lifting rule, with T_1 = Core at k = 1. Both are derivations, so sound, glued and conservative by the rules they use | derived | — | none |

**The SUB cases are dropped.** These rows and cases concern a former that K_A does not have:
- row 34;
- row 6's "SUB's β̄ and ē";
- row 23 (X under Sub(F; π) in a target) is **replaced**, not dropped, by the V_d target row above, and row 26 cites it (F2);
- the SUB routes in rows 25, 26 and 46, which are now via the datum, V_d and Core_def;
- row 18's proof (`rule-replacements.md` Part B): in B.2 step 1 a point of W factors through Core(W) by (CORE-uni), since every cell of 𝒦(X, ⊤) is `inv`; in B.3 step 5, SUB-uni at 1_C with a tail is (GRPD-intro) at k = n + 1, with the cell clause just proved as premise; (INV-pt) in B.2–B.3 now comes from (EQ-pt) (F6);
- row 17's proof (`truncation-of-initial-models.md` §2(d)): `linv_p` by Lemma V (checked for unbased sorts), and `grpd_k` by (O-init-g) on its new route. That file's introduction and rule table still name SUB (F6; flagged to its owner);
- row 49's SUB-uni tail premise (only (MIX-intro) and (GRPD-intro) keep (GLB));
- row 48's clause at maps only, replaced by (INV-pt) from (EQ-pt); row 48 stays for `ps` by inv(e) and the Theorem 2.2′ criterion (F1), and so does the (INV⇒PS) line of §46.2 row (II);
- in §46.2, the (SUB-uni), (SUB-cons) and SUB cases of (LIFT-inv) and (LAM-inv);
- in Theorem R, the (E_SUB) half of input (c) and the SUB package of P8.

They stay in the text for the old kernel and are marked "not in K_A" there.

**Verdict.** Every addition is interpreted by an existing row, a derivation, or a new row written here, which are row 53, the (OBJ-gap) and (GLB)-(GRPD-intro) rows, and the (CYL-ind) row above. So soundness (C without tower sources; D), canonicity (Gl) and conservativity hold for K_A at the status of their parts:
- row 33 and (E_FULL) for FULL bodies;
- Theorem R rev. 3 with T5 by §§47–48;
- (O-colim) and (O-init-g) as derivations by the two routes of spec §9.1 (closure theorem for finite Γ, a sketch; T_k's lifting rule otherwise);
- the V_d target row, new, with its second reading in the row (agree).

*Aligned with the spec on main, 2026-12-22* (PR 2294 merged): (GRPD-intro-rel) and the entailments are added above, and the (OBJ-gap) cases admissible from the datum are listed as in spec §3.3. Check owner: "Verify the repaired inner interchange proof".

Nothing in K_A needs a row that the old kernel lacked, except the ones above.

**Open.** The second reading of the (OBJ-gap) and (GLB)-(GRPD-intro) derivations (owner "Derive groupoid marks from the core"); if GT′ passes, both rows go. The spec's "tower-free evidence" phrase (owner "Get the groupoid core by comprehension"). §40's pin to kernel sheet 1a00ee49 should move, with a reading of the whole sheet against the table (this thread).

## 51. Theorem K for the kernel on main (G5 of `kernel-coverage.md`) [in-house, 2026-12-22, argument level; checked with fixes K1–K3, applied (`reviews/kernel-soundness-51-52-check-2026-12-22.md`, PR 2421)]

This replaces §1's table and §17's hypotheses as the statement of record. The kernel is the one on main after PR 2377: `spec/kernel-summary.md`, without SUB (K_A, §50). Where each rule is proved is the table of `kernel-coverage.md` §1, which this section uses as its index and does not repeat.

**Theorem K.** Let 𝒦 be the kernel on main.
1. **(K-D) Soundness in D.** Every derivable judgment of 𝒦 holds in the coinductive model D: terms are interpreted, `inv` cells are equivalences, scheme evidence is a point of the scheme's greatest fixed point, and the computation and uniqueness cells are the ones the rules name.
2. **(K-C) Soundness in C.** Every derivable judgment of 𝒦⁻, the kernel without the tower sources (§46.2: INV-clock, cyclic certificates and fixE for `inv`, entailments into Inv), holds in Loubaton's C. Rules that read `inv` premises (row (II) of §46.2) are sound in C for 𝒦⁻, not for tower evidence.
3. **(K-Gl) Canonicity, C5⁺** (wording K1 of `reviews/kernel-soundness-51-52-check-2026-12-22.md`). The marked gluing Gl over C, restricted to right triples, models 𝒦 without opaque definitions. Hence C5⁺ (§40.1): let Θ be a pasting context, k ≥ 0, and w, w′ parallel CaTT terms over Θ of dimension k − 1 (no ends at k = 0). Every closed derivable k-cell a : e_Θ w → e_Θ w′ is joined to e_Θ v by a cell in D, with fixed ends, for some CaTT term v : w → w′.
4. **(K-cons) Conservativity over CaTT at pasting contexts** (K1). e_Θ : F(Θ) → N⟦Θ⟧ is an ω-weak equivalence. It is surjective at fixed ends by 3, and injective by C5-full (§15), which uses (K-D) and not the gluing. If a uses opaque definitions, the statement holds for its unfolding |a|, and it is false for a itself. Since (EQ-pt) is a lemma (2026-12-23), 𝒦 and 𝒦 without (EQ-pt) derive the same judgments, so nothing further is excluded on that account. Not claimed: conservativity for the surface T_≈ (`conservativity-reduction.md` §11).

**Proof plan.** By induction on derivations, one case per rule, in each of D, C and Gl. Binders are interpreted at every diagram shape J of the cube category □ with 𝔼 factors, by Theorem R (`theorem-r-proof.md` rev. 4, PR 2355) in D and C and its relative form in Gl (§47.1). The cases are:

| Part | Where the cases are |
|---|---|
| Core syntax, (coh), opaque definitions, bases (ch. 1, 2, 4) | S-rows 1–3, 16; rows 1–3, 20; P1, P2 |
| Marks and evidence (ch. 3), schemes, certificates, (S-∀), (S-coh₁), (CYL-ind), ≈, (PROP), `grpd_k` datum, (GLB), (GRPD-intro-rel) | `marks-soundness.md` Theorem M; `mark-schemes.md` Theorems 9.5, 9.5′; §§39.4, 39.6, 46, 50; rows 4–16, 43, 48–50, 53, 54; P1, P10 and "property" (§52) |
| Limits, FULL, V_d, Core_def, T_k (ch. 6–7) | S-row 9; rows 23, 28, 33, 45, 51; P2, P3, P8; derivations (§50) |
| Closed structure (ch. 8) | S-rows 14, 15; rows 32, 40–43; §52 for Theorem R |
| Ordinary mathematics (ch. 9): positive contexts, BREP, INIT, DESC at both variances, (LOC-fib), (FIB-tr), truncation lemmas | S-rows 8, 11–13, 19–23; rows 17–19, 21–31, 35–39, 44–47, 52; P4–P7, P9 |

**Assumptions** (each is a ledger item with an owner; none is a known unsoundness):
- *A1 and A2 are discharged* (E31). The cell match is argued in `desc-cell-match.md` and checked; (E_FULL) in C and in 𝒱^J is `kernel-coverage.md` §5, checked (`reviews/e-full-c-diagrams-check-2026-12-22.md`), with R1 at user schemes and with its citation P1 settled under A9 below. The cell match still rests on the vertical cotensor lemma of the lax-straightening answer (round 1, Response 2), as `desc-cell-match.md` says.
- **A3, the formation condition (SCH)** (G8): Theorem 9.5′ items 3′ and 6′ are read and right (`reviews/mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`, PR 2409) under (SCH) of `archive/scheme-declarations.md` (PR 2437): a name of the declaration block, inline schemes included, occurs only as an ∃-clause mark or as the scheme a ∀-clause concludes, and never in Π, in a clause type, in s, or inside a former there. `cocart` is a two-stage declaration (§45). So A3 is that syntactic condition, checked by the kernel. **(S-coh₁)** carries its own condition (COH₁): P and every scheme its clauses name have no ∀-clause with parameters. Without it, P(t : u → v) := ∀ (w), (z : v → w). z Inv would make every z invertible.
- **A4, the k-core inputs** (G10): `k-core-inputs.md` and the K1–K3 repairs of `k-core-theorem.md`, on which T_k, (O-colim) over an object, and (O-init-g) rest.
- **A5, Theorem R in its relative form in Gl** (§47.1), resting on Gr_n and P10a/P10b (rev. 4, second-read in PR 2355) and on A2 for FULL.

**Further assumptions (K2).**
- **A6, the base of the gluing:** (G-a)–(G-c) of §40.1, checked, used in every row of (K-Gl) and, through (G-a), in C5-full.
- **A7, the hypotheses of Theorem R:** H1–H7 of `theorem-r-proof.md` §0, one Grothendieck universe in the metatheory included. Theorem R is used in D and C as well as in Gl.
- **A8, cited theorems:** descent (Gepner–Heine arXiv:2608.02592; Loubaton), with §22's transfer to D; Campion's cube density for (C1′).
- **A9, the Θ-space citation (S53), settled without it.** (MIX-intro) and (GRPD-intro) in C use only F1⁻ of `marks-soundness.md` §2 (PR 2426). (E_FULL) in C does not need a Θ-space presentation of C either. Loubaton defines (∞,ω)-cat as the limit of (∞,0)-cat ← (∞,1)-cat ← … along the intelligent truncations τ_n (arXiv:2307.11931, introduction and Chapter 4), which keep the objects and replace the top homs by their cores. For a replete set S of objects of L, the full sub-(∞,n)-categories (τ_n L)_S exist at each finite n (complete Segal Θ_n-spaces, Rezk; Bergner–Rezk), and τ_n((τ_{n+1}L)_S) = (τ_n L)_S, because τ_n acts on the homs between objects of S and fixes the objects. So L_S := the compatible family is an object of the limit, with the full sub-object's universal property levelwise. This gives (E_FULL) in C from the finite-n presentations alone, so P1 of the (E_FULL) check is discharged. *Argued here, unread.*
- **A10, the formation condition (SCH)** (spec §3.9, `archive/scheme-declarations.md`), which contains S1. Without it a context with a variable marked by such a scheme has no interpretation, so (K-D), (K-C) and (K-Gl) all use it. It is checked by the kernel.

A2 is now checked (`reviews/e-full-c-diagrams-check-2026-12-22.md`), relative to A9, with R1 of the §§51–52 check at user schemes. A4 is read: correct with small fixes F1–F5 (`reviews/k-core-inputs-check-2026-12-22.md`).

*Soundness places for D and C that are not rows of §40.3* (§40.3 is about the gluing): FULL (`marks-soundness.md` §10 with `kernel-coverage.md` §5); (FIB-tr) (§43); (G-abs) (§44); Fib(X) as a finite context (§45); v = − (`kernel-duality.md`); (LAM-inv) and (BREP-mark) (S-row 17); (SLOT-coh) (`slot-coherence.md` §4).

*(K3.)* What else is unread is in the *Read* column of `kernel-coverage.md` §1 and in G11 (`reviews/g11-small-steps-reading-2026-12-22.md`). Nothing is machine-checked as an assembly.

**What this does not claim.** Soundness of tower evidence in C (it fails, §46.1). Conservativity of T_≈. ((EQ-pt) is a lemma since 2026-12-23, `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`, so the kernels with and without it coincide.)

**Open.** An independent reading of this assembly against `kernel-coverage.md` and the kernel sheet. §40's pin to kernel sheet 1a00ee49 is moved here: §51 is read against the sheet on main after PR 2377.

## 52. Theorem R cases for chapter 8, (MIX-intro), and FULL at a certified user scheme: the gluing side (G3 of `kernel-coverage.md`) [in-house, 2026-12-22, argument level, unchecked]

`theorem-r-proof.md` has no package for these. Here are the cases in Gl^J, over the relative form of §47.1. The syntactic side (the span translation of each) is taken by "Review the conservativity reduction proof". The reasons are of three kinds: formers computed vertexwise (§47.1 item 1), contractible packages (P1, P2), and properties (conclusions that are marks holding at every shape, which need no package).

1. **Multimap judgment, slot action, planar substitution.** A multimap (X₁, …, Xₙ ▸ Z) at shape J is a map out of the left-bracketed Gray tensor ⊗X (row 14, `chapter8-brep.md` §3.6). ⊗ is computed vertexwise in J-diagrams, and in Gl its displayed part is the right factor of S_{X₁} ⊗ … ⊗ S_{Xₙ} → G(⊗X) (§47.1 item 2). The right reflection is unique up to contractible choice, so it is a P2-type package at each vertex, assembled over J by Lemma S. Planar substitution f ∘ ⟪L, g, R⟫ and the slot action are composites with ⊗ of maps, so they are functorial in the diagram and need no package of their own. (E) and (I) hold for them because composition and ⊗ are functorial on strong maps.
2. **I, \ and /.** I is the unit, vertexwise. The residuals are not vertexwise: at j they are finite ends over j/J (`theorem-r-proof.md` Lemma 1.2), with the displayed forms of A §2 (§47.1 items 1–2). Right maps are closed under those ends. Their universal property is a P2-type package (universal objects) with values the end.
3. **(SLOT-coh), (SLOT-coh⊗).** *(Replaced 2026-12-23: `reviews/slot-coh-package-second-reading-2026-12-23.md` §§2–4 with `reviews/slot-coh-package-third-reading-2026-12-23.md`.)* The space of fillers in 𝒱 is not contractible (`slot-coherence.md` §2.6). The filler is unique in the pair P_Π that Π presents (§41.1). The package is in `theorem-r-proof.md` §4.11: E_A is one cell complex of Π's entries and the recorded solutions of all subterms of the type, E_A ≃ P_Π, and the head is an extension along a trivial cofibration E_A → R_A. The data are functions of the values of Π's entries, so (S) is strict. `inv` entries of Π use H6b. **In Gl** the target is not presentable, so this item keeps the relative form of §47.1. The relative form for the new package is §57.
4. **(A1), (C1′), (a′).** Mark rules: their conclusions are `inv` or `ps` marks on cells built from ⊗ and the slot action, holding pointwise. In Gl they hold by row 42 at each vertex, and a mark on a J-diagram holds iff it holds at the vertices (marks are invariant along 𝔼 and pointwise along transitions). So they are properties.
5. **Gap marks: declared, target, source, closure, cells; their evidence intro, conj, cut.** The marks are properties, as in item 4, by row 43 at each vertex. The evidence forms are natural sections at every shape, as for the other evidence forms (`theorem-r-proof.md` §4.10, first row): intro is a term and cut is a term. *(Corrected, R3.)* t mix(P|Q) is interderivable with "□_t `inv`" (Lemma M of `object-mark-certificates.md`), and conj(θ; e_θ; m) is (S-conj) along the square of θ, so conj is P10 at the evidence of □_t, where nothing is excluded.
6. **(MIX-intro)** *((EQ-pt) is a lemma since 2026-12-23, so it needs no case here: its derivation uses rules that have one. The (EQ-pt) text below is kept as history.)* (MIX-intro) concludes a mark, so it is a property, and has a premise at a generic point (or generic restricted parameter, (GLB)). In Gl^J the premise is read at the span translation of the generic point at shape J (§47.1 item 4), not at closed points. For (EQ-pt), at a vertex k the points of W(k) are the maps from ⊤ over k/J, and k/J is again a product of allowed factors, so the premises restrict to k/J and vertices detect equivalences (`reviews/kernel-soundness-50-check-2026-12-22.md` §1). For (MIX-intro), the glued premise at glued globes (row 49) is read vertexwise in the same way. The evidence head eqpt(v; e₁; w. (j, e, e₂)) binds w; it is a natural section, as in item 5.
7. **FULL at a certified user scheme P.** *(Corrected, R1 of the §§51–52 check.)* A vertexwise test is wrong for user schemes: `cocart` is certified, and over Λ with X constant at [1], E(r) = E(e⁻) = [1], E(e⁺) = [1] × [1], p the identity and the first projection, and the transition r → e⁺ the diagonal, p is cocartesian at every vertex but has no `cocart` evidence in 𝒱^Λ, since the vertex lifts do not commute with the transition. The test is therefore:
   - S_j := the points x of L(j) such that c, at the extension of x to j/J, has P-evidence **in 𝒱^{j/J}**.
   - *A proposition:* that evidence is contractible when inhabited, since the certificate's recipe is a term with a value over j/J (row 54).
   - *Replete:* evidence moves along `inv` cylinders over j/J (P10, H6b).
   - *Functorial:* for j → j′, j′/J maps to j/J, evidence restricts, so S_j goes into S_{j′}.
   - *End faces:* for j in an end face U, j/U = j/J, so (E) holds.
   - *(FULL-mark):* every shape J has a vertex j₀ (the apex) with j₀/J = J up to H6a at 𝔼 factors, so a J-point of Full is its value in S_{j₀}, evidence over J, chosen by Lemma S.
   - *(FULL-uni):* evidence at the generic point, substituted at the extension of x to j/J, gives evidence over j/J.
   For `inv`, `ps`, `grpd_k`, `linv_p` and `mix` the two tests agree, since these are detected at vertices. In the gluing, row 33's displayed evidence at a user scheme is read over j/J in the same way. In C: tower-free certificates only (A10's kernel, §46.2). *Second reading (this thread): agree.* The counterexample is right (the lift of 0 → 1 at 0 ∈ E(r) goes to (0,0) → (1,1) under the diagonal, while the lift at (0,0) is (0,0) → (1,0)), and the apex argument for (FULL-mark) uses that the cube shapes are products of Λ and 𝔼, whose apex is initial.

**Status.** Checked (`reviews/kernel-soundness-51-52-check-2026-12-22.md`, PR 2421) with R1–R3 applied above; the repaired items 3 and 7 are new and second-read here. Rests on §47.1, the corrected `kernel-coverage.md` §5 (item 7), and row 54. Open: an independent check; the syntactic side (owner "Review the conservativity reduction proof").

## 53. S92 and S95: the gluing with projection heads, and C with no `inv` towers [in-house, 2026-12-23, argument level; checked with repairs, applied here (`reviews/kernel-soundness-53-54-check-2026-12-23.md`)]

### 53.1 S92: projections at explicit evidence as heads, with a comparison cylinder

*The change* (`reviews/kernel-smuggling-review-2026-12-22.md` §2.1, being written by "Settle the kernel mark judgment"). πᵢ(t; e) is a head at every evidence e, including intro, certificate (fixE), ind and `inst` evidence. Nothing computes. At a proof-relevant scheme Q, a new rule gives a comparison cylinder κ_e from the heads (π₁(t; e), …, π_m(t; e)) to the recipe's clause cells (s₁, …, s_m). It is a cylinder, not a family of single cells, because clause type i depends on clauses before i. At a property scheme there is neither computation nor comparison.

*Claim.* The marked gluing Gl still gives homotopy canonicity, now with an `inv` cylinder from πᵢ(t; e) to its canonical form in place of the syntactic identity. Status: that of §46.3.

1. *κ_e is in D.* Its `inv` evidence is the new rule's, finite and from no tower source. So 𝓛N(κ_e) is an equivalence in the marked realization (Part I), and its displayed component is one by the same argument as §46.3 step 1.
2. *Proof-relevant Q: the choice is made in the evidence* (repair H1 of the check). Let B be the object of pairs (T, κ), with T a Q-tower over t and κ a path from T to the recipe's tower. It is a based path space, so it is contractible on both sides of Gl. The heads with κ_e are a point of 𝓛N(B). Choose a displayed point over it, which is possible in a contractible space of ways. Define ⟦e⟧ to be its tower and ⟦κ_e⟧ its path, and let ⟦πᵢ(t; e)⟧ be the i-th projection of ⟦e⟧, as at an evidence variable. This is §46.3 steps 2–4 with c := the identity cylinder on t and q := κ_e. *An earlier form interpreted the head as the transport along κ_e's displayed part. That was circular, since κ_e starts at the heads, and it did not commute with the substitution of e for an evidence variable.*
   - *What the rule must say (H2).* The evidence carried by πᵢ(t; e) is the recipe's member moved back along κ_e by (S-conj), at every clause mark. Otherwise the projections at depth 2 are not joined to the recipe, and the point of 𝓛N(B) does not exist. The rule (S-proj-cmp) of `archive/s92-projection-rule.md` §3 has these comparisons.
3. *Property schemes: nothing needed.* Q-evidence over one cell is contractible in Gl (row 54; §46.3 step 2, supplied comparisons). So any displayed value of the head is joined to the recipe's by a contractible choice. This covers every property-certified scheme, not only Inv. A3 of `reviews/kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` said this for Inv.
4. *A2 and the tower test (§39.6) survive.* A2 needs the clause cell to be in D. The head is joined to the member by κ_e ∈ D, and A2 already allows "a comparison by an `inv` cell". The head's `inv`, at an Inv-marked clause, is the member's evidence transported along κ_e by row (I) rules.
5. *Under binders.* §46.3 step 5 (R3) applies unchanged, since step 2 here is that step's instance.
6. *Substitution.* πᵢ(t; e)[σ] = πᵢ(t[σ]; e[σ]) and κ_e[σ] = κ_{e[σ]} hold by the grammar. By step 2, ⟦πᵢ(t; e)⟧ is a projection of ⟦e⟧, so the interpretation commutes with substituting e for a variable by definition. The choice of ⟦e⟧ is at §46.3 step 4's status ("choose the universal one").

*If `cocart` is a property* (`property-certificates.md` §4.1, unchecked), step 3 covers every built-in mark, and step 2 is needed only at proof-relevant user schemes.

*What this leaves to the rule side.* Every derivation that used πᵢ(t; intro(s, …)) ≡ s literally now needs κ_e. That includes the syntactic side of Theorem R (`theorem-r-proof.md` §4.11, P10a with supplied q) and every Agda use of `piS` (`rocq-evidence-substitution.md` item 6). "Settle the kernel mark judgment" owns that check. Nothing on the gluing side needs the computation. If the rule side lands, the kernel has no β-rule here, and §0.3 needs no exception.

### 53.2 S95: with `clock` gone and no cyclic `inv`, C models the whole kernel

*The restriction.* (INV-clock) is removed (done 2026-12-23). The certificate format gets **(No Inv templates)** of `inv-certificates-uses.md` §2: no template concludes "s carries Inv", and the member for an `inv`-marked clause is complete evidence `plain e`, never an instance. Entailments into Inv are certificates of that kind, so the condition covers them. It allows complete evidence e that contains finished fixE of other certificates, as long as those certificates meet it too. The rule-side survey is that note, by "Find unbiased rules for the kernel". This section answers its item (c): is the whole kernel then sound in C?

*Claim.* Under it, every `inv` cell of the kernel is a genuine equivalence in C. So 𝒦 = 𝒦⁻, and (K-C) of §51 holds for the whole kernel. Argued.

- *Why.* By induction on derivations: every derivable `t inv` is genuinely invertible in C, and every fibration mark is a tower whose `inv` entries are genuine. By §38.7 the `inv` conclusions that rest on an infinite tower *of inverse data* are (INV-clock), entailment certificates into Inv, and projections onto Inv-marked clause cells of a cyclic certificate. A projection onto such a cell gives the member (or, after S92, a head joined to it by κ_e ∈ D). Under the restriction the member is `plain`, so it was derived earlier. The other `inv` sources are inv-intro (the bi-inverse lemma, §38.7), the row (I) rules (functors send equivalences to equivalences), the rules with no `inv` premise (row (III)), and the Inv entries of a marked variable's tower, which C interprets as its own equivalences (Theorem 9.5).
  - *Not every `inv` has finite evidence.* (tr-lift) and (GLB) conclude `inv` from cells over a parameter object W, one family for each dimension of W. Each of those cells is genuine, and a lax cell between maps out of W is invertible in C when all its components are: reduce to W a globe, where there are finitely many (the check, §3, Lemma, with the atom criterion F4 in C).
- *What goes.* The scope "without the tower sources" goes from (K-C), from §50's C column, and from (S-conj), (CYL-ind), (S-∀-nat), FULL and the row-(II) rules of §46.2, which become sound in C at all evidence. R1 of `s-forall-nat-draft.md` is then automatic. X1 of `reviews/prop-exemption-check-2026-12-22.md` is empty. Spec §3.9's scope sentence for (S-conj) goes. F4's condition on eqpt is moot already, since (EQ-pt) is a lemma. Item (h) and §39.6 stay true but are not needed for Inv.
- *What is lost.* Exactly the `inv` conclusions that hold in D and fail in C. These are the clock pattern (an invertible cell with no finite certificate), and an entailment P ⊑ Inv from a cyclic scheme P of coinductive inverse data, as in §46.1's example. P itself stays usable as a P-mark, and (S-conj) at P stays in row (I). A kernel that is sound in both C and D cannot prove a statement that separates them. By `inv-certificates-uses.md` §3, no kernel derivation uses either. What a user loses is listed in §4 there.
- *What is kept.* Cyclic certificates that conclude a proof-relevant scheme whose Inv-marked members are `plain` at every template. Lemma C of `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A has this shape: it proves preservation of universal cells at every level, and its Inv cells at each level come from φ and from the naturality cells (n), which are finite. The uses of Lemma C in `collage-rule.md` Proposition 5 (e₁) and in r6's C1 inherit it. Whether that preservation certificate has finite `inv` members is item (a) of S95, owned by "Find unbiased rules for the kernel". So are `cocart` and `cart`: their `inv` clauses are finite (§3 of that note).
- *DJ_L at full height (S95 (b)).* This affects the derivation, not soundness in C. As a rule, DJ_L at full height is Gepner–Heine's theorem about genuine categories, so it is sound in C. Only the in-kernel route of `dj-over-l.md` §12.4 is the corecursive (EQ-pt), which is false in C and excluded by the condition. A replacement route is owned by "Find unbiased rules for the kernel".
- *One thing to check.* The claim reads every mark other than Inv in C through Theorem 9.5, as a tower of that model's cells. A row-(II) rule that reads a proof-relevant mark *absolutely*, the way §46.2 reads `ps`, would add that mark to the list. For `ps` and the gap marks this already holds, because their evidence reduces to `inv` evidence. For `cocart` and `cart`, the rules that consume them ((FIB-tr), DESC) need the level-wise universal cells only, and these are genuine level by level under the restriction. That is argued and is the step a check should test.
  - *`dist`:* checked in `reviews/fixed-marks-kernel-check-2026-12-23.md` §4. (tr-lift) turns a `dist` tower into one `inv` filler. Each level holds a genuine equivalence, and globes detect equivalences in C.
  - *`cocart` and `cart`, at (FIB-tr) and DESC* [argument replaced by the check, §2]. A `cocart` tower in C with genuine `inv` entries is a genuine cocartesian fibration, by definition. (CF-1) is an adjunction in C with invertible unit, so it gives equivalences on hom objects, and the lifts are cocartesian (Gepner–Heine arXiv:2607.18418, Def. 3.2.2 and Cor. 3.2.11). (CF-hom) and (CF-wh) repeat this on homs (Prop. 3.2.12). At n = ∞ their Def. 3.2.6 asks for a lift of each k-cell for each finite k, so level k uses k levels of the tower and nothing is concluded at infinity. Their ∞Cat is the limit along the core functors, so this is the inductive notion. (FIB-tr) then reads the fibration through straightening over B ⊗ ⟦D¹⟧ (row 47's citation), and DESC through Gepner–Haugseng and Loubaton descent, with their own `inv` inputs (κ_v, θ, the cocone cells) genuine. `cart` is dual. *The earlier argument was wrong:* it used that the comparison on homs is essentially surjective at every level with genuine witnesses. ℰ → ⊤ has that property too, and is not an equivalence in C.
- *What does not go.* Only the tower scope is dropped. A3, A4 and A7–A10 of §51 stay for C, as do the scan of (CYL-ind) and its comparisons. The check's §4 has the table, rule by rule.
- *Condition.* Spec §3.9 does not state (No Inv templates) yet. Until it does, 𝒦 here is the kernel with that condition. Owner: "Find unbiased rules for the kernel".

## 54. The rules as changed on 2026-12-23: rows brought into line [in-house, 2026-12-23, argument level; checked, one argument replaced (`reviews/kernel-soundness-53-54-check-2026-12-23.md`)]

Sources: PR 2481 ((tr-lift) at every distinguished cell, (tr-cc) derived), PR 2475 (`reviews/proof-versus-spec-conditions-2026-12-23.md`, F1–F10), and PR 2486 (`reviews/detection-rules-check-2026-12-23.md`, T1 and T2).

**Uniform (tr-lift), row 47.**
- *Soundness in C and D.* At χ := λ_c ▹ s the rule is the old one. At another distinguished χ, R_{χ,T′} is R_{λ,–} precomposed with the filler v : tr_c ∘ s ⇒ T, which is an equivalence in the model: its components at points compare two cocartesian lifts of one base cell, and its naturality cells compare two distinguished cells. So R_{χ,T′} is an equivalence, and the fillers are its inverse. This is the reading §43.5 now states.
- *The assumption over ⊤.* At B := ⊤ the rule says that a cell between maps that is `inv` at points and has `inv` naturality is `inv`. In D this is the coinductive characterisation, so it holds. In C it holds because every component and naturality cell is genuinely invertible and globes detect the invertibility of a lax cell: over a globe there are finitely many components (Lemma of the check, §3). The evidence is not finite, since `dist` is a tower over the cells of W, and building the inverse dimension by dimension would not be a proof. Argued. No row (II) entry is added.
- *Gluing and canonicity (T1, T2).* The filler at a distinguished χ is now a term head fill(θ; e; T′, φ) that takes the `dist` evidence e as an argument. Gl interprets it as for every former with an evidence premise: syntactic head, with the displayed inverse of the displayed R_χ. A §1's criterion holds as in §43.5. By T2, e must be complete, with no corecursive instance of a cyclic certificate inside it, as for ind and eqpt. Its canonicity row has e among the data. `dist` is a property, so two choices of e give fillers joined by an `inv` cell, which is §53.1 step 3. By T1, (tr-ps), (tr-nat), (tr-comp) and (tr-map) now conclude `inv` by evidence, which every row already accepts.
- *(tr-cc) is derived.* It has no row of its own. Where §§46.2, 50, 51 and 52 and `eq-pt-independence.md` §7 cite (tr-cc), read the derived statement. The proofs use only its conclusion. In particular the result of `eq-pt-independence.md` §7 is unchanged: in 𝒞_M the derivation breaks at (FIB-tr) along the lax φ, whatever the form of the lifting rule.

**The four restored conditions (F1, F2, F3, F5).** In each case the soundness argument cited in this file already used the condition, so no row changes its argument. What changes is that the rule now says what the row proves.
- *F1, gap marks (source):* row 43 and §52 item 5 read (source) through `vestigial-review.md` Prop. 9.3, at whole blocks. Every use in this file is at a singleton block.
- *F2, (PROP):* row 54 used (PC-mark) and (PC-∀) of `property-certificates.md`. These are now in the rule. §46.3 step 2 (supplied comparisons) and §53.1 step 3 rely on them.
- *F3, certificates without ∀-parameters:* this is (SCH) and (COH₁) as named in §51 A3/A10 (PR 2449), and Theorem 9.5′ item 6′. The rule now has it.
- *F5, (O-init-g):* §50's (O-init-g) row and A4 of §51 rest on `object-marks.md` §7.2, which is for capped sorts that carry `grpd_k`.
- F4, F6–F10 are wording at the level of these rows. F4 (guardedness) is the condition already used in §39.6.

**Theorem K (§51) and the gluing cases (§52) read the present statements.** Their tables cite rows, not the spec's wording. The rows' arguments are those above. So (K-D), (K-C) (now for the whole kernel under §53.2), (K-Gl) and (K-cons) are unchanged in status.

## 55. Two kernels without marks: soundness and canonicity for each [in-house, 2026-12-23, argument level, unchecked]

For "Decide whether the kernel needs marks". The two candidates are (A) an evidence-only kernel, and (B) a kernel in which invertibility is a map out of a walking equivalence.

### 55.1 (A) Evidence only

`t inv` is replaced by Inv evidence: a term e with recipe cells s, s′, l, r and evidence for l and r. Every rule with an `inv` premise takes the evidence. The decided marks get evidence heads: (COH-inv), `can`, `rel`, the gap marks, (SLOT-coh) and (LIFT-inv).

- *Soundness in D and C.* Interpret evidence by its recipe cells. In D every piece of evidence gives an equivalence. In C, finite evidence gives one by the bi-inverse lemma (§38.7), and under (No Inv templates) all evidence is finite (§53.2). The rows are those of today, with "inv" read as "has evidence". This is because today's rows already argue at the evidence. Since §46 every `inv` conclusion in row (II) is checked through the evidence that reaches it. *[Corrected 2026-12-23, after `reviews/kernel-soundness-53-54-check-2026-12-23.md` §3:]* not all `inv` evidence is finite, since (tr-lift) over ⊤ and (GLB) conclude `inv` from infinitely many premises. What holds, and is used, is that every derivable `inv` is genuine in C. For those two rules this is because globes detect invertibility of a lax cell in C (the atom criterion F4, transferred to C in §3 of that review).
- *Canonicity in Gl.* Inv is a property, so Inv evidence over one cell is contractible in Gl (row 54). By §53.1 step 3 a projection or a former that reads evidence needs no comparison: its displayed value is fixed up to contractible choice. The marked presentation of Part I is then the set of cells that have closed evidence. That set is closed under the rules, so it is the same D as now, and item (h) is the case "towers" of §53.2, which no longer arises. Formers whose output depends on the evidence (the FULL lift, fillers, DESC at marked entries, INIT at `inv`-marked entries) are interpreted with the evidence among their data, as fill is (§54, T2). Two choices of evidence give outputs joined by an `inv` cell, again by row 54.
- *What is new.* (i) Every head that takes evidence needs a comparison along change of evidence. Row 54 gives it, but it must be stated as a rule (an ≈ on Inv evidence, as for `dist`). (ii) Conservativity (K-cons) is unchanged, because the unfolding e_Θ already carries evidence. (iii) Nothing in soundness or canonicity gets harder. The cost is on the rule side: every decided mark becomes a head, and the checker builds evidence for it instead of deciding a mark.

**Verdict: soundness and canonicity are no harder than now, and slightly simpler.** The marked gluing's set D becomes "cells with evidence", with no separate judgment to keep in line with the evidence.

### 55.2 (B) Invertibility as a map out of a walking equivalence

A kernel object 𝔼 has an arrow ι : ⟦D¹⟧ → 𝔼. `t inv` means that t extends along ι, by a map ê : 𝔼 → X with an `inv` comparison ê ∘ ι ⇒ t, or by an equality in the strict form. 𝔼's rule says that restriction along ι is fully faithful: maps out of 𝔼 are determined by their restriction. Higher cells use Σᵏ𝔼.

- *What 𝔼 must be in the models.* In D, it is the coinductive walking equivalence. In C, it is the genuine one, the localisation of ⟦D¹⟧ at its arrow. These are different objects in different models, and each satisfies a rule that says only (1) ι, (2) restriction along ι is fully faithful, and (3) 𝔼's own inverse data, with its cells extending along Σι.
- *The danger.* 𝔼 must not be identified with an explicit presentation. The obvious one is colim_n E_n, where E_{n+1} adds inverse data for the top cells of E_n. In C that colimit is ℰ, the walking *coinductive* equivalence, whose arrow is not invertible in C (Lemma T ⇒ fails, §38.7). So a rule "𝔼 is the colimit of the E_n", or a derivation of it, makes the kernel unsound in C. That is the same separation of C and D as (No Inv templates), moved into one object. An INIT or localisation presentation of 𝔼 is safe only if its universal property already mentions invertibility, which is circular.
- *Soundness.* Given (1)–(3), the rules of today with `inv` read as "extends along ι" are sound in C and D. inv-intro becomes the statement that inverse data with extending l and r gives an extension. In C that is the bi-inverse lemma, and in D it is coinduction. The rest is as in (A).
- *Canonicity in Gl.* Gl needs a glued 𝔼 with property (2). The glued 𝔼 is (syntactic 𝔼, C's 𝔼, s). (2) in Gl says that a glued arrow extends along ι exactly when both components do, with a contractible space of extensions. On the syntactic side, the extension is the given ê. On the displayed side it is an extension in C, which exists exactly when the displayed cell is an equivalence. That is §39.6's lemma, now needed for 𝔼 itself, and it is what Part I's marked realization provides: 𝓛N must send syntactic 𝔼 to C's walking equivalence. So (B) moves Part I's marked realization into the realization of one object. This is no simpler, because the realization of a free model with one object whose universal property is stated by fully faithful restriction is the same step as realizing the marked cells. It is also no harder.
- *What it gains.* FULL at the profile `inv` becomes a cotensor: Full(Hom(x, y); p inv) ≃ maps 𝔼 → X over the end points. The k-cores become cotensors with Σ-iterates of 𝔼, so the `grpd_k` datum and row 54 could be stated through cotensors. Canonicity at these formers is the cotensor row.

### 55.3 (C) A second cell type t ≡ u, with no mark judgment [added 2026-12-23]

*Note.* S101's introduction rule takes a left inverse s and a right inverse s′. Saturation follows with s = s′.

*The design.* Beside the directed cells there is a sort a ≡ b of invertible cells at every dimension, with:
- refl;
- cylinder induction as the eliminator, with comp as a cell and no β;
- a coercion |c| : a → b;
- one introduction rule. From t : a → b, s : b → a, λ : t ; s ≡ 1 and ρ : s ; t ≡ 1, it gives c : a ≡ b with d : |c| ≡ t.

"t invertible" means that some c and d : |c| ≡ t exist. Contexts may declare variables c : a ≡ b.

**Soundness in D and C.** Interpret a ≡ b as the core of Hom(a, b): the invertible cells, with |·| the inclusion. Then:
- refl is the identity.
- Cylinder induction is induction on the based path space of the core. That is H6b, which says an invertible cell is a path in the space of cells. It holds in C, which is complete at every level, and in D.
- The introduction rule asks for λ and ρ as ≡-cells, which the model reads as genuine invertible cells. So |c| is invertible in C by the bi-inverse lemma, and in D as well.
- A variable c : a ≡ b is a point of the core, and so a genuine equivalence in C.

There is no tower source. Every closed ≡-term is built from refl, finite introduction data, variables, ind and formers, and nothing concludes ≡ by coinduction. *(Corrected 2026-12-23: "finite" is not the reason in general. If (LIFT) at ≡ over a parameter object, or (GLB), produce ≡-cells from a family over all dimensions, they are genuine in C because globes detect invertibility there (F4 in C, `reviews/kernel-soundness-53-54-check-2026-12-23.md` §3). The conclusion is unchanged.)* So **(C) is sound in C and in D with no side condition.** That is the state that (No Inv templates) reaches for the present kernel.

**Is ≡ in the gluing the space of invertible cells?** Yes, given one condition. The condition is the same as for the present marks, made explicit here.
- The marked gluing is over the marked syntax, so its paths are the marked equivalences and not every equivalence of the unmarked realization. Part I's realization inverts the cells of D, where D := {t | some c, d with d : |c| ≡ t}. The marked core of Gl is then the pairs (syntactic cell in D, displayed equivalence over it).
- **Glued ≡ is that marked core,** with syntactic side the ≡-terms, if D is **saturated**. Saturation means that a cell with two-sided inverse data up to D-cells is in D. This is required, because in a non-saturated marking inv-intro is unsound (§38, item 3, the walking isomorphism). In (C) the introduction rule is exactly saturation, applied to ≡-data. 2-out-of-6 follows from it with composition.
- If D were not saturated, glued ≡ would be smaller than the marked core. Then the based space Σ_b (a ≡ b) would not be the based path space, and cylinder induction in Gl would fail. So the introduction rule is needed, and not only convenient.
- **Cylinder induction in Gl** is §46.3 steps 2–4 with E_δ := Σ_b (a ≡ b):
  - The syntactic side is contractible by cylinder induction itself. This is a derivation in the syntax, so it is not circular (R1 there).
  - The displayed side is a based path space of C's core.
  - The comparison e ≈_c e′ is not needed, because ≡ is the path type and has no evidence of its own to compare.
- **Two terms c, c′ : a ≡ b with the same |c|** *(corrected 2026-12-23, on the reading by "Decide whether the kernel needs marks")*. Contractibility of Σ_b (a ≡ b) does not join them over a fixed b: the joining cell may move b along a loop. They are joined because |·| is an embedding, which uses the introduction rule (`co_lift_full`, `rocq/Design/InvertibleCells.v`, PR 2534). In the models |·| is the inclusion of the core, which is mono, so the rule is sound. In Gl it holds componentwise. S101 keeps c ≡ c′ as its own type, because defining it as |c| ≡ |c′| would make induction on such a cell need a second rule. The models read the two the same way, so this changes no row.

**Contexts that declare variables of type ≡.**
- *Semantically:* the variable is a point of the core, so a ≡ b over (a, b) must be a fibration. It is one in C and D, since the core of the hom is fibred over the end points. In Gl it is a right map, being the marked core over the glued pair.
- *In the realization:* a context (a, b, c : a ≡ b) is the free model on one ≡-variable. Its realization 𝓛N must be the walking equivalence of C. That is what Part I's marked realization already does for a variable marked `inv`. So nothing new is needed. The caution of §55.2 applies as well: no rule may identify this context with a coinductive presentation, and none does.
- *Canonicity at a closed c : a ≡ b:* c is joined to an introduction form. Its inverse and λ, ρ come from cylinder induction on c (motive b ↦ b → a, and so on), and cylinder induction joins c to intro(|c|, …). So canonicity for ≡ is derivable syntactically, and Gl is needed only for the directed formers, as now.

**The questions of `kernel-without-marks.md` §6 (S101), which is this design.**
1. *Is (ind) path induction and (inv) completeness in C and D, so that §46.2's table is empty for `inv`?* Yes. ≡ is read as the core, (ind) as induction on its based path spaces (H6b, true in C and D), and (inv) as saturation and completeness. There is no source of an ≡-cell other than finite data, so no rule of §46.2 meets a tower, and the table has no `inv` rows. It keeps no other rows either, since every row there is about `inv` read absolutely.
2. *Is the gluing row for ≡ the ind case of §46.3, and do the mark-transfer rows at `inv` and `ps` go?* Yes to the first: with E_δ := Σ_b (a ≡ b), and with no comparison q, since ≡ has no evidence of its own. Yes to the second. Transfer (d) of §39.4 at `inv` was needed because a mark is a judgment that the displayed side must reproduce. A variable or term of type ≡ is displayed directly as a point of the marked core. `ps` becomes data, Inv(x ⊗ t) for the generic x, so its row is the row of the former that builds x ⊗ t together with the ≡ row. Item (h) and §39.6 go as well, for `inv`.
3. *Does (LIFT) at ≡ need more than the present (LIFT-inv) row?* No. (LIFT-inv) says that the lift of an `inv` θ is `inv`. At ≡ the statement is that a former's restriction R is an equivalence of homs, so it restricts to an equivalence of cores, and an ≡-cell θ lifts to an ≡-cell. In C, D and Gl this is the same inverse of R restricted to cores. Its glued form is the row of each former (A §1), read on cores. Cores of a pseudo comma are taken componentwise (§46.3 step 1). One point to state: the lift of θ : a ≡ b must have |lift| ≡ the lift of |θ|. That is the uniqueness of lifts at k = 1, which every row already has.

**Two further rows for S101.**
1. *May the side conditions of (coh) and (SLOT-coh) read ind(A; d; b, c) as the value of d?* Yes, with one condition. The side conditions are decided in the free strict model 𝔉(Δ) on a pasting context, whose only invertible cells are identities. So there c is an identity, b is a, and ind(A; d; b, c) is d. For this to be sound in the weak models, the decision in the quotient must agree with a derivation. Take the ≡-entries of Δ one at a time, each with an end b that is a variable of Δ, and contract it by (ind) along Σ_b (a ≡ b): set b := a and c := refl. Over the contracted context the side condition is the strict one, which gives the head there. Its ind-transport back along (b, c) is the head over Δ. **So the reading is sound, and the `inv`-cell form of (SLOT-coh) is derived, for contexts whose ≡-entries can be contracted in this way.** In pasting contexts every entry has variable ends, so they all can. An ≡-entry between two composites has no free end, and is not covered. There the free model on Δ does have non-identity invertible cells.
2. *The fibration structures as types introduced by (FIB-coind), with projections that do not compute:* the draft (`kernel-without-marks-rules.md` §§3, 4, 8) is not on main yet. When it is, the rows are §56 for (FIB-coind) and §53.1 step 3 for the projections, since every fibration mark is a property. A type in place of a mark changes the gluing only in that the displayed point is part of the interpretation of the type, as for ≡ above. I'll read it when it lands.

**Verdict on (C).** Soundness in C and D is the easiest of the three designs: no side condition, and no tower source to exclude. Canonicity is the marked gluing with D := the image of |·|. The one thing to check is that D is saturated, and the introduction rule supplies it. Compared with (A), (C) moves the evidence into a path type with an eliminator, so S92 and the comparison ≈ disappear. Compared with (B), it needs no object 𝔼, because the walking equivalence enters only as the realization of an ≡-variable, as it does today for an `inv` variable.

**Verdict (A, B).** Both kernels are sound in C and D, given (No Inv templates) for (A) and the absence of a presentation of 𝔼 for (B). (C) is in §55.3. Canonicity is easy for (A), being the property row and §53.1. For (B) it needs one realization fact, about 𝔼, which today's Part I already supplies at the marked cells. On the model side there is no reason to prefer marks to either. The decision rests on the rule side, which that thread is comparing.

**(Core) at a diagram with the label `mix`** [added 2026-12-23, for C1 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`; argument level, unchecked]. **Yes, in C, D and the gluing, so the side condition can go for labels, in both kernels.** The status is that of Lemma M, (MIX-intro) and C1′.
- *Reduction.* By Lemma M (`object-mark-certificates.md`), t mix(P|Q) holds iff □_t is invertible, stably under substitution, where □_t := sq(t; ev, ev) is one term. So maps W → A(b)\ᵐC(b) are, naturally in W, the maps z : (A(b), W ▸ C(b)) for which □_z is invertible, and likewise for a labelled cotensor such as [⟦D¹⟧, E(b)]^♮. *(Corrected 2026-12-23, `reviews/core-at-label-mix-check-2026-12-23.md`: it is not a full sub-object of the unlabelled former. At W = ⊤ the test is empty. In the next two items read "full sub-object" as this subfunctor, and the test at every W, not only at points. The conclusion holds.)*
- *C and D.* Take a path from b to b′ (a genuine equivalence; in the ≡ kernel the path is the value of c, and in the present kernel since §53.2 there is no tower source). The unlabelled former acts on it by an equivalence φ, which is (Core) as now. □ is a term, so φ(□_z) is joined to □_{φ z}. Invertibility is replete, so φ restricts to an equivalence of the full sub-objects. The marked cones of ♮ are handled the same way: "sends the labelled cells to invertibles" is a replete test. This is exactly what failed before: transfer (d) of a gap mark failed only along *tower* cells (§39.4, the scan of §46.3 (ii)), and no such cell is left.
- *Gluing, at cubes.* The test is invertibility of □, which is replete, so P8 computes it at vertices (row 23 of §40.3, remark on replete tests). The glued test at a point is "□ is a glued equivalence". By Lemma 2 of `canonicity-without-marks.md` (with the direction supplied in `reviews/canonicity-without-marks-check-2026-12-23.md` §3), that holds iff it holds in both components. So it is replete in the comma, and the full sub-object is a family over glued paths.
- *Syntax.* In the ≡ kernel the label adds entries Inv(□_x), and (ind) transports them. In the present kernel the transport is mix → □ `inv` → (CYL-ind) at the `inv` mark → □ `inv` → mix, by Lemma M twice. The rule conj for gap marks at fixed inputs (spec §3, (S-conj)) then becomes derivable at varying ones.
- *What this does not cover.* Gap marks as **data** in the motive are already allowed, since they move as cells do. The answer here is about the label only. A label whose condition is not reducible to invertibility of a term would need its own line, but every built-in label is (spec §3, "Every mark of the list is a property").

## 56. Row: (FIB-coind), coinduction for the fibration marks [checked independently, 2026-12-23, argument level, `reviews/fib-coind-check-2026-12-23.md`]

| Rule | Sound in D | Sound in C | Gluing (canonicity) | Conditions |
|---|---|---|---|---|
| (FIB-coind), repaired (`reviews/fixed-marks-kernel-check-2026-12-23.md` §3): finite templates concluding `cocart`, `cart`, `dist`, `dist-pres`, `cc`; members `plain e` \| `inst j σ` \| κ · m; complete evidence reads no instance; three stages | finality (Theorem 9.5, 9.5′ item 6′ with its extension to ∀-clauses) | every derivable `inv` is genuine in C (by induction, with globe detection for (tr-lift) and (GLB)); a tower with genuine `inv` entries is a genuine fibration because (CF-1) is an adjunction in C at each level and Gepner–Heine Def. 3.2.6 asks only for finite levels (`reviews/kernel-soundness-53-54-check-2026-12-23.md` §2; this replaces the level-wise surjectivity argument, which ℰ → ⊤ refutes) | §39.6's tower test, with A2 allowing κ ∈ D, and §53.1 for projections | V1: earlier-stage instances count as finished; V2: κ has complete evidence; V3: opaque certificates are used only after being checked; V4: Θ, δ carries δ's mark; lemma L (the core of the total space of an isofibration) in step 2 |

No instance concluding a false mark was found. The two counterexamples of the check are refused, and so are mutual cycles, self-similar roots and parameter-free mark clauses (`reviews/fib-coind-check-2026-12-23.md` §4).

## 57. (SLOT-coh) and (SLOT-coh⊗) in Gl: the relative form of the E_A package [in-house, 2026-12-23, argument level; checked (`reviews/kernel-soundness-57-check-2026-12-23.md`, PR 2535): conclusion stands for another reason, **restated in §57.1**; the text below is superseded where §57.1 differs]

For `reviews/slot-coh-package-second-reading-2026-12-23.md` §3, last paragraph. The package of `theorem-r-proof.md` §4.11 needs a strict Reedy fibrant M_• in a model category of pairs. Gl is not presentable (T5), so there is no such M_• for Gl. The relative form needs none, because in Gl nothing is solved for: the syntactic component is fixed, and the displayed component is a lift along s.

**Setting.** Gl = 𝒱 ↓ G with 𝒱 = C, presented by Y_Gl with the fibration π to the syntax (§48, (G-pres′)). Gl's formers, ⊗ and I included, are chosen over the syntactic ones by lifting along π (§26.3 item 3). 𝓛N is the realization of the syntax in 𝒱. It is a strict model map, so it sends the syntactic head k[τ] to the solution of 𝒱's package at the realized data. 𝒱 = C is presentable, so §2 of the second reading gives 𝒱's target M^𝒱_•.

**The glued head.** Let k[τ] be a (SLOT-coh) head over Π with type A : s ⇒ u, and let J be a cube.
1. *Data.* The glued values of Π's entries and the glued values of the terms of T(A), by induction on T(A), give a map d : E_A → Gl^{(J)}. It is a map of pairs. Its list-object attachments go to Gl's chosen ⊗ with its comparison, and its `inv` entries go to glued equivalences. The latter is H6b for the displayed side, which holds because every `inv` cell of D is displayed as an equivalence: §39.6, and since §53.2 no tower is left. At a head k′[τ′] inside A, d is the glued value of k′[τ′], which is defined by induction.
2. *The glued cell over p_A.* p_A is a cell of E_A (second reading §3), so d(p_A) is a glued cell from s to u. It needs no choice.
3. *The syntactic component* of the glued head is k[τ] itself, as the span translation (§47.1 item 4).
4. *The comparison on the 𝒱-side.* 𝓛N(k[τ]) and 𝓛N(d(p_A)) are two extensions of the same data along E_A → R_A in M^𝒱_J. The first comes from the package of 𝒱, and the second extends with the identification h ≅ p_A taken to be the identity. So they are joined by a cell ω, unique up to contractible choice (S-contr in 𝒱). ω is invertible, since it lies over the identification in R_A.
5. *The displayed component.* It is the lift of ω along the right map s, with source the displayed part of d(p_A). Right maps lift invertible cells uniquely up to contractible choice. The lift is chosen by Y_Gl's algebraic fibrancy, which was fixed over π (§48 step 5).

**Theorem R's clauses.**
- *(S)* is strict. Steps 1–5 are functions of the values of Π's entries and of the recorded solutions, and step 5's lifts are chosen strictly.
- *(E)* is strict. The lifts are taken relative to the faces in the Reedy fibrant Y_Gl,•, which is Lemma 2.1 applied to Y_Gl, as §48 allows.
- *(I)* holds up to κ_t, as for every head in Gl (§47.1 item 4). The A §1 criterion holds by construction: s of the displayed part is 𝓛N of the syntactic part, up to ω.

**(SLOT-coh⊗).** The same, with P_{Π⊗K} for P_Π. Its `inv` squares are displayed as equivalences by the same §39.6.

**What it uses.**
- 𝒱's target (second reading §2), with its own check pending.
- E_A ≃ P_Π (second reading §3), used only through the existence of p_A.
- Gl's chosen ⊗ being a map of pairs over the syntax, which is §26.3 item 3.
- §39.6 for the `inv` entries.

No model structure on Gl's pairs is used. That Gl is not presentable is irrelevant, because nothing is solved for in Gl: the syntactic side is fixed, the displayed side is a lift along s, and the only solving happens in 𝒱.

## 58. Does canonicity still need the span translation, and so (SLOT-coh⊗)? [in-house, 2026-12-23, argument level, unchecked; **corrected the same day, see the box**]

> **Correction (after `hr-without-a-rule.md` §2.6, PR 2571).** The translation is still needed at J ≠ pt. But the step below that "(CYL-ind) cannot supply the square, because it transports only along `inv` cylinders" is wrong. The legs e are directed, but the translation's squares s_f are `inv`. So the naturality cells N_i are (CYL-ind) on the telescope δ ⇝ δ′, whose cells are the `inv` squares, substituted afterwards. The remaining cells R_i, B₁, B₂ are coherence-case (SLOT-coh) heads over Π with a unary node inserted, directed spine cells included. So every (HR) cell the translation uses is built from bare and combined-form (SLOT-coh) heads, (CYL-ind) with comp, and CaTT's `coh`, at [1], [1]ⁿ, Λ and [2]. **(SLOT-coh⊗) is then not needed by canonicity, and Claim H is not needed for that.** Both are argued and await the check of §§2.3–2.6 by "Build comparison cells for closed binders". What stays true below: J = pt needs nothing, and J ≠ pt needs the translation. The new dependency is (CYL-ind)'s own row at cube shapes (§46.3 step 5).

**Answer: at J = pt no, at J ≠ pt yes.** So (SLOT-coh⊗) can leave once Claim H of `hr-without-a-rule.md` holds, and not before. The marked gluing alone does not cover chapter 8 inside binder bodies.

- **Without binders, J = pt.** Canonicity of a closed term needs its glued value at a point only. There the (SLOT-coh) head is §52 item 3 with §57, and the only rule it reads is (SLOT-coh). The response's INIT avoids any apex (§34.2). So for terms whose (SLOT-coh) heads occur outside every binder body, neither the translation nor (SLOT-coh⊗) is used.
- **Where J ≠ pt is needed.** Theorem R in Gl^J is used when a body is evaluated at a diagram of glued models whose legs are arbitrary strong maps:
  - BREP's legs and BREP-β (§34.2, still on the translation);
  - ind under a binder (§46.3 step 5, R3);
  - FULL as an end over j/J inside a body (§47.1 item 1).
- **Why the syntactic component must be syntax.** Gl's syntactic side is 𝓕̂, the syntax up to derivable cells. It is not presentable, so a value there is a term. At J = [1], the syntactic component of a head h is h₀, h₁ and a square S_h. For a cell-valued (SLOT-coh) head that square is the (HR) cell, a term over Cyl(Π) = Π ⊗ [1]. The legs of the cylinder are components of a strong map, which are directed and not `inv`. So (CYL-ind) cannot supply the square, because it transports only along `inv` cylinders. What is needed is naturality of a coherence along a directed cylinder, as a term, which is exactly (SLOT-coh⊗) at Π ⊗ [1].
- **The alternatives, and why each falls short:**
  - *A presentable syntactic side* (presheaves on 𝓕): Yoneda preserves limits but not colimits, ⊗ or INIT, so the glued formers would not agree with the syntax at closed points.
  - *The direct transpose for BREP* (§34.2): it needs the upstairs part of a glued body to be natural in the bound model, which is the same naturality one step later.
  - *Restricting binder bodies to terms without (SLOT-coh) heads:* this is sound but loses chapter 8 under binders.
  - *Claim H* (`hr-without-a-rule.md` §3): the translation builds HR_h from base heads, as a meta-operation in the style of arXiv:2501.11620. **This is the route that removes the rule.** *Done 2026-12-23, and checked:* the fallback that canonicity needs (the cylinders and their iterates, Λ and [2]) is built in `hr-without-a-rule.md` §§2–2.7, and (SLOT-coh⊗) is removed from the kernel.
- **Consequence for §57.** §57 step 3 reads "the syntactic component is k[τ] itself". At J ≠ pt that component is k[τ]↑, and it uses HR_k. So §57 at J ≠ pt also rests on (SLOT-coh⊗) or Claim H, as the second reading's line "(SLOT-coh⊗): the same with P_{Π⊗K}" already implied. *Since 2026-12-23 it rests on the construction of `hr-without-a-rule.md` §§2–2.7, so HR_k is a term of the kernel without the rule.*

### 57.1 Restated after the check (W1–W4)

1. **The target.** Pair is presentable, so it is presented by 𝓜_pair. That is all §2 of the second reading uses. Gl does not have to be presentable, only an object of Pair (W1). Given (Syn-Pair), Gl is one: G is then a lax map of pairs, and Gl is the pullback of 𝒱^{[1]} → 𝒱 along G, with tensor followed by the right reflection (check, W3 item 3). π : Gl → E_D is a map of Pair, presented by a Reedy fibration π_• : M^{Gl}_• → M^{E_D}_•.
2. **The package in Gl, relative to the syntax.**
   - The data d : E_A → M^{Gl}_J is extended along the trivial cofibration E_A → Ê_A (the fibrant replacement in which p_A lives, Z1). The extension is recorded as part of the solution (W2).
   - The head's glued value is a lift along E_A → R_A against π_• over the syntactic value k[τ]. It exists and is unique up to contractible choice.
3. **The comparison ω (W4).** It is made in E_D. By the second clause of (Syn-Pair), the syntactic component of d at p_A is joined to k[τ] by a cell ω of D. G(ω) is invertible, and it is lifted along s relative to the boundary. ω is not made in 𝒱, because G is only lax monoidal.
4. *(S), (E), (I)* are as in §57, with the extension to Ê_A recorded. At `inv` entries of a nested head, the extension to 𝔼 is recorded too (Z2).

*Does `hr-without-a-rule.md` §2.6 give clause 1?* No, but it gives part of what clause 1 needs. It builds each comparison cell that the translation uses as a term, directed spine cells included. So the operations of the directed action exist as combined-form heads with (CYL-ind). Clause 1 asks for more than operations: a coherent pair structure at all levels, that is, rectification of the algebra over 𝒪. §2.6 constructs finitely many cells at each shape and does not produce that coherence. Even with Claim H, which would make every coherence over an aspherical context a term, the rectification step stays. Nor can clause 1 be avoided for Gl in this way. The extension of d along E_A → Ê_A (W2) produces a filler that is not a paste of existing terms, and the syntactic paste realizing p would be k[τ] itself. So Gl needs a pair target, which W3 item 3 gets from clause 1. The outbox prompt `archive/conjectures/retired/contractible-planar-pair-operads.md` is therefore still the open step. §2.6 supplies the operations it assumes.

**(Syn-Pair) [owned here; slot side with "Settle chapter 8's multimap judgment"].** *Clause 1:* E_D, with its chosen ⊗, slot action and directed cells, is an object of Pair. *Clause 2:* for Π planar and closed τ, the map P_Π → E_D sends p to a cell joined to k[τ] by a derivable invertible cell, relative to its boundary.

*Clause 2 follows from clause 1 if the pair structure is built from the heads* [argued]. Let the structure map P_Π → E_D send each generating coherence of the free pair to the (SLOT-coh) head with that type. The image of p is then a paste of heads with the boundary of A, and k[τ] is a head with the same boundary. Both are images of the one cell p of P_Π. So the coherence-case side condition holds one dimension up: the cell of P_Π between their images is the identity, and it is unique. That gives a (SLOT-coh) head ω between them, and it is `inv`, being a coherence-case head between cells with equal images. This is the check's "why the second clause is expected", made into a construction.

*Clause 1 reduces to a rectification statement.* Built from the heads, E_D is an algebra over the operad 𝒪 of planar pasting contexts with directed cells, whose operations are the (SLOT-coh) heads. 𝒪 is contractible relative to the free pairs: in each arity, the space of operations with a given boundary is contractible, by the side condition and the coherence case one dimension up. Clause 1 is then the statement that an algebra over such an 𝒪 is an object of Pair. It is the planar-pair analogue of "an algebra over a contractible globular operad is a weak ω-category" (Batanin; Leinster), which is the reason CaTT's models are ω-categories (Benjamin–Finster–Mimram). The three parts:
- *Undirected part:* `slot-coherence.md` §4 argues it. Over E_D every path is derivably `inv`, so its restriction falls away (check, W3 item 1).
- *Directed action:* the left action ⟪L, α⟫ on directed cells, with its associativity and unit cells and all higher ones. Each coherence of an A∞-action is the type of a (SLOT-coh) head over a planar context with one directed entry (§2.4's slot-action naturality is the first level). So the operations exist, and 𝒪's contractibility covers them as well. What is missing is the comparison of "algebras over 𝒪" with Pair. That needs a presentation of Pair by a model category in which 𝒪 is a cofibrant replacement of the operad for pairs. Berger–Moerdijk's homotopy theory of algebras over Σ-cofibrant operads would give it, if Pair's operad is presented over 𝓜_or. I have not written that presentation.
- *Status:* clause 2 is argued from clause 1. Clause 1 is argued for the undirected part (`slot-coherence.md` §4) and reduced for the directed part to the rectification step just described. That step is general and not specific to this project. It was in the outbox as one general question. **2026-12-23: not needed.** Clause 1 is closed by the algebraic-gluing route, since Lemma P_𝒞 is checked at argument level (`syn-pair-algebraic-gluing.md` §10.14, PR 2859). The prompt is retired unsent (`archive/conjectures/retired/contractible-planar-pair-operads.md` (retired 2026-12-23, never sent)), and this route is kept only as an alternative.

**Clause 1: a route by rectification of operad algebras** [in-house attempt, 2026-12-23, argued, unchecked]. The plan is to get clause 1 from known rectification theorems, so that no new theorem about pairs is needed.
1. *The operad.* Let 𝒪 be the simplicially enriched planar coloured operad with two colours: **a** for objects and multimaps, and **m** for directed cells. Its k-simplices of a given shape are the k-dimensional (SLOT-coh) heads, bare and combined form, over the planar contexts of that shape, with faces their boundaries. Composition is substitution of heads into heads. It is strictly associative and unital because substitution is (property (S)). Planar operads have free symmetric-group actions, so 𝒪 is Σ-cofibrant once its arity objects are cofibrant, and every simplicial set is.
2. *Contractibility.* Let LM be the planar operad of strict pairs: associative algebras on **a**, a left module on **m**, and one operation per planar shape. The map 𝒪 → LM is a levelwise weak equivalence when each fibre (the heads of one shape) is a contractible Kan complex. Horn filling is the coherence case: given parallel heads of dimension k and a boundary, the side condition holds, and so there is a head of dimension k + 1, which is `inv`. Non-emptiness is the existence of the base heads. This is the step that `hr-without-a-rule.md` §§2.3–2.6 and Claim H address cell by cell. Here only the fibrewise form is needed: every sphere of heads of one shape bounds. That is the side condition with the coherence case, as the kernel states it. Claim H is not needed.
3. *The algebra.* Y_𝓕, the fibrant object of 𝓜_or presenting the syntax (§48), carries an 𝒪-algebra structure on its two sorts, given by applying heads to terms. It is strict because substitution is strict.
4. *Rectification.* Hinich, *Rectification of algebras and modules* (Doc. Math. 20 (2015)), and Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads* (J. Topology 11 (2018)), show the following. In a symmetric monoidal model category satisfying their conditions, a weak equivalence of Σ-cofibrant operads induces a Quillen equivalence of algebra categories, and the algebras present the algebras over the underlying ∞-operad. Then the 𝒪-algebra Y_𝓕 presents an LM-algebra, that is, an object of Pair. Clause 1's "built from the heads" holds by construction.
5. *What is not yet in place.*
   - **(R1)** The two colours live in different places: **a** in Cat_∞ with ×, and **m** in Or with the tensoring ⊠. So one needs the module form of rectification for a model category 𝓜_or that is left-tensored over a model of Cat_∞ by a left Quillen bifunctor. Hinich covers modules over algebras in one monoidal model category. The left-tensored case is the expected generalisation, but I have not found it stated. H2(b) gives the ∞-categorical tensoring, and the pushout-product axiom at model level has to be checked for 𝓜_or.
   - **(R2)** 𝓜_or's cofibrations are the monomorphisms (H2(a)), so every object is cofibrant, which helps with Pavlov–Scholbach's admissibility conditions. Whether those conditions hold for 𝓜_or is not checked.
   - **(R3)** The k-simplices of 𝒪 are heads, which are ω-dimensional cells. Reading them as a simplicial set uses the cells' *invertible* part: the coherence-case heads are `inv`, so they are paths. Their directed part sits in the colour **m**, not in 𝒪's enrichment. This needs a sentence of justification: every head between operations of the same shape is a coherence-case head, so it is `inv`.

*Faults found by the coordinator's cold read of the prompt, checked against this route* (2026-12-23):
- **Fault 1, no units or tensors.** Clause 1 as stated is about E_D "with its chosen ⊗", so E_D has the list objects ⟨x₁ … x_k⟩ (k ≥ 0) with their universal multimaps (`slot-coherence.md` §2.2), and it is not trivially empty. But step 1 of the route takes only heads as operations, so as written it would also accept X = ∅. *Repair:* 𝒪 must include list-object formation with the universal multimaps, and the algebra must be representable, with universality stable in every slot. This is what §2.2 there gives the syntax.
- **Fault 2, directed insertion.** ⟪L, α, R⟫ with α directed and R non-empty is not defined, because 𝓔 is only a left module. The kernel already restricts directed entries to spine nodes, with insertion at the last slot, and allows R only for `inv` α (`slot-coherence.md` §2.3). Clause 1 must say so, and the route's colour **m** must carry only those operations. As stated, "the left action ⟪L, α⟫" is consistent with this but leaves the restriction implicit.
- **Fault 3, step 1 is not a coloured operad.** The arities of heads have dependent boundaries, so "a planar coloured operad whose simplices are heads" is not well defined. Hinich and Pavlov–Scholbach do not apply to it directly. The repair candidate: take as colours the closed objects of E_D and as operations the multimap terms, with the `inv` heads between them as higher simplices. This is a genuine coloured planar operad if composition of multimaps is strict substitution, and then the question is only whether it is fibrant (Segal), which is the undirected clause 1. If composition is a former and not substitution, the route needs a different presentation.

So the route stands only after these three repairs, and (R1)–(R3) come on top. Priority goes to the attack by "Build comparison cells for closed binders" through a weaker gluing target that needs only finitely many operations per shape. If it works, clause 1 is not needed.

*Relation to the free probe case* (2026-12-23, after `reviews/syn-pair-algebraic-gluing-check-2026-12-23.md` §4). After the fault-3 repair, the content of step 2 is that the operations of each shape form a contractible space. That is a statement about free algebras on planar pasting contexts. Rectification for operads (Berger–Moerdijk Thm 4.1, Hinich, Pavlov–Scholbach) then passes from the free algebras to all algebras, given (R1) and (R2). So this route also reduces to the free case: F_𝕋(Π) ≃ P_Π, which is Question 2 of the rewritten outbox prompt. On top of that it needs (R1)–(R2). The algebraic-gluing route needs the multi-nerve (R-a) of that check instead. Both routes meet at the free case.

**Clause 2 at cubes J ≠ pt** (read 2026-12-23, for Q4 of `reviews/cyl-ind-row-slot-heads-check-2026-12-23.md`; argument level). **The Lemma there holds, with two additions.**
1. *"Cells of P_{Π⊗J} with a given boundary form a set"* needs P_Π to have discrete cell spaces. For Π without directed cells this is the discreteness of the free planar ∞-operad on single-output generators. For Π with directed spine cells, it says that the (∞,∞)-Gray tensor of the spine nodes' pasting diagrams is the strict one, which is gaunt. That is Question 2 of `archive/conjectures/retired/contractible-planar-pair-operads.md`, or part of clause 1's own content. The Lemma should name it.
2. *"The one cell with its boundary"* needs uniqueness, and a set is not enough. Uniqueness holds because the Gray tensor of Steiner complexes of pasting diagrams is a loop-free complex with the homology of a point. Its top-dimensional chains with fixed boundary are then unique, since there are no top cycles, and in Steiner's ω-categories a cell is determined by its chains. The |J| factor is a poset, so the pair is unique.

The rest is right. The map of pairs P_{Π⊗J} → E_D uses clause 1. The parts R_i, B₁, B₂ use clause 2 over the Π_i⁺. N_i uses sections over the contractible E_δ, joined at the base by clause 2 at h and comp. The `coh` cells are images. And "a paste of images is the image of the paste" is the coherence of a map of pairs.

*So clause 1 reduces to (R1)–(R3).* These are model-category facts about 𝓜_or and one rectification theorem in the left-tensored setting. Nothing about the kernel is left in them. The outbox prompt that asked clause 1 itself is retired, unsent (`archive/conjectures/retired/contractible-planar-pair-operads.md` (retired 2026-12-23, never sent)). Clause 1 is closed by Lemma P_𝒞 instead. This route answers its Question 1 if (R1) and (R2) hold.

**The gluing row at `cocart` with separate projections (S92).** `cocart` is a property (PR 2479, checked) and `cart` is its dual. So §53.1 step 3 covers both: the comparison from heads to recipe is the certificate at (e_π, e) of `archive/s92-projection-rule.md`, contractible in Gl by row 54. No comparison rule and no cylinder is needed at any built-in mark. The fallback cmp(t; e) of that note is §53.1 step 2, needed only for proof-relevant user schemes.

## 59. DESC₀ at an unmarked variable: the source for the mixed collage form, and a verdict [in-house, 2026-12-23; replaces the first version of this section, which was wrong]

**Verdict: DESC₀ as the spec states it is sound at an unmarked variable,** at citation level. It asks for no more than the filed answers give. The first version of this section (PR 2551) proposed lax straightening Cocart^lax(B) ≃ Fun^lax(B, Cat_ω) as the needed statement and sent it to the outbox. That statement is false, and was already answered: `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`, round 1 §2, five transformations against four maps at S = D². The prompt is withdrawn. DESC₀ does not need it, because it uses only the object level.

*What DESC₀ uses* (spec §9.2, step 2 of "why this is the definition"). Fib(C_φ), for the one-arrow lax colimit C_φ of φ : B → Y, has as objects the triples (E_B, E_Y, an arbitrary functor E_B → φ*E_Y over B). The variance is the lax cocone's: the components point from x to y. Two other things are not used: the cells between such fibrations, which DESC_{k+1} handles with strong comparisons, and the total space as a cartesian gluing.

*The source.*
- **Objects of the hom, all functors, any base: true at citation level.** Round 2, Response 1 of that answer, row 1(a), with its verification at line 998: for every (∞,ω)-category S and cocartesian ∫F, ∫G over S, the objects of Fun_S(∫F, ∫G) (all functors over S) are the objects of H(S, U)(F, G), the lax transformations. This includes composition and arbitrary change of base. The source is Loubaton, arXiv:2406.05425v2, Thm 4.1.4.2 read over the minimally marked base, with Cor. 4.1.3.30 for the agreement of the enhanced and plain Gray products on maps and composites. The verification checked the reading of the markings, not Loubaton's proofs.
- **From there to Fib(C_φ).** Maps B ⊗ D¹ → U are the arrows of H(B, U), since for a simplex [1] the enhanced product is the plain one (round 2 R1 §1). So by row 1(a) the space of fibrations over B ⊗ D¹ is the space of triples (E₀, E₁, any functor E₀ → E₁ over B). Gluing with E_Y along φ is DESC at the pseudo pushout (Loubaton Thm 4.1.4.2). This holds at every B, so at B = B_v = γ(x) ⊗ Dᵈ⁻¹ as the clauses for d ≥ 2 need.
- **The total space is the mixed collage.** `reviews/dj-relative-gray-collage-2026-12-22.md` S1 derives this from the same row by Yoneda, for every map t, cocartesian or not.

*Why the negative results do not touch it.*
- Round 1 §2 and the false statement concern the full hom with lax higher cells.
- Round 1 §4 and round 2 Q1(b) concern descent for maps between fibrations along an unmarked edge with lax comparisons. DESC₀ concludes objects. DESC_{k+1} takes cells of Fib(S) carrying `cc`, with comparisons `inv` along the unmarked variables (spec §9.2). That is round 2's Q3, positive with strong cone comparisons. The reading of that match is `reviews/lax-straightening-round2-verification-2026-12-22.md` R1.
- Round 2 Q2 (total spaces glued with cartesian cylinders) fails, and DESC₀ does not use it.
- The one-arrow obstruction of `oriented-descent-without-straightening-2026-12-22/response-analysis.md` §1 is about DJ's universal property for all slice maps. DJ was restricted to cocartesian maps after it. DESC₀'s "any map" is the classified datum, not a universal property of a slice.

*What remains.*
- **Checked 2026-12-23** (`reviews/desc0-unmarked-check-2026-12-23.md`): the statements read in the paper, with the marking and the variance; a second argument over every globe; and no counterexample found. The exact statement is Loubaton Cor. 4.1.3.30 at n = 1, I = B♭. His proofs were not checked line by line.
- Done: spec §9.2 step 2 and §9.0 row G⁺ cite row 1(a) with Loubaton Thm 4.1.4.2 and Cor. 4.1.3.30, not "proved over B = D¹ for (∞,1)-fibres, by citation in general". The in-house proof over D¹ remains a second route for (∞,1)-fibres.

## 60. Soundness of the target kernel: the published facts each rule rests on [in-house, 2026-12-23, argument level]

*Superseded for the current rules by "The statement" at the top of this file (S.2).*

*At the coordinator's request. The kernel meant here has five parts:*
- *the one coherence rule over contexts with ≡-cells, contracted by (E) (`invertible-cells-by-coherence.md` §2);*
- *(coh-β) (`canonicity-one-coherence-rule.md`);*
- *(eqv) with two inverses;*
- *the core as a limit, whose cone sources are subject to the linear clause and the groupoid clause (`core-and-points-operations.md` §2C);*
- *the full image Img with (img) and (gen) (`full-image-and-core-draft.md`).*

*Descent is left out until its form is fixed. The reference model is C: Loubaton's inductive (∞,ω)-categories (arXiv:2307.11931), which are presentable (with Goldthorpe, arXiv:2307.00442), cartesian closed, and Gray-biclosed (Campion, arXiv:2311.00205). D and Gl follow as in §§55–57 unless stated.*

**How to read the table.** "Published" names the outside fact that the rule's soundness in C reduces to. "Ours" names the argument in this repository that makes the reduction. Its readers are listed in the separate table below.

| Rule | Published fact used | Ours (the reduction) |
|---|---|---|
| (coh), pure part over pasting and planar contexts | CaTT's coherences are sound in weak ω-categories (Benjamin–Finster–Mimram), and pasting diagrams are gaunt objects of C, free on Θ (Loubaton). For the directed side condition: Campion's Gray tensor on strongly loop-free Steiner complexes | the present (coh)/(SLOT-coh) rows: §§2–3, `pseudo-vs-gray.md` Theorem 2, and for planar contexts (Syn-Pair) clause 1, now Lemma P_𝒞 |
| (coh) over contexts with ≡-cells, step (E) | in an ∞-category, based path spaces Σ_y (u ≃ y) are contractible, and families are invariant under paths (straightening, HTT §3.2). Both are standard | **Lemmas V and W** (`reviews/invertible-cells-by-coherence-check-2026-12-23.md` §2): SC's values are forced, using loop-freeness of 𝔉(Θ₀), and the wider term class reduces to the pure one. Also S1 and S2 of `reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md` |
| (coh-β) | the same two facts. β is the canonical path from the restriction of the extension to the given section | `reviews/canonicity-one-coherence-rule-check-2026-12-23.md` §2 |
| (eqv), with two inverses | C is complete: invertible cells of each hom are the paths of its core (Loubaton's definition, via Rezk completeness at each level). Bi-invertibility with separate inverses is a proposition (HoTT book Thm 4.3.2, and the ∞-categorical version). In the inductive C, a cell with inverses up to invertible cells is invertible, since invertibility is decided at a finite level n | S3 of the s6 check (complete models only, never the strict model) |
| Limits whose entries have sources S(W) | Cat_(∞,ω) is presentable, and a limit-preserving presheaf on a presentable ∞-category is representable (HTT 5.5.2.2). So an entry is sound **iff S preserves colimits in W** | — (this is the criterion itself) |
| … the **linear clause**: sources built by ⊗, × and ×_G A | the Gray tensor preserves colimits in each variable (Campion; Loubaton). C is cartesian closed. Base change along a map to an ∞-groupoid preserves colimits (Conduché exponentiability, Ayala–Francis arXiv:1702.02681, for ∞-categories) | **the claim "linear Δ(W) gives a colimit-preserving μΔ(W)"** (`core-and-points-operations.md` §2C), read and proved; and ×_G for (∞,ω)-categories: Gepner–Heine arXiv:2608.02592 Thm 1.8.11 |
| … the **groupoid clause**: entries c_f, r_f, with the free groupoid \|W\| | ∞-groupoids are reflective and coreflective in C (core and groupoidification), so they are closed under colimits, and \|–\| is the left adjoint | that the μ with the entries (c, r) is \|W\|, and that the clause is exactly closure under colimits (§2C, "Is this closure a theorem?") |
| Img(g), as an initial model | the full sub-(∞,ω)-category spanned by a family of objects exists, as a pullback along the core in the inductive model, and maps into it from a fully faithful X are determined on objects | that the μ with the entry d (source (X × X) ×_{L×L} [⟦D¹⟧, L], which is **not linear**) exists and is the full image. INIT's existence result covers linear signatures only, so this needs its own argument |
| (gen) | a functor of (∞,ω)-categories that is essentially surjective and fully faithful at every level is an equivalence. In C this is Loubaton's characterisation of equivalences. In D it is the coinductive definition | that Img(ι_B) → B is fully faithful at every level from the entry d (`full-image-and-core-draft.md` §1) |
| (img) | the core of the full subcategory spanned by a monic family G → Core(L) is G. This is immediate from the pullback description | the monicity condition as stated (Inv(G → G ×_{Core L} G)) is the ∞-categorical monomorphism of spaces |
| (DESC-po), with levels k ≥ 1 (`descent-from-algebras.md` §3.2) | straightening as an equivalence of (∞,ω)-categories (Loubaton arXiv:2406.05425, Thm 4.1.4.2; Gepner–Heine arXiv:2608.02592). LCart^c sends colimits to limits (Loubaton Cor. 4.1.2.17) | — (provided the kernel's pseudo pushout is the colimit in C, which is BREP's row) |
| (DESC-lax), with levels k ≥ 1 | **Loubaton arXiv:2406.05425, Prop. 4.1.3.28 and Cor. 4.1.3.30**, at n = 1 and I = B♭. Functors B ⊗ [1] → ω are *arbitrary* maps over B, in the variance and orientation of S ⊗ ⟦D¹⟧ with the end 0 as source, as read in the paper in `reviews/desc0-unmarked-check-2026-12-23.md` §4. Prop. 4.1.3.28 at maximal marking gives the maps between glued data, as squares with an invertible comparison. Thm 4.1.4.2 gives cells, with a product F × Dⁿ⁻¹, which matches the vertical cells of D3 | — (the step I had called ours is this citation: `reviews/descent-from-algebras-second-reading-2026-12-23.md` §5) |
| One pasting rule (`one-pasting-rule.md`), operation case | Steiner's tensor of loop-free complexes. Campion's strict Gray tensor of shapes in C | — |
| … coherence case, trees without cells | *Higher Algebra* §2.1: composites along a tree in the ∞-operad of a monoidal ∞-category are contractible. Campion's monoidal Gray tensor | — |
| … coherence case, trees with cells | the ordinary rule | **Proposition 1 with Lemma 2, (higher) and (shape)** (`brep-without-higher-cells.md` §2, unchecked) |
| … c : X ≡ Y between objects in contexts | completeness of C | — |
| (nat), (nat-β) (`ad-hoc-primitives.md` §2.3) | an ∞-natural transformation has identity naturality cells at identities | parametricity of terms over a variable structure (Theorem R's argument). (nat-β) determines nat_c(h) at every structure, by the coslice lemma (`ad-hoc-primitives.md` §2.3). Both clauses are stated at cells of every dimension |
| Last structures (coinductive objects) | presentability of structure categories for accessible functors, and existence of terminal objects | linear sources preserve colimits (§2C's claim). For canonicity, the glued last structure over G(U_syn) (`canonicity-new-kernel-assembled.md` §10.4). K2 is false and not needed (`reviews/canonicity-first-last-structures-check-2026-12-23.md`) |

### Where a rule holds in C only by an argument of ours

These are the ones that need, or have, a second reader.

| Argument | Readers so far | Needs |
|---|---|---|
| Lemmas V and W, the wider class of (coh) over ≡-contexts | two: this thread, and "Get the groupoid core by comprehension" (S1, S2) | — |
| (coh-β) sound and enough | two: this thread, and "Decide whether the kernel needs marks" | — |
| Linear signatures give colimit-preserving μΔ(W), including the free-algebra step and the localisation to `grpd_k` | one, "Verify the repaired inner interchange proof": correct, with a complete proof (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2). Precision P1: – ×_G A needs W, or the sort, over G | — |
| ×_G A preserves colimits for (∞,ω)-categories | the same: **published**, Gepner–Heine arXiv:2608.02592 Thm 1.8.11 (cocartesian fibrations are exponentiable), and a direct proof by the constant presheaf G (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §1) | — |
| The groupoid clause is exactly closure under colimits, and (c, r) presents \|W\| | the same: correct; the entries (c, r) are a property (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §3) | — |
| Img(g) exists as the μ with the non-linear entry d, and equals the full image | the same: **not as written.** One map d with c ∘ d ≡ 1 and d ∘ c ≡ 1 is extra data and not a property (P3). With two one-sided inverses it is correct: Img(g) is the factorisation of g in a small-generated factorisation system, and INIT is not needed (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §4). Second reader ("Verify the repaired inner interchange proof", 2026-12-23) agrees: Img(g) is the (L, R)-factorisation generated by W ⊗ ∂I → W ⊗ I, W in Θ, in presentable C, and is not an INIT instance | the repair P3 in `full-image-and-core-draft.md` §1, "Make the kernel uniform in CaTT style" |
| Img's d gives full faithfulness at every level, for (gen) | partly: `reviews/full-by-image-check-2026-12-23.md` read the earlier form; the same: correct once P3 is applied (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §4). Second reader agrees: by the orthogonality, X and L have equivalent spaces of (n+1)-cells between given ends at every n, and the generators are eso, so G → Img(g) is eso | — |

**What this section changes elsewhere.**
- For the five parts listed at the top, this table replaces the soundness rows of refl, ind, comp, path, path°, the witnesses, FULL, (G-abs), (GLB), (EQ-pt) and (INV-pt).
- The other rows (BREP, INIT on linear signatures, lim, (CEN), (SLOT-coh)) stay as in §§2–57.
- Descent: (DESC-po) and (DESC-lax) are now in the table, at citation level in C (added 2026-12-23). Still open: their form, the general row (`descent-from-algebras.md` §3.2, item 5), (DESC-tr), and (LOC-fib).

## 61. Descent along a cell of type ≡ or → in C and in D [in-house, 2026-12-23, argument level, unchecked; thread "Review the conservativity reduction proof", taken over from this thread at the coordinator's request]

*The rule is (DESC) of `descent-and-what-it-gives.md` §1. It glues along one cell c of type T between maps A → S. T = ≡ gives (DESC-po), and T = → gives the lax pushout, with (DESC-lax) as the case A = B = C. It is also H3 row 12 of `theorem-r-proof.md`, as restated in its §4.9. §60 gives (DESC-po) and (DESC-lax) in C at citation level. This section does three things: it identifies the kernel's Fib with the fibrations of the citations, covers the lax pushout for general A → B, C, and transfers everything to the coinductive model D.*

> **Read 2026-12-23 (`reviews/kernel-soundness-61-check-2026-12-23.md`): holds.** The marking of the base in 61.2 is corrected in place. The step on objects in the proof of Q0′ (61.3 item 4) had a gap; use the proof in §3 of the review, which is read in `reviews/cells-soundness-and-q0-prime-check-2026-12-23.md` §2. §4 there derives the two finite descent operations for maps by the same argument, in C and in D.

### 61.1 The kernel's Fib(X) is the cited notion

Fib(X) is the context (α : p ↓ X → E over X, a : α η ≡ 1, Inv(α · ρ)) of `kernel-summary.md` §7. Its maps are the maps h with Inv(c_h).
- In C and in D, these are exactly the Gepner–Heine cocartesian fibrations, with the pseudo-morphisms, that is, the maps that preserve cocartesian cells at every level (`cocart-as-comma-algebras.md` §0 items 4 and 6, §3; checked in `reviews/cocart-as-comma-algebras-check-2026-12-23.md` and `reviews/cocart-as-comma-algebras-s3-reading-2026-12-23.md`).
- The free fibration is the lax comma (Gepner–Heine arXiv:2607.18418, Thm 4.5.6 with Cor. 4.5.9). The hom-wise characterisation is their Prop. 3.2.12.
- So Fib(X) in the model is the ∞-groupoid of objects of CoCart(X), and maps of fibrations are its maps. ✓ [argument, from checked notes]

### 61.2 In C

**T = ≡.** S = B ⊔_A C is a pseudo pushout in C. Straightening gives CoCart(S) ≃ Fun(S, Cat) (Loubaton Thm 4.1.4.2 and Cor. 4.1.4.3). Fun(–, Cat) sends colimits to limits, so CoCart(S) ≃ CoCart(B) ×_{CoCart(A)} CoCart(C), with the two maps given by base change along j and k. The fibre over (F_B, F_C) is the space of equivalences j*F_B ≃ k*F_C over A, which is (e, Inv(e)). This holds at the level of objects. At level 1 it is the equivalence of mapping spaces. At level k ≥ 2 it is level 1 applied to the fibrewise cotensor F′^{Dᵏ}, which is a fibration and straightens to the pointwise cotensor. So (DESC) at T = ≡ holds at every level. **[citation]**

**T = →, general A → B, C.** S := B ⊔_{A × {0}} (A ⊗ ⟦D¹⟧) ⊔_{A × {1}} C, with A on the left of ⊗ as in the spec.
- Fun(S, Cat) ≃ Fun(B, Cat) ×_{Fun(A, Cat)} Fun(A ⊗ ⟦D¹⟧, Cat) ×_{Fun(A, Cat)} Fun(C, Cat).
- A functor A ⊗ ⟦D¹⟧ → Cat is a lax transformation between its two ends. Lax transformations between straightened functors correspond to **arbitrary** maps over A between the unstraightenings (Loubaton Prop. 4.1.3.28 and Cor. 4.1.3.30 at n = 1, with the minimal marking A♭ on the base, so that the base is A ⊗ ⟦D¹⟧ and not A × ⟦D¹⟧; the orientation as read in `reviews/desc0-unmarked-check-2026-12-23.md` §4).
- So the fibre over (F_B, F_C) is the space of maps e : j*E_B → k*E_C over A, with no condition. That is the arity at T = →.
- Maps of the glued data: a strong transformation between functors out of A ⊗ ⟦D¹⟧ is (h₀, h₁) with an **invertible** modification between the two composites of lax squares. That is (h_B, h_C, σ) with σ of type ≡, as in the rule's levels. Here strong is the oriented product with [1] of `theorem-r-proof.md` H2(b), which commutes with the cells of the source.
- The transport along c of a glued fibration, restricted to the ends, is the component of the lax transformation, so it is e. That is the result's cell of type ≡.
- **[citation, with the orientation as checked]**

**Levels for any two fibrations, not only glued ones.** Fun(S, Cat) is a limit of the three functor categories, so a map F → F′ in it is determined by its restrictions and the modification, whatever F and F′ are. So the rule's clause "for any F, F′ : Fib(S)" holds. ✓

**The finite form for maps** [2026-12-23, `reviews/descent-maps-finite-form-check-2026-12-23.md`, with D1-a, D1-b and P = all maps over A]. The levels are now two operations, (DESC-po, maps) and (DESC-lax, maps). Each says that one comparison of map objects is invertible. In C this holds at every W, naturally in W. A W-point of Fib(F, F′) is a map of fibrations F → V_W(F′), with W on the left (D1-a). V_W(F′) is a cocartesian fibration: it straightens to the pointwise cotensor of the functor by W. So the comparison on W-points is the equivalence of mapping spaces of Fun(S, Cat) above, applied to F and V_W(F′). Since this holds for every W, the comparison is invertible as a map of objects. **[citation, as above]** At T = →, σ is an ≡ in Map_S(i₀*F, i₁*F′), all maps over S, as the addendum §5 of the check requires. The modification of Fun(A ⊗ ⟦D¹⟧, Cat) is exactly such a cell, because the components h₀, h₁ preserve transport but the squares need not.

**(DESC-loc), if adopted.** Fun(Y[W⁻¹], Cat) is the full subcategory of Fun(Y, Cat) on the functors that invert W, by the universal property of the localisation. **[standard]**

### 61.3 In D, the coinductive model

D ⊂ C is the full subcategory of coinductively complete objects, with reflection Q (§22.2; arXiv:2603.11005 Cor. 5.31). Colimits in D are Q of colimits in C, and the Gray tensor of D is Q(– ⊗ –).
1. *Fibrations.* A fibration in D over S is a fibration in C over S with complete fibres. For complete S this is §22.2, Lemma Q1 (checked in `reviews/kernel-soundness-desc-gluing-2026-12-22.md`, with ORW's proof). So CoCart_D(S) ≃ Fun(S, Cat_D).
2. *Q is invisible to functors into Cat_D.* Cat_D is complete, so Fun(S, Cat_D) ≃ Fun(QS, Cat_D) for every S in C (§22.2).
3. *T = ≡.* S_D = Q(B ⊔_A C). By 1 and 2, CoCart_D(S_D) ≃ Fun(B ⊔_A C, Cat_D), and §61.2 applies with Cat_D for Cat. Cat_D is closed under the limits used there. The fibres F_B and F_C are complete, so the descent data are those of D. ✓
4. *T = →.* S_D = Q(B ⊔ (A ⊗ ⟦D¹⟧) ⊔ C), computed in C and reflected. By 2 only the C-colimit matters, and §61.2 applies. **One point needs confirming (Q0′):** the D-Gray tensor A ⊗_D ⟦D¹⟧ must be Q(A ⊗ ⟦D¹⟧). This holds if ∞-surjections are stable under – ⊗ ⟦D¹⟧. It is the Gray analogue of Lemma Q0 (products). It follows if ∞-surjections are the left class of a factorisation system that is stable under tensoring with an object. That is the form in which arXiv:2603.11005 characterises them, but the exact statement for the Gray tensor is **to confirm**.

   **Q0′ proved [argument, 2026-12-23].** It reduces to a closure property of D.
   - *Reduction.* For complete Z, Map(QA ⊗ ⟦D¹⟧, Z) ≃ Map(QA, [⟦D¹⟧, Z]) and Map(A ⊗ ⟦D¹⟧, Z) ≃ Map(A, [⟦D¹⟧, Z]), with [⟦D¹⟧, –] the residual for this side of ⊗. If [⟦D¹⟧, Z] is complete, the two agree by the universal property of A → QA. Then A ⊗ ⟦D¹⟧ → QA ⊗ ⟦D¹⟧ is inverted by Q, which is Q0′.
   - *[⟦D¹⟧, Z] is complete when Z is,* by coinduction on the definition of completeness: complete on objects, and every hom complete.
     - *Homs.* The hom from f : a → b to f′ : a′ → b′ consists of u : a → a′, v : b → b′ and a cell between f′u and vf, a lax comma of hom-objects of Z. Those hom-objects are complete. Completeness is closed under pullbacks, because D is reflective. A comma is a pullback of a lax cotensor by ⟦D¹⟧ one level down. So the coinductive hypothesis applies.
     - *Objects.* A coinductive equivalence in [⟦D¹⟧, Z] projects to coinductive equivalences u and v in Z, which are invertible since Z is complete. Its cell is a coinductive equivalence in a hom of Z, so it is invertible as well. So the square is invertible.
   - The same argument covers the other residual and lax cotensors by any K over Γ.
   - So D is closed under the lax cotensors, Q is compatible with – ⊗ K, and the D-Gray tensor is Q(– ⊗ –). **(DESC) at T = → holds in D at argument level.**
5. *Maps, in the finite form.* As in C, by 1 and 2 at V_W(F′) for W in D. Its fibres are cotensors [W, F′_s] of complete objects by a complete W. They are complete by the coinduction of item 4: objects of [W, Z] are maps W → Z, and homs are ends of homs of Z, which are limits of complete objects. A coinductive equivalence is one at each component, so it is invertible. (For the proof of this step see `reviews/kernel-soundness-61-check-2026-12-23.md` §3, "Every exponent K".) So V_W(F′) is a fibration of D, and the comparison is invertible on W-points for every W in D. ✓ *(This replaces the levels at the cotensors F′^{Dᵏ}; those are the case W = ⟦Dᵏ⟧.)*

### 61.4 Status, and what it closes

| | C | D |
|---|---|---|
| Fib(X) = cocartesian fibrations | argument, from checked notes | the same, with complete fibres (Q1) |
| (DESC) at T = ≡, every level | citation | argument, from Q1 and completeness of Cat_D |
| (DESC) at T = →, general A, every level | citation, with the orientation checked | argument (Q0′ proved in item 4) |
| maps, as two finite operations (any two fibrations, every W) | citation | argument (item 5) |
| (DESC-loc) | standard | argument (localisations in D are Q of those in C) |

So H3 row 12 of `theorem-r-proof.md` §4.9 holds in C. It holds in D at argument level (Q0′ in item 4). Not covered: the gluing Gl (T5); the general row over a finite labelled index, which reduces to iterated use of (DESC) and still has to be written out (`descent-from-algebras.md` §3.2); and (DESC-tr). The independent reading is `reviews/kernel-soundness-61-check-2026-12-23.md`.

## 62. T5: H3 and H5 for Gl^J, for the present kernel [in-house, 2026-12-23, argument level; read (`reviews/kernel-soundness-62-t5-check-2026-12-23.md`): conclusion stands, but the first-structure row must be relative like the last-structure row (G-1); "Prove the whole kernel sound"]

*This is the input that `theorem-r-proof.md` §S.6 item 2 names as missing for conservativity over CaTT. The list is that of its S.4 H3 and H5: limits, colimits, ⊗ and the residuals; first and last structures; Img; descent as an equivalence of categories. It adds H4′(b) and the coherence rule's fillers, which Theorem R also reads in Gl^J. The form is the one S.6 sketches.*

### 62.1 The setting

Gl = C ↓ G, with G : 𝒮 → C, G = 𝒮(⊤, –) on the syntactic category 𝒮. 𝒮 has the finite limits, finite colimits, ⊗ and residuals that the rules build, and **no infinite limits**, so Gl is not presentable. For J in □ put
  Gl^{(J)} := C^{(J)} ↓ G^{(J)},   G^{(J)} := G pointwise : 𝒮^{(J)} → C^{(J)}.
- This is (C ↓ G)^{(J)}, because the strong-naturality power is a limit construction (the right adjoint of – ⊠ J, H2(b)) and the comma is a pullback, and limits commute.
- 𝒮^{(J)} is the external ∞-category of J-diagrams in the syntax with strong naturality. J is finite, so every limit over u/J that a former needs is finite, and 𝒮 has it.

**Two facts used throughout.**
- (G1) G preserves finite limits, the lax cotensors and fibrations given by finite data (`kernel-soundness.md` §32; canonicity §11.2).
- (G2) There is the lax comparison G A ⊗ G B → G(A ⊗ B) (Lemma L).

### 62.2 H3, row by row

| Former in Gl^{(J)} | How it exists | Pointwise in J, and preserved by faces and projections |
|---|---|---|
| finite limits | componentwise, by (G1) | yes: componentwise, and pointwise in C^{(J)} and in 𝒮^{(J)} |
| colimits (first structures without other entries) | componentwise. The projection C ↓ G → C × 𝒮 creates every colimit that exists in 𝒮, with structure map colim X_C → colim G X_syn → G(colim X_syn) | yes, as in C^{(J)}, and in 𝒮^{(J)} by the finite Lan of Lemma 1.3 |
| ⊗ | componentwise, with structure map x ⊗ y followed by (G2) | yes |
| residuals A\C, C/A | not componentwise. (A_C\C_C) ×_{A_C\G C_syn} G(A_syn\C_syn), the Artin-gluing exponential, a finite pullback of objects that exist | faces and projections preserve each of the three pieces: Lemmas 1.2 and 1.3 in C, and in 𝒮^{(J)}, where the limits over u/J are finite. So they preserve the pullback |
| first structures (H5) | **relative, not componentwise** (G-1 of `reviews/kernel-soundness-62-t5-check-2026-12-23.md`). A source may contain a residual in X or a nested last expression, Core among them, and then the C-part of S^Gl(Y) is not S_C(Y_C). So: I_C is the initial algebra of T(x) := S^Gl(X, I_syn)_C → G S(I_syn) → G I_syn on the presentable slice C^{(J)}/G I_syn, with T accessible. For a Gl-structure Y, pulling Y_C back along G k gives a T-algebra, so the mapping space is contractible. When every source is componentwise, this is (I_C, I_syn, the unique map). **Existence in 𝒮^{(J)}** (M-2 of `reviews/s122-s123-metatheory-check-2026-12-23.md`): I_syn is the first structure of the finite signature Δ^J of J-diagrams of Δ-structures. It is pointwise μΔ when the objects beside the carrier are constant along J, by Lemma 1.2's right adjoint N ↦ Ran_U N ×_{Ran_U(B\|U)} B, which needs only the finite limits over u/J. Mapping spaces: Map_Gl is the pullback Map_C(I_C, Y_C) ×_{Map_C(I_C, G Y_syn)} Map_𝒮(I_syn, Y_syn) of structure maps, and all three are contractible | yes. Faces: j_* lifts to algebras by the mate of j*S ≃ S j*, so j* preserves the initial algebra. Projections: lim along the factor, which is finite |
| last structures | (P, U_syn, x). U_syn is the last structure in 𝒮^{(J)}, which is that of the finite signature Δ^J (M-2 of `reviews/s122-s123-metatheory-check-2026-12-23.md`). It is pointwise when the objects beside the carrier are constant along J. P is the terminal C^{(J)}-structure over G^{(J)}(U_syn) across the glued parameters. It exists because that slice category is presentable (the accessibility lemma, `reviews/section-6-and-last-structures-check-2026-12-23.md` §4, run in C^{(J)}/G^{(J)}U_syn; canonicity §§10.4, 10.6, 12) | faces: restriction j* has the left adjoint j_! (extension by ∅ along a cosieve, a finite copower), which lifts to structures. So j* preserves terminal objects. 𝔼: H6a. Projections: as in `theorem-r-proof.md` after P4 |
| Core | a last structure, so the row above. By **K1** at each vertex, its C-part agrees with Core of the C-part at the points that K1 compares. Core is pointwise in C^{(J)} (Theorem R, P2 "Core") | yes |
| Img and (full) | Img is a first structure, so it is relative, as in the row above. It is componentwise when its sources are. (full) has an Inv-typed result, so its cell is determined by O8. K1 at each vertex (canonicity §2.2, §11.5) | yes, as P8′ |
| (fill) (S137) | the glued value by the one-way image argument with K1 and G preserving the cotensors by Q_k and S_j (`reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §§2, 5). The clause for c⁻¹ is §3.1 there, in every dimension, with σ = i⁻¹, and §3.2 at cells of type ≡ (one call at (k, m), read in §7 of `whitehead-evaluation-independent-reading-2026-12-23.md`). Componentwise in Gl^J and 𝒱^J: Im, Lifts, Cube and gap are computed pointwise, and Whitehead holds pointwise for diagrams of spaces | yes, through the first- and last-structure rows |
| *History:* (cubes) (S131; formerly (cells)) | canonicity §13.1 with Q for D, at each vertex: P_X ≃ Cube_C(X_C) by fibres, with no canonicity used. Cube is a last structure over the groupoid ℕ with the sources of Cell, and the evaluation of i is at the 0-cube, which is the old 0-cell (0, y) | yes, through the last-structure row |
| descent, R_S an equivalence (row 12); since 2026-12-23 (DESC) and (DESC-maps) are opaque definitions, and this row describes the values of their bodies | a glued fibration is componentwise (canonicity-descent §1.1). glue is level 0 with ψ_glue. The two map operations are canonicity §15: the comparison is a map of cospans (semantic hom, **mixed hom**, G of the syntactic hom), each invertible. The mixed leg is (DESC-maps) in C^{(J)} for (F_C, φ′* G F′_syn), which holds for any two fibrations (§61.2). So R_S is essentially surjective (glue) and fully faithful (maps), hence an equivalence | natural in base change, because every piece is: pullback in C^{(J)}, in 𝒮^{(J)} and along G |
| the clause for k-cells into ∀Φ (κ an argument, a cell of type ∂(κ, r)) [2026-12-23, read; **history** since PR 3488: the clause is derived, and the row is `shape-form-metatheory.md` §3] | *If the sheet adopts (pairs), this row is replaced by `shape-form-metatheory.md` §3.* by reduction to one comparison of shapes (T-1 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md`, the argument of `canonicity-new-kernel-assembled.md` §17.2–17.3). *Not* by "∀Φ is componentwise": that holds only when every entry has source X alone. A\C, A × X, N ×_P X and \|X\| give a glued last structure (P, U_syn, x) with P over G U_syn. (i) Given the other rules, the clause at k = 1 gives every k, and the clause at (1, j) follows from Inv of c_j : ⟦D¹ ⊗ Dʲ⟧ → I ⊗ ⟦Dʲ⟧ (`reviews/cells-of-structures-design-check-2026-12-23.md` §§1.1–1.2). These derivations use only rules that §62 gives in Gl^{(J)}, so they hold for every last structure, whatever its glued value. (ii) c_j is a map between closed shapes. Its source is (Q_C, ⟦Q⟧, the canonical map), and its target is componentwise with (G2). The syntactic part is the rule. The C-part is Steiner's theorem: the Gray tensor of two globes is free on its basis, with one top cell. It is a map of Gl because (G2) ∘ (e_I ⊗ e_{Dʲ}) and G(c_syn) ∘ e_Q agree on each generator (a, b). Inv is componentwise, so c_j is invertible in Gl^{(J)}. Coinductive objects are not covered by the clause, so they need no row | yes: shapes are constant diagrams, and the same reduction runs in each C^{(J)} |
| Fib(X): E, p, α, o, ℓ, c, Inv(P), with P : α ↓ E → M [2026-12-23, read] | T E, α ↓ E and M are limits by the lax cotensors [⟦D¹⟧, –] and [⟦D²⟧, –], so they are componentwise by (G1). P is componentwise, and Inv(P) is componentwise. Hence a glued fibration consists of three things: an ℓ-fibration in C, an ℓ-fibration in 𝒮, and a structure map ψ : E_C → φ* G E_syn over X_C that commutes with α up to the invertible cell that a map of Gl carries. That cell is the statement that ψ is a map of fibrations. This is the form of `canonicity-descent-and-image.md` §1.1 ("fibrations in Gl are componentwise") with the ℓ-entries in place of the algebra entries. That any two elements are joined is a derivation in the kernel (`fibrations-by-lifts.md` §2), so it needs no row | yes, by Theorem R §4.9′ (a) in C^{(J)}, and pointwise in 𝒮^{(J)} |
| **(effective)**, as on the sheet after PRs 3389 and 3395: a fibration structure on G_T(h) → S and Inv of the ends | `descent-single-rule-soundness.md` §3: G_T(h) is a pushout of a pullback, so componentwise. The fibration structure is that of each component, by (effective) in C^{(J)} and in 𝒮, and λ = Φ(ψ₀, ψ₁, σ) preserves lifts. Inv is componentwise. (universal), (glue-tr), (C2), v = −, (DESC) and (DESC-maps) are derived terms and need no row. Read (`reviews/descent-single-rule-soundness-check-2026-12-23.md`) | yes |

**M-2, second reading** (2026-12-23, by this section's author; the first is in `reviews/pr-3639-rows-check-2026-12-23.md`). M-2 holds. Δ^J has these entries:
- the transitions X_j → X_k, which end in a carrier and start from one, so they are allowed in either kind;
- the cells of type ≡ for the squares and cubes of J;
- the entries of Δ at each vertex;
- their naturality cells along each arrow, with the same source as the entry at the source vertex.

So Δ^J is first or last exactly when Δ is. The value at j of a nested covariant expression is the finite limit over j/J, which is covariant in the X_k. For a source X.N it is N_j ↓ X_j (or X_j ↓ N_j), which is (N_j ↓ P_j) ×_{P_j} X_j, a base change along the free fibration: [⟦D¹⟧, P] is a cotensor, computed pointwise (S126). J has to be finite, as it is for Theorem R.

**What else rested on the old "pointwise in 𝒮^{(J)}".** I went through the rows of this table:
- *Fixed by M-2:* first and last structures, Img (a first structure), Core, and (cells), which goes through the last row.
- *Not affected:* finite limits, residuals and Fib(X), since finite limits over u/J are all that 𝒮^{(J)} needs for them; colimits, by the finite Lan; and G_T(h) in (effective), a pushout of a pullback, which is pointwise in 𝒮^{(J)}, since colimits of strong diagrams are computed vertexwise.

No other row used the claim.

### 62.3 H4′(b) and the coherence rule in Gl^{(J)}

*Since PR 3488 the (nat) row in Gl^{(J)} is `contraction-nat-metatheory.md` §3: the Yoneda package of its §2, with H4′(b) below. (tensor) is `shape-form-metatheory.md` §3.*

- **H4′(b).** Each source and target is a functor of the structure so far on strong morphisms, pointwise in Gl^{(J)}.
  - Limits and linear sources (X, N ↓ X and X ↓ N, which are N ×_P X at a free fibration, and ⊗ with an object over Γ) are finite and componentwise, or componentwise with (G2), so they are pointwise.
  - A nested first expression is relative, by the first-structure row as repaired (G-1), and pointwise by its face clause.
  - A nested last expression is pointwise by the last-structure row. Its C-part P is computed in the slice over G^{(J)}U_syn, and j* preserves it.
  - Functoriality on strong morphisms is that of each component, with the structure maps natural by (G1) and (G2).
- **The coherence rule (P1 in Gl^{(J)}).** The filler space of a pasting context in Gl^{(J)} is the fibre of the C^{(J)}-filler space over G of the syntactic filler. The space is a pullback, so it needs two contractible pieces (G-2):
  - the syntactic filler space Fill_syn, by P1 in 𝒮. The rule gives only existence; contractibility is the syntactic P1, which is `theorem-r-proof.md` P1 read in the syntactic model;
  - the C^{(J)}-filler space relative to it, by P1 in C^{(J)}, relative form. At ≡-variables H6b is used, and it holds in Gl (§46.3 step 1).

### 62.4 H5 and the result

- **H5 holds in Gl^{(J)}**: initial models exist, with contractible mapping spaces (§62.2, first structures).
- **H3 holds in Gl^{(J)}** for the present list (§62.2), with H4′(b) and P1 (§62.3).
- So the relative form of Theorem R in Gl (`theorem-r-proof.md` §0) applies to the present kernel. With canonicity §§1–15 (read in `reviews/canonicity-first-last-structures-check-2026-12-23.md`), conservativity over CaTT (`theorem-r-proof.md` §S.6 item 2) has no input left that is unwritten.

**Where the argument is thinnest, for a reader.**
1. Last structures in Gl^{(J)}: that j_! lifts to structures. *Settled by the check:* only the lax comparison j_! S → S j_! is needed. "Commutes up to the finite copower" is stronger, and it fails for constant parts. The comparison holds for residuals, because the image of a cosieve is upward closed.
2. Residuals in Gl^{(J)}: that the three-piece pullback is the residual. *Checked through mapping spaces* in the review.
3. Descent: that the mixed leg's (DESC-maps) in C^{(J)} is natural in J, by Theorem R's row 12 in C^{(J)} (§4.9 (c), (d)). *Accepted by the check as a citation.*

**Read** (`reviews/kernel-soundness-62-t5-check-2026-12-23.md`, PR 3206): the conclusion stands. G-1 (first structures relative) and G-2 (Fill_syn contractible by P1 in 𝒮) are applied above.

**Rules added since (2026-12-23).** The clause for k-cells into a limit, Fib(X) in the ℓ-form, and descent as (universal) and (effective) have their rows in §62.2, read (`reviews/t5-rows-for-new-rules-check-2026-12-23.md`), with T-1 to T-3 applied. They were written by "Review the conservativity reduction proof" and are folded in with this section's author's agreement. Their shared lemma (L^Gl(h) is componentwise) and their thinnest points are in `t5-rows-for-new-rules.md`. With them, the conclusion of §62.4 covers the present sheet. Under S115 (descent as the single rule (effective)⁺), the rows for (universal) and for v = − are derived, and only Rows 1, 2 and 4 are inputs. Row 4 uses (effective) in 𝒮 and the Theorem of `descent-comparison-form.md` §3 in C^{(J)}, a statement about C. It does not use (universal) as a rule.
