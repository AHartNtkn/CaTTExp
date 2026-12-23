# What carries over of the kernel derivation of universality

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked. The source is `conjectures/answered/universality-from-descent-kernel-2026-12-23.md` (cited as K below), which derives C2 and (DESC-univ) in the old kernel, set B without (DESC-univ). The new form has two parts:*
- *A fibration is (E, p, α, the invertible unit cell, and one explicit cell α ∘ Tα ⇒ α ∘ μ required to be invertible), where T is the lax comma p ↓ X (`cocart-as-comma-algebras.md`, `reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3).*
- *Descent glues objects along invertible comparisons, and nothing more.*

## 0. Answer

**Not for free.** §§6–7 of K carry over, and so do all the transport facts, which become easier because α is a map. But K needs three inputs that "gluing objects along invertible comparisons" does not give.

- **(N1) Descent at one unmarked arrow.** The cylinder encoding (1) of K §1: fibrations over S ⊗ I with both ends fixed are the same as *arbitrary* maps between the end fibrations. K uses this for the pushout case of universality, and §§6–7 depend on it.
- **(N2) The collage presentation (COLL).** T ≃ K(H_T) and H ≃ H_{K(H)} (K §2). In the old kernel it was proved by lax descent over the presented collage and its marked attachments, together with (EQ-pt), FULL and the comma certificates. It is a statement of the same kind as (coll) (`pushout-homs-operation.md`). In fact (coll) follows from (COLL), see §3.
- **(N3) The α-lift is cocartesian, in the kernel.** That is K's (5) = (tr-lift⁺): factorisation through λ := α(e, u) ∘ (unit) is unique, with comparisons. Semantically this is the "algebra ⇒ fibration" half of `cocart-as-comma-algebras.md` §3, a model argument through Gepner–Heine 4.4.3. A kernel derivation from α and its two cells is not written. At dimension ≥ 2 the KZ argument fails (§2.2 there), so it is not formal.

With N1–N3 added, every step goes through and descent needs no separate universality rule.

## 1. Step by step

| K | What it uses | In the new form |
|---|---|---|
| §1, cores glue over a pseudo pushout | (DESC₀) on objects, (DESC_{k+1}) on invertible data, (LIFT-inv) | ✓ this is exactly the new descent |
| §1, identification (1): Map_{/S}(X, Y) ≃ fibre of F(S ⊗ I) → F(S)² | descent at **one unmarked arrow**, so with a non-invertible comparison | ✗ **N1** |
| §1, (tr-nat) for the base-change comparisons | naturality of transport | ✓ α is a map over X, and pullback of the comma is the comma of the pullback |
| §1, total space of a pushout is the pushout of the totals | (1) at Y = S × Z | ✓ given N1 |
| §2, T_X as right adjoint to evaluation at 1 | negative (DESC₀); directed Yoneda (DJ-sec, DJ-uni) with parameter; cartesian (tr-lift) | descent at sign −: ✓ if the new descent has both variances. Directed Yoneda: ✓, because p ↓ X is the free algebra, so pseudo-morphisms T(A) → E are maps A → E over X. (tr-lift): **N3** |
| §2, (COLL) and the cylinder calculation (3) | (COLL); the comma calculation of homs and actions | **N2**. The comma calculation (comma is cartesian over its first input, cocartesian over its second) needs the algebra structures on the two projections of the lax comma: the free algebra and its dual. ✓ |
| §3, the lifting fact (5) | (tr-lift), (tr-mark), (tr-comp), (LIFT-inv) | **N3**. (tr-comp) ✓ from the explicit invertible cell α Tα ⇒ α μ |
| §3, factorisation (6) of the universal crossing | (5) over the parameter H | ✓ given N3. The lift is α applied to a family, so it is natural in H with no choice |
| §4, Lemma N (naturality of distinguished lifts) | the naturality clause of (tr-mark), (tr-cc) | ✓ **and simpler.** N_λ(z) is α applied to the naturality cell of (e, u) in p ↓ X. That cell is built from N_u(z) and an identity, and α sends invertible cells to invertible cells. The certificate argument K gives is not needed |
| §4, (INV-fac), invertibility of d_z via (tr-cc) | (tr-cc): a lift over an identity is invertible | ✓ from the unit cell α η ≅ 1 together with N3's uniqueness |
| §4, the pushout M and the collapse test | path induction on ≡, pushouts | ✓ no fibrations |
| §4, the map out of P through K(H) | (COLL) | **N2** |
| §5 (not needed for (DESC-univ)) | the family test (GLB), a suspension presentation, (PS-fac), inner interchange | not carried over; this is the fibrewise form of C2. (GLB) has left the kernel. The suspension step is the hom computation of (susp) |
| §6, epimorphisms | formal closure; §4 at the base-changed fibration | ✓ pullback of an algebra is an algebra |
| §7, (DESC-univ) | §1, §6, (DESC₀), (tr-comp) with the inverse cell, (tr-nat) | ✓ given N1. Transport along an invertible cell is an equivalence by the invertible cell α Tα ⇒ α μ and the unit |

## 2. What the new descent would have to contain

The smallest change that makes K go through is to let descent glue along **one directed comparison at an unmarked arrow of the index**. Concretely: fibrations over S ⊗ I from (X, Y over S, any map f : X → Y over S), with the two ends identified. This is the prompt's Axiom 3. It is a gluing of objects in which one comparison is a map and not an equivalence. N1 is then a rule, and §§1, 6 and 7 follow.

N2 and N3 are then lemmas to prove in the new kernel:
- **N3** from α and its two cells, by induction on the level, using the comma's hom formula. That this is not formal at dimension 2 (no KZ) is the main risk.
- **N2** from N1 applied to the presented collage, plus localisation at the two families of fillers. Localisation is a finite pushout (`pushout-homs-operation.md` §1).

## 3. (coll) and (J2)

- **(coll) follows from (COLL).** For χ : A → I and f : A₁ → Y, the pushout A ⊔_{A₁} Y is K(L), with L the composite bimodule: glue (2)'s presentation along f. So H_C ≃ H_{K(L)} ≃ L by the second half of (COLL), which is (coll). So if N1 and N2 are in, (coll) is a lemma and should not be its own operation.
- **(J2), the homs of a join (a general pushout).** Encode–decode glues a family of codes over the pushout, which needs only gluing objects ✓, and transports along paths ✓. Then it identifies the total space of that family with a pushout of total spaces, which is universality for a pseudo pushout. That is K §1, and so it needs **N1**, or all-map descent, which the new form leaves out. With objects plus invertible comparisons alone, (J2) does not go through. With N1 it does, and nothing else from K is needed for (J2).

## 4. After the independent check of K (`reviews/universality-from-descent-kernel-check-2026-12-23.md`)

How each finding stands in the new form:
- **F4: §4 needs P ≃ K(H_P), i.e. (COLL′).** In the old kernel (COLL′) rested on FULL, (G-abs) and (EQ-pt). That is N2 above. In the new kernel (EQ-pt) is replaced by (E′) ⟺ (gen) (`core-and-points-operations.md` §2A), and FULL by (img). So N2 must be re-proved from N1, (gen) and the finite-pushout localisation. **Owner: this thread.** It is the next item after N3.
- **F5: Lemma N is a Dist certificate with a test at points.** In the new form it is replaced: N_λ(z) is α applied to a naturality cell of p ↓ X built from N_u(z), and α preserves invertible cells (§1 table). No test at points is used.
- **The lifting fact (5), and F3 (Dist is closed under composites).** Both follow from `alpha-lift-cocartesian.md`: the Lemma for (5), and its §3 for composites. With that, no Dist type is needed.
- **F6: ΣDⁿ as the quotient of the Gray cylinder (K §6).** The Steiner computation of `reviews/core-and-points-operations-s1-2-check-2026-12-23.md` §1 covers it: the (−1)ᵏ terms lie in Dⁿ ⊗ ∂I and are collapsed. In the kernel this is the defining pushout of Dⁿ⁺¹, so nothing is cited beyond the presentation.
- **K's dependency check** should list (COLL′) and, through it, what (COLL′) uses. The researcher's file is filed as answered and stays unedited, so the correction is recorded here.
