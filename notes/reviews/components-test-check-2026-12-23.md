# Check of the components test, and one order for (EQ-pt), (OBJ-gap) and `tgt`

*2026-12-23, ledger S90(o), E32. By "Check the strict inner interchange proof", at the coordinator's request. Subject: `notes/components-test.md` (PR 2505), with the order of `inner-gap-without-globes.md` (PR 2500), `eq-pt-derivation.md` and GT′ (`globe-test-gt-check-2026-12-22.md`). By hand, argument level. §§2–4 contain new proofs, read in `inner-gap-and-cart-check-2026-12-23.md` §6: they hold, and its R1 is applied in step 3. I = ⟦D¹⟧. (X, ⟦Dʲ⟧, Y ▸ Z) has its slot between X and Y.*

## 0. Verdict

**Theorem C holds. `tgt` at every (p, q) follows for an absolute `grpd_{p+q}` target. But `tgt` cannot be dropped at (1, 1) together with the cut of (GLB) to its left-hand finite form: then the derivations go round in a circle.**

| Point | Result |
|---|---|
| Theorem C, parameter on the left | Correct (§1) |
| Mirror C°, parameter on the right | The proof "by the dual" is not available: no duality of the kernel reverses ⊗. **Proved here another way**, for B = ⊤ (§2) |
| Corollary `tgt`, absolute | Correct with §2. The absolute case is all that the evidence form states |
| Corollary `tgt` over a general B | Rests on GT′, so on (GLB) with generic globes on the right. Without them it holds when Z itself is `grpd_N` for some numeral N (§5) |
| Grades at `collage-rule.md` §8.3 | (1, 1) at both places, steps 2 and 4. Both can go (§3) |
| Circularity | (EQ-pt) uses `tgt` at (1, 1), for the connections of I. No note lists this. §4 gives two orders without a circle |

## 1. Theorem C

- *Step 1.* As in the derivation of (INV-pt). Correct.
- *Step 2, adjacency.* c(a, –) is a cell (Q, I, ⟦Dʳ⟧, Y ▸ Z), and I stands next to the slot. So (LIFT-inv) applies, with the two ends and the top cell c′ of I ⊗ ⟦Dʳ⟧.
- *Step 2, the bound.* The component of c′ at an s-globe of Q is the image of e_s ⊗ e₁ ⊗ e_r. It is the component of c at an (s + 1)-globe of P. For c′ one needs r + 1 + s < N, and for c one has r + (s + 1) < N. The same bound.
- *The atoms (§2 of the note).* Correct. The two cells have faces with different pastings, so the comparison is an `inv` cylinder of coherences, and (S-conj) moves the mark.
- *The induction.* N − r is a closed numeral, and P changes to Q, which is a term of the same context. So the evidence given to (EQ-pt) is complete at each step, and there is no recursion inside a premise.
- *Base.* r = N is the use rule at level N with arbitrary P and Y. For B = ⊤ that is (OBJ-gap).

In the corollary:
- the bounds are right: s + 1 < p for A's datum, and l + 1 < p + q − (s + 1) ≤ q for W's;
- only Lemma M (⇐) is used, which is (MIX-intro), and not (×-out).

## 2. The mirror C°

**The gap.** The note takes "the dual that reverses the order of ⊗". The kernel's total duality D keeps the order of ⊗. The mirror of chapter 8 acts on the rows (spec §8.7) and is not a symmetry of descent, fibrations or (EQ-pt). (EQ-pt) is stated with [I, –], where arrows are maps V ⊗ I → Y. In (⟦Dʳ⟧, V, I ▸ Z) the slot and I are not adjacent, so step 2 does not carry over.

**Theorem C°.** *Let N ≥ r ≥ 1, let Z be `grpd_N`, and let c : (⟦Dʳ⟧, Y ▸ Z) be a cell whose components at generic s-globes of Y are `inv` for r + s < N. Then c is `inv`.*

*Proof.* By induction on the numeral N − r, for all Z and Y. Notation of `inner-gap-without-globes.md` §1: Map(W, D_jZ) = Map(⟦Dʲ⟧ ⊗ W, Z).

*r = N.* This is (OBJ-gap).

*r < N.* Let ĉ : Y → D_rZ be the transpose, J := Y ×_{D_rZ} D_{r−1}Z, and v : J → Y. A map h into Y lifts to J exactly when c(–, h) is `inv`, and v is monic. Points lift, by s = 0. It remains to see that v is fully faithful.
1. The comparison [I, J] → v ↓ v is a map of commas. As in A(k) of the inner-gap note, (Det) and (Det°) reduce it to homs at generic points y₀, y₁ of J. So we need Hom_J(y₀, y₁) → H to be `inv`, with H := Hom_Y(v y₀, v y₁).
2. The images of y₀, y₁ in D_rZ are degenerate. Let K := Hom_Z(x₀, z₁), for their 0-source x₀ and 0-target z₁. By Lemma 3 there, Hom_J(y₀, y₁) → H is the pullback of the degeneracy I\(D_{r−2}K) → I\(D_{r−1}K) along H → I\(D_{r−1}K). At r = 1 it is the pullback of K → I\K.
3. So it is enough that the cell d : (⟦Dʳ⁻¹⟧, I ⊗ H ▸ K) given by c is `inv`. At r = 1 the cell is (I, H ▸ K), and one goes to step 4 directly. For r ≥ 2, I is next to the slot. The two ends are degenerate, because the images of y₀ and y₁ are. Relative to (Dʳ⁻² ⊗ I) ∪ (Dʳ⁻¹ ⊗ ∂I), the only other generator of Dʳ⁻¹ ⊗ I is e_{r−1} ⊗ e, of dimension r. So the obstruction to lifting d through I\(D_{r−2}K) is one r-cell over H, the interchanger, and by (LIFT-inv) d is `inv` once it is.
4. The interchanger is a cell c° : (⟦Dʳ⟧, H ▸ K). K is `grpd_{N−1}`. An s-globe of H is an (s + 1)-globe of Y with constant ends. The component of c° at it is the component of c there, read in the hom. That is `inv` when r + s + 1 < N, which is r + s < N − 1. So c° is `inv` by the induction hypothesis at (N − 1, r).
5. So Hom_J(y₀, y₁) → H has a section, and it is monic, so it is `inv`. (EQ-pt) makes v `inv`, and 1_Y lifts. ∎

Here the bound N drops, through the homs of Z, and in Theorem C the level r rises.

I also read Lemmas 1–3 and A(k − 1) ⟹ A(k) of the inner-gap note, since this proof uses them. I found no error. The three points of its §7 hold:
- R sends the lift e → g e to an identity, and (DESC₁) over I is tested at the two vertices, so two vertices are enough;
- the first coordinate is constant along the lifts, so under Lemma 1 it is the coordinate of the part over 1;
- ⟦Dᵏ⟧ is ⟦Dᵏ⁻¹⟧ ⊗ I collapsed, which puts I next to W, as Lemma 3 needs.

## 3. The inner gaps at k = 1 need neither `tgt` nor (EQ-pt)

**Lemma A1.** *Let C be `grpd_1`. Then every cell (X, ⟦Dʲ⟧, Y ▸ C) with j ≥ 1 is `inv`.*

*Proof.* X\C is `grpd_1`, so take X = ⊤. The object G := D_jC = ⟦Dʲ⟧\C is a left residual of C, so it is `grpd_1` too: a generic arrow of it is a last-gap cell (⟦Dʲ⟧, W, I ▸ C). Let v : D_{j−1}C → G be the degeneracy.
1. A point of G is a j-cell of C at ⊤. It is `inv` at the last gap, so it is joined to the degenerate cell on its source face. So a generic point of G lifts through v.
2. By (G-abs) over G, v has a section up to an `inv` cell. It also has the retraction given by a face. So v is `inv`.
3. So the map Y → G of a cell factors through v, and the cell is `inv`, by (S-conj). ∎

This replaces three uses of the target clause at (1, 1):
- A(1) of the inner-gap note;
- (CORE-tail) at an inner gap (`collage-rule.md` §8.3, steps 2 and 4; spec §6.9);
- use_1 at every gap (`grpd-k-cotensor.md` §9).

It is also needed for the *source* clause when Q is the groupoid block. The factor b : (⟦D¹⟧, Y ▸ W) is then in the first gap, and spec §8.1 reads "use_1" there.

## 4. The order

**The hidden use.** (EQ-pt)'s derivation uses min and max as maps I × I → I: in the certificate for Y → ⊤ (the "minimum connection", `former-certificates.md` §7.1), in the thinness of I, in formula (4) and in Step 5. So does Lemma 1 of the inner-gap note. The connections are multimaps (I, I ▸ I), and they become maps out of the product by (×-out) with mix(I | I). Spec and notes get that mark from the target clause at (1, 1), as I is `grpd_2`. So

    (EQ-pt)  needs  mix(I | I) for the connections  needs  tgt at (1, 1) for Z = I.

- If tgt(1, 1) is derived by (MIX-intro) with use_2 in an inner gap, it needs (OBJ-gap) at k = 2. That needs (EQ-pt), through GT′ or through the inner-gap note. **This is a circle.**
- Today nothing is circular in the rules, because `tgt` is a primitive evidence form at every (p, q), (1, 1) included.
- It becomes circular if `tgt` is removed (the plan of `components-test.md`) and (GLB) is cut to X := U, U ⊗ ΣA on the left (the plan of the inner-gap note).

**Common part.** Each line uses only rules and lines above it.

| | Result | From |
|---|---|---|
| 0 | Primitive rules: limits, rows with (×-out) and marked evaluation, mix evidence `conj` and `cut`, (MIX-intro) with (GLB-Σ) on the left, (S-conj), (LIFT-inv), (LAM-inv), (INV-fac), FULL at points, (G-abs), DESC, (FIB-tr), (tr-lift), INIT | |
| 1 | Core(Y) at the last gap, its `grpd_1` datum; use_k at the last gap | 0 |
| 2 | Lemma A1: use_1 at every gap; (CORE-tail) at inner gaps; the source clause, both blocks | 1, (G-abs) |
| 3 | **mix(I \| I) for the two connections** | see below |
| 4 | certificates of `former-certificates.md` §7, then (EQ-pt) | 0–3 |
| 5 | (INV-pt), then (Det), (Det°) | 4 |
| 6 | A(k) from A(k − 1), starting at Lemma A1; so (OBJ-gap) at every k | 2, 4, 5 |
| 7 | `tgt` at (1, 1) for every Z, by (MIX-intro) with arbitrary X, Y | 6 at k = 2 |
| 8 | Theorem C, and C° of §2 | 4–6 |
| 9 | `tgt` at every (p, q) | 8, Lemma M (⇐) |
| 10 | the graded (×-out), L-×, the k-cores | 9 |

Line 7 is not used in lines 4–6, apart from the instance in line 3. I read the derivations for uses of the target clause and of inner gaps, and the connections are the only one I found.

**Line 3, two ways.**

*(F) Finite.* Take line 3 as primitive: `tgt` at (1, 1), or only its two closed instances, the marks of min and max. Then (GLB) can be (GLB-Σ) on the left, and 𝔻 is not in any rule. Everything else above is derived. So the kernel keeps **two closed marks** in place of a clause about object data.

*(G) Globes.* Keep (GLB) with generic globes on the right, U′ ⊗ 𝔻_n. Then line 3, and `tgt` at (1, 1) for every Z, are derived **before** (EQ-pt):
1. The square is a cell (X, ⟦D²⟧, U′ ⊗ 𝔻_n ▸ Z). By line 2 the slot has the mark against U′, so U′ can be moved to its left.
2. What is left is (X, ⟦D²⟧, 𝔻_n ▸ Z). It is `inv` by Lemmas 1 and 2 of GT′'s proof, at h = 1 and B = ⊤. These use (LIFT-inv), T0, FULL over ℕ and ℕ-recursion, and not (EQ-pt).

GT′ itself uses (EQ-pt) in its last steps, so it stands at line 6. The spec's sentence that (OBJ-gap) at k = 2 gives `tgt` at (1, 1) through (MIX-intro) is right only at line 7.

**Comparison.** With (F) the rules mention no family over ℕ, and one can check the two marks by eye. With (G) no mark on a particular map is primitive, but the premise of (MIX-intro) mentions 𝔻 → ℕ, and the relative forms of §5 are available.

**What may be removed now.** `tgt` at (p, q) ≠ (1, 1), once §2 is read. Then either `tgt` at (1, 1) or the right-hand globes of (GLB), but not both.

## 5. Relative forms

- Spec §9.3 derives the relative use rule rel(p; d; e) "in any gap by GT′". GT′ uses generic globes on the right. So under (F) that reading is lost in general, and rel is for the last gap. The inner-gap note, §6, says that the spec reads rel at the last gap only. Chapter 3 does, but §9.3 does not.
- *It survives under (F) when the source is bounded.* Let p : S → B have the relative `grpd_k` datum, and let S be `grpd_N` for some numeral N. Let θ : (X, ⟦Dᵏ⟧, V ▸ S) have an `inv` image in B. Its components at globes of V are last-gap cells over `inv` cells, so they are `inv` by rel. C° for X\S, which is `grpd_N`, makes θ `inv`.
- In the same way the relative `tgt` holds under (F) when Z is `grpd_N` for some N, of any size.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§2–4 | the coordinator assigns it |
| Derive mix(I \| I) for the connections without `tgt` and without right-hand globes, which would make (F) free of primitive marks | "Check the strict inner interchange proof" |
| Choose (F) or (G) in spec §§3.9, 8.1 and the sheet; drop `tgt` at (p, q) ≠ (1, 1) after the reading; state §9.3's rel at inner gaps to match | "Derive groupoid marks from the core" |
| Replace the target clause by Lemma A1 in spec §6.9 | "Derive groupoid marks from the core" |
