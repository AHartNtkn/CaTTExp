# Check of Theorem GT: (OBJ-gap) and the (GLB) form of (GRPD-intro)

*2026-12-22, ledger S90, S78. By "Check the strict inner interchange proof", at the coordinator's request. Subject: `grpd-k-cotensor-check-2026-12-22.md` §§2–4 (PR 2302). By hand, argument level. I = ⟦D¹⟧. A cell (W, ⟦Dᵏ⟧, V ▸ S) has its slot between W and V. "Vertical" is as there: sent to an `inv` cell by p : S → B. T0, T1 are those of `k-core-theorem.md` §1.*

## Verdict

**The theorem is right, and neither (OBJ-gap) nor (GRPD-intro) with (GLB) has to be a rule.** One step, (S1), was left open there. It is needed for generic n, and I could not take it as routine. §§2 and 3 give proofs of both uses that do not need it.

| Point | Result |
|---|---|
| Base case k = 1, step k − 1 ⟹ k | Correct, given (S1) (§1) |
| (S1), shapes 𝔻_n for generic n | **A real gap.** Avoided for (OBJ-gap) (§2) and for the absolute (GLB) form (§3). Still needed for the *relative* (GLB) form |
| (S2) | Harmless (§1) |
| (OBJ-gap), every k ≥ 2 | **Derived** (§2) |
| (GRPD-intro) with (GLB), every k ≥ 1; the k-test on globes | **Derived** (§3), by a shorter route through homs |
| Circularity | **None** (§4) |
| Generic groupoid points | Fine (§4) |
| "(K1) needs (GLB) at k ≥ 2" (§4 there) | True of `k-core-closure.md`. No longer true of the k-cores: `k-core-theorem.md` uses T1 instead |

§§2 and 3 are new, so they need a second reading before the clauses are dropped.

## 1. The proof as written

*Base case.* Steps 1–4 are correct.
- The components of sq(t; a, b) are vertical, because p t is `inv`, so it has the mark.
- g♯ is ps, because it comes from the product. This is what (INV-pt) needs.
- At a generic point v of V, g♯ is h t(–, v), a 1-globe with U = ⊤.
- Step 4 uses uniqueness in (×-out) for maps I × V → Z. It moves the cylinder from V ⊗ I to I ⊗ V. Correct.

*Step.* Correct.
- The ends of α ∘ q are degenerate (k − 1)-cells. This needs k − 1 ≥ 1, which holds.
- p α ≅ β σ_k, and σ_k q factors through I ⊗ Dᵏ⁻². So α′ is vertical over T.
- The base object changes from B to T at each step. So the theorem must be proved for all p at once, by induction on the numeral k. It is stated that way.

*(S2).* The composite Dᵏ → I ⊗ Dᵏ⁻¹ → Dᵏ sends the top cell to e_k with unit whiskers. Both are cells of ⟦Dᵏ⟧ with full support, so coherences join them, level by level, for each numeral k.

*(S1).* The hypothesis is about globes of generic dimension n. The step from "all globes of dimension ≥ k go to `inv` cells" to "the cell (U ⊗ 𝔻_m, ⟦Dʲ⟧, 𝔻_n ⊗ U′) goes to an `inv` cell" is an induction on m and n. The review says that 𝔻_{n+1} ≃ Σ𝔻_n carries it, with FULL over ℕ. Two things are missing:
- Σ𝔻_n is a quotient of 𝔻_n ⊗ I. In (⟦Dʲ⟧, 𝔻_n ⊗ I ▸ Z) the slot and the new I are not adjacent. So the step does not produce a cell at one slot. It changes the target from Z to Z/I, and then the statement carried by FULL is no longer about a fixed object.
- On the left the step raises j. Then j is generic too, and (LIFT-inv) would be used at a slot of generic dimension.

The first is repaired in §2, Lemma 2. The second I have not settled, and §§2–3 avoid it.

## 2. (OBJ-gap) without (S1)

> **Theorem GT′.** Let k ≥ 1, h : S → Z, p : S → B. If h sends every vertical cell (W, ⟦Dᵏ⟧ ▸ S) to an `inv` cell, for every W, then it sends every vertical cell (⟦Dᵏ⟧, V ▸ S) to an `inv` cell, for every V.

The hypothesis is stronger than GT's: every W, and not only globes. For (OBJ-gap) it is what one has.

**Lemma 1 (from the last gap to cubes).** *Let 𝔼 → ℕ be the INIT family of cubes, 𝔼₀ = ⊤ and 𝔼_{i+1} = I ⊗ 𝔼_i. Under the hypothesis, h sends every vertical cell (X, ⟦Dᵏ⟧, 𝔼_i ▸ S) to an `inv` cell, for every X and generic i.*

*Proof.* The vertical cells of this shape are classified by a limit 𝒱_i, a family over ℕ, since S and B are fixed. The claim is a mark on one universal cell over 𝒱_i. So FULL over ℕ carries it, and ℕ-recursion proves it.
- i = 0 is the hypothesis.
- i + 1: the cell is (X, ⟦Dᵏ⟧, I ⊗ 𝔼_i ▸ S). Now I is next to the slot. By (LIFT-inv) it is enough to look at the two ends of I, which is the claim at i, and at the top cell of Dᵏ ⊗ I, a cell (X, ⟦Dᵏ⁺¹⟧, 𝔼_i ▸ S).
- That cell is vertical. By T0 its image is a component of the image of a cell (X ⊗ I, ⟦Dᵏ⟧, 𝔼_i ▸ S), so it is `inv` by the claim at i. T0 changes only what is left of the slot, and X is arbitrary. ∎

**Lemma 2 (from cubes to globes on the right).** *The same for (X, ⟦Dᵏ⟧, 𝔻_n ⊗ 𝔼_i ▸ S), for generic n and i.*

*Proof.* ℕ-recursion on n, for all i at once: the claim at n is a mark over the family (𝒱_{n,i})_i.
- n = 0 is Lemma 1.
- n + 1: 𝔻_{n+1} ⊗ 𝔼_i is 𝔻_n ⊗ I ⊗ 𝔼_i with its ends collapsed. At the two poles the cell is one of Lemma 1. On the rest it is a cell (X, ⟦Dᵏ⟧, 𝔻_n ⊗ 𝔼_{i+1} ▸ S), the claim at n. ∎

So the target never changes. The cubes on the right absorb the extra copies of I.

**Proof of GT′.** Induction on the numeral k, for all S, Z, B.

*k = 1.* This is the base case of GT. The premise of (MIX-intro) with (GLB) asks for cells (X, ⟦D²⟧, 𝔻_n ⊗ U′ ▸ S). U′ moves to the left by the source clause for `grpd_1` and (×-out). By T0 and Lemma 2 at i = 0 the image is `inv`. The rest is as in §1.

*k − 1 ⟹ k.* Take S′ := I\S, Z′ := I\Z, T and α′ as in GT. The step from α to α′ and back is as there. What has to be shown is that h′ and p′ satisfy the hypothesis at k − 1, for every W.

Let γ : (W, ⟦Dᵏ⁻¹⟧ ▸ I\S) be vertical over T. As a map it is I ⊗ W ⊗ Dᵏ⁻¹ → S. W stands between I and the slot, so the component at e is not a cell at one slot. Use points instead.
1. Let M := C_{k−1}S ×_{C_{k−1}B} C_{k−2}B, the vertical (k − 1)-cells of S. Then γ is a map γ̂ : I ⊗ W → M.
2. Let J := M ×_{C_{k−1}Z} C_{k−2}Z → M, the vertical cells whose h-image is degenerate. It is monic (`collage-rule.md` Prop. 3, step 2).
3. *J → M is fully faithful.* A map V ⊗ I → M with ends in J is a vertical (k − 1)-cell of 𝒦(V ⊗ I, S) whose h-image is `inv` at both ends. Its interchanger with I is a vertical cell (V, ⟦Dᵏ⟧ ▸ S), so its h-image is `inv` by the hypothesis at k. By (LIFT-inv) the h-image of the whole cell is `inv`, so the map lifts to J. A mono with a section is an equivalence.
4. Let F := Full(M; m. (J_m → ⊤) inv). J → M factors through F. J → F is fully faithful by 3, and a generic point of F lifts to J by the definition of F. So J ≃ F by (EQ-pt).
5. *γ̂ factors through F.* A generic point of I ⊗ W lies over a point of I, and Core(I) ≃ ⊤ ⊔ ⊤. The fibres of I ⊗ W → I over 0 and 1 are W (DESC-univ, since the points 0 and 1 are fibrations over I). So the point lies in {0} ⊗ W or {1} ⊗ W. There γ is `inv`, because it is vertical over S × S. So the point satisfies the test. Use (FULL-uni).
6. So h γ is a degenerate cell of 𝒦(I ⊗ W, Z), up to an `inv` cell. Transposed, h′γ is degenerate in 𝒦(W, I\Z), so it is `inv` by (S-conj). ∎

> **Corollary (OBJ-gap).** If C is `grpd_k`, every cell (X, ⟦Dʲ⟧, X′ ▸ C) with j ≥ k is `inv`.

*Proof.* X\C has the datum, since X\[⟦Dᵏ⟧, C] ≃ [⟦Dᵏ⟧, X\C]. So let X = ⊤. For j = k use GT′ with h := 1_C, B := ⊤: the hypothesis is the use rule at level k in the last gap, for every W, which is Lemma U of `grpd-k-cotensor.md`. For j > k use the same at j, with the use rule at j from T0. ∎

*Why this ends.* Full faithfulness of J → M is tested with I on the right, next to the slot. (EQ-pt) then makes J a full sub-object, which points decide, and points do not see on which side I stands.

## 3. The (GLB) form without (S1)

> **Proposition.** Let k ≥ 1 and h : S → Z. If h sends every level-k cell of 𝒦(U ⊗ 𝔻_n, S) to an `inv` cell, for U `grpd_1` and n generic, then H_k(h).

*Proof.* Induction on the numeral k.

*k = 1.* Let φ : Z ⊗ I → ΣZ, and t := φ ∘ (h ⊗ I) : (S, I ▸ ΣZ). By (MIX-refl) it is enough that t has mix(S | I). Use (MIX-intro) with (GLB). For a : (U ⊗ 𝔻_n, I ▸ S) and b : (I, 𝔻_{n′} ⊗ U′ ▸ I), sq(t; a, b) is a Gray cell with the factor h a. That is `inv` by hypothesis, so sq(t; a, b) is `inv` by (INV-fac).

*k ≥ 2.* By T1 it is enough that Hom_S(s, s′) → Hom_Z(h s, h s′) satisfies H_{k−1} at generic points. A level-(k − 1) cell of 𝒦(U ⊗ 𝔻_n, Hom_S(s, s′)) is a level-k cell of 𝒦(U ⊗ 𝔻_n, S) with constant ends. So its image is `inv` in Z, and in Hom_Z by (LIFT-inv). Use the induction hypothesis. ∎

- With h := 1_C this is (GRPD-intro) with (GLB), at every k ≥ 1. In general it is the k-test on globes.
- The parameter U ⊗ 𝔻_n is never taken apart, so no induction on n is needed.
- (GLB) stays primitive in (MIX-intro) only, as the review says.

**The relative form,** (GRPD-intro-rel) with (GLB), is not covered: T1 is about cells with no condition over B. For it GT as written is the proof, and (S1) is needed. It is used for the low cores (`low-cores-higher-cuts.md` §5.1), and not in `k-core-theorem.md`.

## 4. Circularity and points

| | Uses | Does not use |
|---|---|---|
| GT, GT′ | (MIX-intro) with (GLB), (MIX-iso) as repaired, (×-out), the source clause, (INV-pt), (EQ-pt), FULL at points, Core(I), INIT for 𝔼 and 𝔻, DESC-univ | the k-core theorem, closure of the k-test, `grpd_j` for j ≥ 2, (OBJ-gap), SUB |
| §3 | (MIX-intro) with (GLB), (MIX-refl), T1, so (Det), (Det°), (G-abs), DESC, Core, and inputs 2 and 3 of `k-core-theorem.md` §6 | the same |
| `k-core-theorem.md` | T0, T1, (EQ-pt), … | (OBJ-gap), and (GLB) in any form |

- *Does `k-core-theorem.md` use (GLB) through (MIX-intro)?* Lemma 2 at k = 2 uses (MIX-intro) for a map that passes H_1. There the squares are `inv` for every X, by the argument of §3, so the globe restriction is not used.
- *Does it use (OBJ-gap)?* Its (tail) is stated and used at the last gap only. By the corollary, T_k(Y) now has the inner gaps too.
- *Order.* Rules; Core and its rules; (INV-pt), (Det); T0, T1; then GT′ and §3 on one side, the k-core theorem on the other. Neither side uses the other.
- *`grpd_1`* is used for U, U′ and Core only, and at k = 1 the gap reading was derived before.

*Generic groupoid points.* GT is used at a generic point in three places: v in the base case, and in §2 the points of F and of I ⊗ W. Each is a variable x : ⊤ → – in the context, and nothing assumes it closed. (FULL-uni), (INV-pt) and (EQ-pt) are all stated for such points. No step of §2 needs the statement at a map U → S from a groupoid U. *(Corrected 2026-12-22: this said that such a statement follows by substitution. It does not. It needs (G-abs), see `k-core-theorem-check-2026-12-22.md` K1.)* §3 needs it, inside T1, where (Det) gets it from (G-abs).

## 5. Items and owners

| Item | Owner |
|---|---|
| Second reading of §2 (GT′) and §3 | coordinator to assign |
| (S1) at generic n, now needed for the relative (GLB) form only | "Verify coherence for homwise Steiner diagrams", as before |
| Record items G and H as derived, once §§2–3 are read | "Derive groupoid marks from the core" |
| Drop (OBJ-gap) and the (GLB) form of (GRPD-intro) from the K_A rule list, at the same time | "Get the groupoid core by comprehension" |
