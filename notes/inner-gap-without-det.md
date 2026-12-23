# The inner-gap theorem without (Det): an addendum to `inner-gap-without-globes.md`

*2026-12-23, ledger E28(i). By "Get the groupoid core by comprehension". By hand, argument level, **unchecked**. Reader requested: "Verify the repaired inner interchange proof", the author of the note it amends. I = ⟦D¹⟧. The notation is that of `inner-gap-without-globes.md`: D_jC, σ*, J := D_{k−1}C, F := D_kC, v := σ*.*

## 0. Outcome

The theorem of `inner-gap-without-globes.md` (C `grpd_k`, k ≥ 2 ⟹ every cell (X, ⟦Dʲ⟧, X′ ▸ C) with j ≥ k is `inv`) holds **without (Det), (Det°) and (G-abs)**. The one use of (Det) and (Det°) in its §4, step "Full faithfulness", is replaced by the method of `conjectures/answered/g-abs-fixed-marks.md` §2 (read in `reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md`): compute the comparison over the cores with both endpoints varying, then extend by Lemmas D⁻ and D⁺ (`rule-replacements.md` B.2). A(1), the other (G-abs) use there, is already replaced by Lemma GM (`g-abs-uses.md` §3).

*Used:* (EQ-pt) (with GM), D⁻, D⁺, the test of cells over a groupoid (`g-abs-uses.md` §5, Corollary 2), T2 in its cell form, (GRPD-intro), A(j) for j < k (the induction), Lemmas 1–3 of the amended note. *Not used:* (G-abs), (Det), (Det°), (W), (INV-grpd).

## 1. The replaced step

In A(k − 1) ⟹ A(k), (EQ-pt) is applied to v : J → F. The points are as before. What is to be shown is that

    Δ : [I, J] → (J × J) ×_{F × F} [I, F] = v ↓ v

is `inv`. Both sides are commas. Over the target copy of J both are cocartesian, and over the source copy both are cartesian (`k-core-inputs.md` Lemma 1). Δ is the map of commas induced by (v, v), so it preserves both structures.

**Step 1: over the cores.** Let U := Core(J) × Core(J), with the two projections u, w : U → J. U is `grpd_1`. Restrict Δ to U.

- *Lemma 3 over U.* Lemmas 2 and 3 of the amended note are stated at points u, v, but their proofs use only maps W → Hom(u, v): DESC-univ for I ⊗ W → I, and Lemma 1 for fibrations over I. They do not use that u and v are points. Read with u, w : U → J and W over U, they give the hom family Hom_F(v u, v w) → U as the fibre product, over U, of the end homs with the **relative** residual I\_U(D^U_{k−1}K_U). Here K_U := Hom_C(x₀, y₁) is the family over U, and D^U_j is the fibrewise cotensor. Likewise, on homs over U, σ* is the relative σ* : D^U_{k−2}K_U → D^U_{k−1}K_U, with identities on the end homs.
- *Relative is absolute over a groupoid.* For X → U, D^U_jX = D_jX ×_{D_jU} U. Since U is `grpd_1`, it is `grpd_j`, and A(j) at U for j ≤ k − 1 gives D_jU ≃ U. That is the induction hypothesis, since j < k. So D^U_jX ≃ D_jX over U, and the relative σ* is the absolute σ* : D_{k−2}K_U → D_{k−1}K_U of the total object K_U. In the same way I\_U X ≃ I\X, by A(1) at U.
- *K_U is `grpd_{k−1}`.* By T2 in its cell form (the test of cells over the groupoid U), H_{k−1}(1_{K_U}) holds if it holds on the fibre at a generic point of U. The fibre is Hom_C(x₀, y₁) at points, and it is `grpd_{k−1}` by the argument of the amended note ("K is `grpd_{k−1}`"). (GRPD-intro) gives the datum.
- So σ* : D_{k−2}K_U → D_{k−1}K_U is `inv` by A(k − 1), and Δ restricted to U is `inv`.

**Step 2: extend to J × J.**
1. *Source.* Restrict the target copy to Core(J). Over the source copy J, both sides are cartesian fibrations, and Δ preserves cartesian cells. Its restriction to Core(J), the core of the base, is Step 1. By Lemma D⁻, Δ is `inv` over J × Core(J).
2. *Target.* Over the target copy J, both sides are cocartesian fibrations, now with the whole source copy in the total. Δ preserves cocartesian cells. Its restriction over Core(J) is point 1. By Lemma D⁺, Δ is `inv`.

So v is fully faithful, and (EQ-pt) makes it `inv`. The rest of A(k − 1) ⟹ A(k), and the proof of the theorem, are unchanged. ∎

## 2. Check hardest

1. Lemmas 2 and 3 over a parameter U: that the identification of the hom family with the relative residual holds as maps over U, at every cell level, and is natural in the relative σ*.
2. D_jU ≃ U for j ≤ k − 1 by A(j) at U. This is the induction at lower k applied to a groupoid, so it is not circular. A(k) at U is **not** used.
3. The order of the two extensions. D⁻ runs over the source with the target already in the core, then D⁺ over the target. Each lemma is stated over a base W with V := Core(W), and is applied here to one copy of J at a time, as in R §2's T1.

## 3. Effect on the (G-abs) list

With this addendum and R §§2–5, the k-cores and (OBJ-k) at every gap need neither (G-abs) nor (Det). The remaining uses are listed in `reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md` and in the message to E28's owner of the same date.
