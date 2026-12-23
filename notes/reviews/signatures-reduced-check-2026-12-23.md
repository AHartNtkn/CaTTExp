# Check of `signatures-reduced.md` (ledger E34)

*2026-12-23, by "Prove the whole kernel sound", the independent reader. Argument level, by hand. Read against `binder-representability.md` Prop. B.1, `reviews/conservativity-reduction-check-2026-12-22.md` §6 (R3), `generic-model-labels.md`, spec §§3, 9.*

## Verdict

**§1 holds, with one point of order that must be made explicit (B1), and one addition to Lemma A for cells (A1).** With B1 the derivation of u and w is not circular. §2 holds for `inv` on operations, `ps` and `mix`. Item 5 of the note's own list (rules that read a label) is checked only for FULL and (CYL-ind), not for (PW) and (T-init). §3.1 and §3.2 hold at the level read here: §3.1's transfor shapes were not checked at every k. Point by point, following the note's §4:

| # | Point | Verdict |
|---|---|---|
| 1 | Lemma A step 1 | **right** |
| 2 | Lemma A for cells | **right, with A1** |
| 3 | Lemma B at limits | **right, with B1 (order of the induction)** |
| 4 | `ps`: ∂^±□_r | right |
| 5 | rules that read a label | partly checked (B3) |
| 6 | §3.1 transfors at every k | not fully checked; the shape is right at k ≤ 2 |
| 7 | §3.2 steps 5 and 6 | right |

## 1. Lemma A

**Step 1.** The composite has two components:
- on the Δ-carriers, the leg L⁺ → L followed by the leg L → L⁺, which is a composite of Δ-model morphisms;
- on Y, the map y_L ∘ r.

At the only new entry y it commutes: (y_L ∘ r) ∘ y_L ≅ y_L, by r ∘ y_L ≅ 1. Δ's entries do not mention Y. So the composite is a Δ⁺-endomorphism of the generic model, and INIT makes it ≅ 1. **Y unbased** is a plain sort, and y : C → Y has a fixed source and a sort as target. The base-part issue of R3 concerned operations *into* targets that contain fixed objects, so it does not arise here. Based sorts of Δ keep their bases, and the generic model of Δ⁺ is computed with them as usual. Right.

**Step 2 and step 3.** Right. β at the model (X, C, 1_C) over Γ, Δ substitutes Δ's variables by themselves, and the bound term y ∘ c becomes c.

**A1 (cells).** For a k-cell γ : c ⇒ c′ whose ends are over Γ, the lift has to have *exactly* those ends. Step 3 gives the comparisons c ≅ y_L⁻¹ ∘ Λ(y ∘ c), but only over Γ, Δ, since they go through β at the variable model. That is not enough to correct the ends over Γ. *Repair:* when c is over Γ, the map y_L ∘ c satisfies the β-equations at every model, because a model morphism commutes with y. So Λ's uniqueness (η / the cone rule's uniqueness at the sort Y) gives Λ(y ∘ c) ≅ y_L ∘ c over Γ. Hence c ≅ y_L⁻¹ ∘ Λ(y ∘ c) over Γ, and the correction is over Γ. At level k the same argument applies to the (k−1)-dimensional ends, by induction. This uses only BREP at a sort, which is allowed.

## 2. Lemma B and the Theorem

**B1 (order: the main point).** At a limit, the proof lifts the vertices and then the cells over the arrows of the diagram. It uses that "rec_X commutes with an arrow of the diagram, since it is a model morphism". That holds for an arrow built from Δ's operations and the limit formers: by induction on the term, using the model-morphism cells at the operations and the functoriality of lim. But the arrows of a cone target are **arbitrary terms over Γ, Δ**. For such an arrow a : θ_i → θ_j, naturality along rec_X is the ν of R3 (`conservativity-reduction-check-2026-12-22.md` §6). That ν is *built from u and w at Φ = θ_j*, which is what the Theorem is deriving. **So the argument is circular unless it is ordered.** The repair is to prove Lemma B and the Theorem **together, by induction on the size of Φ**:
- at T = lim_Θ[θ], the vertices θ_j are strictly smaller expressions;
- so the Theorem at θ_j gives u and w there, hence ν for every arrow into θ_j, and then Lemma B at T.

This ordering is well-founded and nothing else in the note changes. The "No circle" line at the end of §1 should list it: Lemma A, then for each Φ in order of size, Lemma B at Φ (using the Theorem at its vertices), then the Theorem at Φ.

**Higher cells and filler tables (point 3).** At the cells of the diagram, rec_X commutes up to the model morphism's cells at the (CELL) entries of Δ, together with ν's higher cells. These are the w-cells at smaller Φ, so B1 covers them as well. At a filler table, the lift of the filler is (LIFT) at k + 1, with ends corrected as in A1. Right.

**Homs at points.** The ends x, y are lifted to x₀, y₀ over Γ, and a cell of the hom over Γ, Δ has ends x, y, not rec ∘ x₀, rec ∘ y₀. So it must first be conjugated by the comparisons rec ∘ x₀ ≅ x, which are over Γ, Δ. The lift then has ends x₀, y₀ exactly. Implicit in the note, and fine.

**V_d(F).** Right, by (FULL-uni) and (FULL-lift).

**The Theorem.** β: rec_X[σ] is rec_σ on the nose, since substituting the variable model gives the leg at σ. The cone rule: Φ(h) · π_σ ≅ Φ(rec_τ) · λ by INIT's h ∘ rec_σ ≅ rec_τ, where Φ(h) is Φ's action on a model morphism, given by the same induction on Φ as in B1. So u and w are derived. Right.

**Multimap entries.** Right: the sorts occur only in the output.

## 3. §2, labels

- **`inv` on an operation.** Right. (s, s′, l, r) with l and r labelled `inv` is bi-inverse data. It is contractible when d is invertible, and its base parts say that d♭ is invertible.
- **`ps` (point 4).** □_r is a 2-cell between maps [⟦D¹⟧, S] → T. ∂^±□_r are the two composites (v-whiskered and u-whiskered with ev), and they are terms in the earlier entries. When u and v are entries they are composites of entries with ev, so (CELL) accepts them as parallel boundaries. The space of pairs (y, z) is the space of invertible cells y together with an invertible z : y ⇒ □_r. It is contractible when □_r is invertible and empty otherwise. Right.
- **`mix`.** Right in both cases. The second goes through (×-out), with the status of (C1′).
- **B3 (point 5, partly checked).** FULL and (CYL-ind) read a label as "the entries of Inv(…) are present", so they read the replacement directly. **(T-init)** concludes a cell clause for μΔ (spec §9.1). Its witness is computed from Δ by recursion on heights (`truncation-of-initial-models.md`), and that recursion reads the labels of Δ's entries. With `ps` replaced by (y, z), the recursion sees two more (CELL) entries, one dimension up, and their heights change. That should still terminate, since they are labelled `inv`, but I have not checked it. **(PW)** I did not find in the spec under that name. The note should say which rule it means.

## 4. §3

- **§3.1.** The ⊗ and colimit unfoldings are right at k ≤ 2. A k-cell out of a colimit is a transfor of cocones with one (k+n)-cell for each n-cell of the index. With parameters L, R on both sides, the shape is L ⊗ (transfor) ⊗ R, because ⊗ preserves colimits in each variable. I did not write out k ≥ 3 (point 6).
- **§3.2.**
  - *Step 5.* The composite of k and (1, rec) is an endomorphism of the generic Δ♯-model, so it is ≅ 1, and its A-component is k_A, so k_A ≅ 1. The other composite is a Δ′-model endomorphism of E(A₀) over k_A ≅ 1, so it is ≅ 1 by INIT for Δ′ after transport along k_A ≅ 1. Right.
  - *Step 6.* β at the variable model follows from step 3 by (ind) along the isomorphism. Right.
  - The stated open cases (descent over E(X), and non-recursor maps for recursive Δ′) are honest.

## 5. What this changes

With B1 stated, (BREP-cone)'s second line, its cells u and w, and these cells in `cmp` are derivable, so they can leave the kernel. Before the sheet is changed, record B1 in the note's "No circle" line and A1 in Lemma A's proof. B3 needs a reading of (T-init)'s recursion with the replacement entries before the `ps` and `mix` labels are removed from signatures.
