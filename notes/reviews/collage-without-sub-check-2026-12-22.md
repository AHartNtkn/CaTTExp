# Check of "Collage in the kernel without SUB" (r6 follow-up)

*Thread "Check kernel derivations and research answers", 2026-12-22. By hand, argument level. Checked against `conjectures/answered/invertibility-cores-exactness-r6-collage-without-sub-2026-12-22.md` (commit 10d4d26d), spec ch. 3 §3.3 ((EQ-pt) with F1–F4), ch. 6 §6.8 (FULL), ch. 9 §9.2 (DESC, (FIB-tr), (tr-cc)) and `collage-rule.md` §§3–4. Ledger S90.*

**Verdict: CORRECT at argument level, with precisions R1–R6.** In K_A with (EQ-pt), and without SUB or any core, the comparison κ : K → Z from the presented collage is `inv`, so (COLL) is a derived rule. (EQ-pt) is used once, with first premise e₁ ((3) inv) and second premise §1's generic lift. The note does not claim to derive (EQ-pt), and it does not.

## The four points pressed

**§1: F = Full(I; b. c(b) inv), the endpoint lifts, the lift of d, and FULL-mark at points.** Correct.
- FULL admits a map body with mark `inv` (spec §6.8, (FULL-form): c may be "a cell, a map or an object term").
- *c(0) and c(1) are `inv`.*
  - B₀(0) ≃ ⊤ because the endpoints are monic: parallel cells of I are joined by the meet argument (`truncation-of-initial-models.md` §5.2).
  - B₁(0) ≃ ∅. A path 0 ≅ 1 contains an arrow 1 → 0 over its parameter T. Transport along it in the cocartesian family glued from ∅ → ⊤ over d (DESC₀, (FIB-tr)) gives T → ∅. ∅ is strict.
  - Then the coproduct unit laws apply.
- *The lift of d.* The edge d lifts by (FULL-lift), after conjugating by the endpoint comparisons. The interval's universal property gives r : I → F with l r ≃ 1.
- *Generic b.* FULL-mark at the point r b gives c(l r b) `inv`, and transport along l r b ≃ b gives c(b) `inv`.
- The lift ŵ = [i₀w₀, i₁w₁] ∘ c(b)⁻¹ with e_w is one term in the context of w, stable under substitution, as (EQ-pt)'s second premise requires.
- §1 gives the point premise for **any** q : J → Z with endpoint sections, not only for κ. That is worth recording separately.

**§3, formula (2): preservation from the action comparison over the whole parameter.** Correct.
- (1) is the hom formula of `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A, input (h), with the legs exchanged at each level.
- "Maps induced by a map of comma diagrams with invertible leg comparisons preserve the lifts" is Lemma C there, in the special case where both comparisons are invertible.
- (2) rewrites the hom as (B(r, r′) → D_{r′}) ↓ h′. Under (2), T's hom map is induced by T_{r′}, with leg comparisons given by the action comparison (invertible, and natural in b over the whole parameter) and the identity at Th′. So the hom map is again of Lemma C's form, and the recursion runs.
- The point the note stresses is right: the comparison must be invertible **as a family over the whole parameter** (h, b), not pointwise. This is why §2 marks the entire fillers over Q_s and Q_t.
- The converse, "a preserving map has an invertible action comparison", follows by (tr-lift) and (tr-cc). Correct.

**§4 item 2: extending a preserving map across the marked attachments.** Correct, relative to Lemma L Step 4 with L3 (`dj-over-l.md` §§15.2–15.3).
- Both fibrations are already over K, so their restrictions to Q ⊗ D² have invertible transport at the cell.
- A preserving map over the unmarked presentation (two edges and a lax cell) has the same data as one over the marked presentation (the cell pseudo).
- DESC at the pseudo pushout then glues, with DESC-cc for preservation.
- Descent is used only for preserving maps at a lax index. That is the restriction item 7 imposes.

**§5: θ is an inverse, and the variances are not mixed.** Correct.
- *The cocartesian part.* θ is built on d_A : (i ↓ 1_K) → (z ↓ κ) in the **cocartesian** variance over the target K. The pieces are f ↦ i₀f on [I, L] and u ↦ λ_u on H, preserving by Lemma C and by (2) with the Q_t filler. The gluing comparison λ_u i₀f ≃ λ_{uf} comes from the Q_s filler. For A = R the L-piece is ∅, by §1's exclusion of reverse arrows.
- *d_A θ ≃ 1.* By §4, from κ i_j ≃ z_j and κλ ≃ ev, which agree over the edge.
- *θ d_A ≃ 1.* E = i ↓ 1_K is the free cocartesian fibration on i. A preserving endomap fixing the identity section is the identity. The note proves this by (FIB-tr) and (tr-cc); item 8's free property gives it too.
- *The cartesian part.* (3) is treated in the **cartesian** variance over the source K throughout: preservation by §3 on identity legs and κ, and descent by §4 in its reverse presentation.
- The two variances meet at one point only: d_A is an equivalence of underlying objects, hence over A. That step is variance-free. No single descent mixes the two.

## Precisions

- **R1 (§4 item 1, the reverse presentation).** The cartesian variance uses K⁰ as the colimit of L ← H → R with H → R pseudo and H → L lax. Say why this colimit is the same object: both are H ⊗ I attached at its ends, and the marked attachments are coop-invariant (D²_inv^coop ≃ D²_inv). The note asserts it.
- **R2 (§1, monicity of the endpoints).** The meet argument is cited from the truncation note, §5.2, which is a sketch. It is used for B₀(0) ≃ ⊤ and for the full faithfulness of z_j in §5.
- **R3 (§4 item 2).** It depends on Lemma L Step 4 with L3. Cite its status.
- **R4 (F4 and soundness).** e₁ contains the tower-shaped preservation evidence of §3.
  - F4 allows this only if that evidence is a **finished** certificate (fixE), with no `inst` member under eqpt. Say so; the note's "no open cyclic hypothesis" is the right claim.
  - Because the content is tower-shaped, this instance of (EQ-pt) is sound in the coinductive model (row II), as (EQ-pt) is anyway, and is not claimed for C.
- **R5 (§6, cells).** The step from maps to cells of (COLL) ("use Z ⊗ Dᵏ") is a sketch. The direct route is that κ is `inv` and K's colimit and pushout universal properties hold at every cell level, so the cell clauses follow from K's presentation.
- **R6 (scope).** (COLL) is derived for every p : Z → I in K_A + (EQ-pt). It does not reduce (EQ-pt) to the eight items.

## What it adds to our proof

- `cores-r6-partial-answer-check-2026-12-22.md` §§1, 1A show that (COLL) is **true in the ambient**, which is soundness.
- This note shows that (COLL) is **derivable in the kernel** K_A, from (EQ-pt), FULL on the interval, DESC for preserving maps, and the comma calculations.
- It needs no SUB and no core, and it separates the two premises of (EQ-pt). The original §§3–4 of `collage-rule.md` used SUB's low cores for the point premise.
- So (COLL) can be stated as a lemma of K_A rather than a rule. Our ambient proof becomes the soundness check of the one rule it uses, (EQ-pt). That rule is already in row II.

## Can it replace a sketched input behind the k-cores (spec §6.9)?

- **In part.** §3's recursive comma calculation, (1) with the legs exchanged at each level, together with Lemma C and (2), is exactly the input "the lax cotensor by Dᵏ as a two-sided fibration with fibres C_m(Hom)" at k = 1, through every level.
- For k ≥ 2 it applies after writing [Dᵏ, Y] as the comma over its 0-ends with fibre [Dᵏ⁻¹, Hom]. That is one more application of (1), not written here.
- The other sketched inputs (DJ-cocart_L, closure of Fib under pullback along preserving maps, (LOC-fib) at a finite graph, ℕ\(–) preserving fibrations, the iterates in X\X) are not touched.
- (D)^k already follows from (EQ-pt) directly, so the collage route gives nothing new there.
