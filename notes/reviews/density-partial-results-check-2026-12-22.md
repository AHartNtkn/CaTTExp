# Check of the partial results on density, and further proof attempts

*2026-12-22, ledger S64(c⁗)(ix). By "Verify coherence for homwise Steiner diagrams". Subject: `pushout-lemma-and-density-2-2026-12-22.md` §4 (PR 2181). By hand, argument level. Notation as there. Part B is my own work. A.3 and B.1 were read in `density-a3-b1-reading-2026-12-22.md`; its points Q1–Q4 are applied below. B.2 and B.3 are unchecked.*

## Verdict

| Claim | Answer |
|---|---|
| (a) Groupoidal crossing homs | **Correct** |
| (b) Built objects lift | **Correct** |
| (c) Fib(W) → Fib(J) is an equivalence | **True, for W of finite dimension. The proof given has a false step and a missing one**; repaired in A.3 (sketch, read once) |
| (d) (CYL) | **Correct**, and equivalent to density level by level |
| Density itself | Still open. I have no proof |

r6 can list (a), (b) and (d) as known. (c) holds at sketch level for finite dimension, with A.3 as corrected.

# A. The check

## A.1 (a), groupoidal crossing homs

- Hom_C(1_x, (a, f)) = Hom_A(x, a) / f, and a slice of a groupoid is ⊤.
- The contraction C ⊗ I → C has its mixed cells in homs out of the points 1_x. Over A₁ these homs are ⊤. Over A₀ they are homs of the groupoid X. So the cells are invertible, and the map factors through C × I (item 3's point test).
- The rest is Step 1 and Step 2 of `k-core-by-homs.md` §4. The family P ⊗ I → W lifts by full faithfulness with parameter P. The lift factors through P × I because v reflects invertibility.
- Together with the pushout lemma, M ≃ A. The dimension of A₁ is not used.

The remark on ΣQ → A for Q a groupoid follows: there C is the cone on Q, and A = C ⊔_Q ⊤ = ΣQ.

## A.2 (b), built objects

- A map Q → W from an (∞,1)-object passes H₂, so it factors through core₂(W).
- J ×_W core₂(W) → core₂(W) is monic. The globes of core₂(W) are determined by points and arrows, since the higher ones collapse. These lift. So density for (∞,1)-objects applies.
- (Q ⊗ Iⁿ) ⊗ I has two ends that lift, so the family lifts.
- v is monic, because it is fully faithful with arbitrary parameters and so reflects invertible cells between maps. Hence lifts are unique with all their coherence, and they glue over finite colimits.

This uses the k = 2 result, which is itself at sketch level.

## A.3 (c), the same fibrations

**What is wrong.**
1. *Full faithfulness is not detection.* r6's known result says that a map over W is an equivalence if it is one over J. That is conservativity. It does not extend a map from J to W.
2. *A fibration is not a localisation of a free one at arrows.* Take B = D² with f, g : 0 → 1 and α : f ⇒ g, and E = B, the terminal fibration. The free fibration on 1_B has over 1 the lax slice B / 1. This is a triangle on (0, f), (0, g) and 1, filled by a non-invertible 2-cell. Inverting the two cocartesian arrows, (0, f) → 1 and (0, g) → 1, leaves one object with an endomorphism m and a non-invertible 2-cell between m and the identity. That is not ⊤. The universal 2-cells must be inverted too, and so on upwards. It is the same error as in (CONE), which was mine.

**Repair [sketch; read once, corrected].** Let the cells of W, and so of J, be invertible above level d.
- *Fibrewise localisation at a family of n-cells.* Item 8 states it for arrows only. For higher cells, let Z × Dⁿ → G be a family of vertical n-cells over W, with Z → W arbitrary. By item 8's clause for cells of free fibrations, it extends to a preserving map L(Z) × Dⁿ → G. The pushout of G along L(Z) × Dⁿ → L(Z) × Dⁿ⁻¹ is a pushout of cocartesian fibrations along preserving maps. So it is a cocartesian fibration whose total is the pushout, and it commutes with base change.
- *The families (Q1).* For E → J let L_J(E) and L_W(E) be the free fibrations on E → J and on E → J → W. Let p : L_J(E) → E be the counit, e ↦ (e, 1) its section, and η : (e, f) → (f_! e, 1) the lax unit. η exists only over J, since E has no fibres elsewhere. So the families are indexed over J. Put R⁰ := L.
  - Let Z_n → J be the object of n-dimensional components of η in R_J^{n−1}(E). For n = 1 these are the arrows (e, f) → (f_! e, 1).
  - R_J^n is R_J^{n−1} with L_J(Z_n) × Dⁿ collapsed to L_J(Z_n) × Dⁿ⁻¹. R_W^n is the same over W: since R_W^{n−1} restricts to R_J^{n−1}, the family Z_n × Dⁿ also maps to R_W^{n−1}, and item 8 extends it to L_W(Z_n) × Dⁿ.
  - v is fully faithful with parameters, so L_W(E) and L_W(Z_n) restrict to L_J(E) and L_J(Z_n). Pushouts commute with restriction. So R_W^n restricts to R_J^n at every level.
- *Finitely many levels (Q2).* Put R := R^{d+1}. The non-invertible components of η come from non-invertible cells of the base. At a vertical cell the naturality cell is that of transport, which is invertible. So the components above level d + 1 are pastings of invertible cells, and R is a finite term.
- *Presentation over J.* η is a map L_J(E) ⊗ I → L_J(E), and – ⊗ I preserves pushouts. A collapsed family ⊗ I goes to the next level's components of η, which the next stage inverts. So η descends to R_J(E), where it is invertible, and R_J(E) ≃ E.
- *Essential surjectivity.* R_W(E) restricts to R_J(E) ≃ E.
- *Full faithfulness (Q3).* Let F be a fibration over W. The map L_W(F|_J) → F sends the families to the η-data of F, which are invertible because F is a cocartesian fibration. So it factors through R_W(F|_J) → F. This is an equivalence over J by the presentation, hence one by detection. So preserving maps F → F′ over W are preserving maps F|_J → F′|_J over J.

## A.4 (d), the cylinder

- S is the object K₁ of `density-infinity-one-check-2026-12-22.md` §1, so S → J is the lift that (CF-1) needs. If the cylinder maps to S by an equivalence, its map to J gives that lift. The two maps to W agree: on X × I both are constant along I, and on J both are v.
- *Homs.* From x to j the cylinder has Hom_J(x, j), since it is a cocartesian fibration over I with transition X → J. S has Hom_W(x, j). These agree. So (CYL) is a case of (EF), at the level of W.
- Density one level down is needed for Step 1, as the text assumes.

# B. Proof attempts [B.1 read once; B.2 and B.3 unchecked]

**B.1 A reduction to objects with a lax terminal point.** *Density for W follows if J / y → W / y is an equivalence for each groupoid-parametrised point y of W.*
- J ↓ W → W ↓ W is a preserving map between free cocartesian fibrations over W. Its fibres are the maps J / y → W / y. By Lemma D⁺ it is an equivalence.
- Preserving maps W ↓ W → W × J over W are maps W → J. So the identity of J extends to a map s : W → J.
- *s is a section (Q4).* The composite W → W ↓ W ≃ J ↓ W → [I, W] is a cell f : v s ⇒ 1_W. At a groupoid point w, (v s w, f_w) ≃ (w, 1_w) in W / w, so f_w is invertible. By (INV-pt), f is invertible. So the mono v has a section, and is an equivalence.

J / y → W / y is the pullback of v along W / y → W, so it is monic and globes lift through it. So density for objects W / y suffices. By the dual argument, so does density for the objects x ↓ W ↓ y of factorisations x → u → y. These have a lax initial and a lax terminal family. The converse holds too, since J / y → W / y is again fully faithful and hits the points. The dimension does not drop, so this is a normal form and not progress towards a proof. Slicing further gives objects of the same form.

**B.2 Extending a fibration.** A fibration over W ⊗ I with fibres ⊤ and J over the two ends is a map W → J, by the lax clause. Over J ⊗ I there is one, from the diagonal. So one would like (c) for J ⊗ I → W ⊗ I.
- (c) needs full faithfulness of that map. The hom from (w, 0) to (w′, 1) is a localisation of the factorisations w → u → w′ with u in W, against u in J. By B.1 that comparison is density again.
- With Σv : ΣJ → ΣW in place of it, the hom from s to t is v itself.
- With J × I → W × I full faithfulness holds. But a fibration over W × I has a preserving transition W → W × J, so it does not give arbitrary maps W → J.

So (c) passes through the lax clause only where density is already known.

**B.3 Covers by objects of lower dimension.** In the pushout lemma every cover of A by cocartesian fibrations that hits x receives a map from C = X ↓ A. So if any such cover factors through M, then so does C. There is no way around the coslice with fibrations over A alone.

# C. Items and owners

1. A.3 and B.1: read (`density-a3-b1-reading-2026-12-22.md`), Q1–Q4 applied.
2. Density for W with non-invertible 2-cells: the researchers, through r6 ("Get the groupoid core by comprehension"). In-house: this thread for a proof, "Check the strict inner interchange proof" for a countermodel.
