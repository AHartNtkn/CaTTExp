# Reading: tensoring two families fibre by fibre (`fibrewise-tensor.md`, PR 3755) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. It reads Lemma 1 (with steps 2 and 3 first), §2 (Theorem T), §3 lightly, and §4 of [`fibrewise-tensor.md`](../fibrewise-tensor.md). It also says how the note bears on structure W-2 of `proposition-d-by-cubes-check-2026-12-23.md` and on Lemma T of `objects-from-homs.md` §4.5. Argument level.*

## 0. Verdict

| Point | Verdict |
|---|---|
| Lemma 1, step 1 | **holds**. The squares at vertical arrows are J ⊗ I ≃ J × I (Theorem C), so they are invertible already |
| Lemma 1, step 2 | **holds**, with F-1 (the families over ℕ that the locus needs) and F-2 (the groupoid factor, by composing the Lemma) |
| Lemma 1, step 3 | **holds**. Π has source X ×_U P with P → U a fibration, which is the derived (ext). H's entry has U fixed beside the carrier W. (cells) is used in its family form, with Y = V ⊗ D over ℕ |
| Theorem T | **holds**, with T-1: B′ is used for a family of arrows standing in a *middle* gap, A ⊗ I ⊗ V → F. B′ is stated for the last gap, but Lemma 1 itself gives the step that B′ needs for this case (below) |
| §3 (Corollary 2, E_• as one family) | consistent. I read it at the level of its steps and did not recheck T_≤ in detail |
| §4 | right, with one limit, which matters for Lemma T: **Lemma 1 needs the fibration P to have groupoid fibres**, and it fails without that (§3 below) |
| W-2 as a special case | **yes**. W-2 is the case S = S′ = ℕ of Theorem T, where no localisation is needed, together with step 3's pair (Π, H) taken along the diagonal ℕ → ℕ × ℕ. So there is one construction (§2) |

## 1. Lemma 1

**Step 2.**
- *Colimits in W.* The left side preserves them as ⊗ does. On the right, U ⊗ – does, and base change along the contravariant fibration P → U preserves colimits in C/U. ✓
- *The step from n to n + 1.* By the hypothesis at n, P ⊗ Dⁿ → U ⊗ Dⁿ is the base change of P → U along U ⊗ Dⁿ → U. So it is a contravariant fibration with groupoid fibres, and step 1 applies to it. That gives W = Dⁿ ⊗ I, because the two collapses compose to the collapse of Dⁿ ⊗ I. The ends are W = Dⁿ, and the collapse to D^{n+1} is a pushout. ✓
- **F-1: the families over ℕ.** "The statement at n is a locus" needs P ⊗ D and (U ⊗ D) ×_U P to be objects over ℕ whose fibres at n are P ⊗ Dⁿ and (U ⊗ Dⁿ) ×_U P. The note says that P ⊗ D is a first structure over ℕ, but the fibre also has to be computed. One sentence does it. ℕ has decidable equality, so D splits as Dⁿ ⊔ D_{≠n} over {n} ⊔ (ℕ ∖ n). Both sides send coproducts to coproducts, and coproducts are disjoint and universal (descent at ≡). Lemma 1 cannot be used for this step, because that would be circular. Then the locus argument goes as in the cubes proof:
  - The locus L contains 0.
  - Over L, P ⊗ D_L → U ⊗ D_L is a base change of P → U. So step 1 and the collapse give the claim at suc*D over L, and suc(L) ⊆ L.
- **F-2: the groupoid factor.** "A groupoid G commutes with everything" should be replaced by two facts.
  - The Lemma at W₁ and W₂, for all P, gives it at W₁ ⊗ W₂. Apply it at W₁. The result P ⊗ W₁ → U ⊗ W₁ is again a base change of P → U, so apply it again at W₂.
  - For a groupoid G the Lemma holds by Theorem C: U ⊗ G ≃ U × G, so (U ⊗ G) ×_U P ≃ P × G ≃ P ⊗ G.

  So it holds at G ⊗ Dⁿ ≃ G × Dⁿ, and in the family form at V ⊗ D over ℕ, which is what (cells) takes.

**Step 3.**
- Maps P ⊗ W → Z are maps W → P\Z. ✓
- *Π.* Maps X → Π over U are maps X ×_U P → Z. P → U is a fibration, so this is an entry with the source of (ext), which is derived (`extension-by-comma.md` §2, read). ✓
- *H.* Its entry e : (U, W ▸ Π) has a cell of type ≡ over U. U is fixed beside the carrier, which the table of places allows. The W-points of H are maps (U ⊗ W) ×_U P → Z. ✓
- h : H → P\Z is precomposition with the Lemma's map, natural in W. By step 2 (with F-2) it is invertible on the cells of every dimension over any groupoid. So (cells) applies, and Yoneda over all Z gives the Lemma. ✓
- "Why in two steps" is right: X.N extends the carrier, not U ⊗ W.

## 2. Theorem T, and W-2

**The fibres.** U ⊗ V → S × S′ is the pair of the two collapses. So the fibre of F at (s, s′) is (U ⊗ V) ×_U P ×_V P′. Lemma 1 and its mirror turn it into P ⊗ P′. ✓
- The adjunction (u, σ) ↦ σ_! u ⊣ u ↦ (u, 1) is a cocartesian lift, with unit ℓ at τ = 1. ✓
- For P[ℓ⁻¹] ≃ U_s in the ω-setting, the localisation has to invert the lax naturality cells of the unit as well as its components. It does, because ℓ is indexed by the directed comma and not by its core (the L-2 point of `localisation-of-families.md`). ✓
- Localising at two families commutes with ⊗ in each variable: pushouts in each variable, and the joint pushout is the iterated one. ✓

**T-1: the gap of the first family.** The arrows from the lifts of σ at u, tensored with V, form a map A ⊗ I ⊗ V → F, with I in a middle gap. The second family, U ⊗ A′ ⊗ I → F, is in the last gap, which is the form of B′ in `localisation-of-families.md` (w : V ⊗ I → E). B′'s one non-formal step is (K2′): the pullback of the index's cylinder along P := (index) ×_{S × S′} (comma) is P with the I-direction added.
- In the middle gap this is (A ⊗ I ⊗ V) ×_{S × S′} ((S ↓ s) × (S′ ↓ s′)).
- Lemma 1, applied twice, makes it P_A ⊗ I ⊗ P_V, and its base is P_A ⊗ P_V, again by Lemma 1. The homs of S and S′ are groupoids, so the commas have groupoid fibres, as Lemma 1 needs.
- So (K2′) holds in the middle gap: collapsing I is P_A ⊗ (I → J¹) ⊗ P_V, and J¹ ≃ ⊤ is preserved by both tensors.

I did not find anything in the rest of B′ that depends on the gap: cells descend, and θ_L is checked on T E. **Write-in:** "B′ applies with the index A ⊗ V and the arrow in the middle gap; (K2′) for it is Lemma 1, applied twice."

**W-2 is the case S = S′ = ℕ.**
- W → ℕ (any map into a groupoid is a family) and Q → ℕ are the two families.
- The bases are groupoids, so every lift is invertible, and the squares that Theorem T inverts are invertible already. So U ⊠ V is W ⊗ Q itself over ℕ × ℕ, and its fibres W_i ⊗ Q_j come from Lemma 1, since the commas of a groupoid are its fibres.
- The object of W-2 is step 3's pair (Π, H), with the diagonal ℕ → ℕ × ℕ as the fibration and Z = C. Π along the diagonal is exactly the C′ of W-2, (i, j) ↦ C^{Id(i, j)}. The entry e : (W, Q ▸ C′) with its ≡-cell is H's entry, in its mirror form.

So there is one construction: Lemma 1 for the fibres, step 3 for the representing object, and Theorem T's localisation when the bases are not groupoids. `proposition-d-by-cubes-check-2026-12-23.md` W-2 now points here.

## 3. What it gives for Lemma T (`objects-from-homs.md` §4.5)

- **Lemma 1 does not reach p.** Lemma T is about the map induced by p : D → X, whose fibres are ω-categories, for instance X₁(z, y) for D = Dec^y. Lemma 1 needs the fibration it pulls back along to have groupoid fibres, and it fails without them. Take U = ⊤ and P = I. Then (⊤ ⊗ I) ×_⊤ I = I × I, but P ⊗ I = I ⊗ I. In general, (C2)⁻ gives P ⊗ W *with the squares at the vertical arrows of P inverted*. So ∫D ⊗ Simp → ∫X ⊗ Simp is not a base change of ∫D → ∫X. Its cartesianness, which is what Lemma T needs before localising, is a separate statement. It also fails as stated: I ⊗ I → I, collapsing the first factor, is not a fibration over the 1-category I, because over a 1-dimensional base the total object of a fibration with transport 1_I is I × I.
- **What it does give.**
  1. *The base side of C1:* the comma fibres of 𝔼 over Δ, by Lemma 1 at the commas Δ ↓ n, whose fibres are sets. The strict fibre X_n ⊗ [n] that §4.5 states is along {n} → Δ, which is not a fibration. Lemma 1 gives the comma form, and Theorem T's localisation is how one passes to the strict fibre.
  2. *A template:* step 3 reduces a statement about tensors to disks times groupoids by (cell).
  3. *A family of arrows in a middle gap* can be inverted (T-1). The localisation W of 𝔼 has that shape.
- **A caution on §4.5's "its restriction to each piece is the family glued above".** Take X the nerve of 0 → 1 with Hom(0, 1) = I (one arrow f ⇒ f′), y = 1 and n = 1.
  - The fibre of 𝔼(D) over ([1], 0) at f is the 2-simplices 0 →f 1 → 1, which is ⊤.
  - The glued P⁽⁰⁾ there is X₁(0, 1) = I.
  - So the two agree only after W is inverted. In 𝔼(D), (0 → 1 → 1, 0) is W-equivalent to (f ∈ D₀, 0), over the 0-simplex 0, where the fibre is I.

  Lemma T's fibre claim at z is consistent with this. The identification of the pieces has to be made on realisations, not on 𝔼(D).

## 4. What changes

- `fibrewise-tensor.md`: header marked read, and F-1, F-2 and T-1 added as write-ins in §5.
- `reviews/proposition-d-by-cubes-check-2026-12-23.md` W-2: points here as the groupoid-base case.
- `objects-from-homs.md` §4.5: a note at Lemma T that Lemma 1 needs groupoid fibres, and the caution above. Owner "Extend classifiers and fibration colimits", who is told.
