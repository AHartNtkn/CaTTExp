# A groupoid on the right commutes with everything

*2026-12-23, ledger S106 (c). By "Verify the repaired inner interchange proof", at the coordinator's request. Argument level, **checked** (`reviews/groupoid-on-the-right-check-2026-12-23.md`: correct). Lemma 4 (§6), added after the check, is unread. I = ⟦D¹⟧. U and C are groupoids in the sense of the datum: the constant map C → [I, C] is an equivalence, where maps W → [I, C] are maps W ⊗ I → C. So the datum speaks about an arrow in the last slot only. I\C is the other object: maps W → I\C are maps I ⊗ W → C. "≡" is a cell of type ≡.*

## 0. Outcome

> **Theorem A.** Let C be a groupoid. Then the constant map C → I\C is an equivalence. (Lemma A1.)
>
> **Corollary B.** Every cell (Z, ⟦Dʲ⟧, W ▸ C), j ≥ 1, into a groupoid C is constant along ⟦Dʲ⟧, up to ≡. So C/A is a groupoid for every A, like A\C.
>
> **Theorem C.** Let K be a groupoid. Then every t : (W, K ▸ Z) has invertible mixed cells. With (C1′), W ⊗ K → W × K is an equivalence. In particular ⟦D¹⟧ ⊗ K ≃ ⟦D¹⟧ × K. This is (cen).

So both open items close: the source clause of `mix` with the groupoid on the right, and Lemma A1 in the inner position. **(cen) is not needed as a rule.** No test at a point is used, and no (G-abs), (W) or Lemma GM.

*Inputs.* (COLL′) and (coll), which rest on (DESC-lax), (DESC-po), (gen) and (img); that the end fibres of an object over I preserve pushouts; and (eqv). Theorem C also uses (C1′) for its second sentence.

*The idea.* A map I ⊗ U → C is an arrow of the function object C/U. The groupoid C does not say directly that this arrow is constant, because U stands on the wrong side. But it does let us write down an inverse of the arrow, since I ⊗ U is glued from its two ends and its crossing arrows. An arrow with inverses is constant, by (eqv). So completeness of C/U does the work that a point of U did before.

## 1. The ends of I ⊗ U

Let T := I ⊗ U, over I by the projection, with ends i₀, i₁ : U → T and pr : T → U. Let T₀, T₁ be the fibres over 0 and 1. The ends land in them: i_j : U → T_j, and pr ∘ i_j ≡ 1.

> **Lemma 1.** i₁ : U → T₁ and i₀ : U → T₀ are equivalences. (U can be any object here.)

*Proof.* Let [2] := I ⊔_⊤ I, with vertices 0, 1, 2. Since – ⊗ U preserves colimits, [2] ⊗ U is T ⊔_U T, glued along the end 1 of the first copy and the end 0 of the second. Let
- δ : I → [2] be the composite arrow 0 → 2;
- σ : [2] → I send 0 ↦ 0 and 1, 2 ↦ 1, so it is constant on the second copy;
- χ : [2] → I send 0, 1 ↦ 0 and 2 ↦ 1.

Then σ δ ≡ 1 and χ δ ≡ 1.

1. View [2] ⊗ U over I by χ, and take the fibre over 1. Fibres over an end preserve the pushout. The first copy and the middle U lie over 0, so they contribute ∅. The second copy contributes T₁. So the fibre is T₁, included through the second copy.
2. δ ⊗ U is a map over I, from T to ([2] ⊗ U, χ). On fibres over 1 it is a map φ : T₁ → T₁.
3. On the second copy, σ ⊗ U is T → U → T, that is, i₁ ∘ pr. So on T₁ the equation (σ ⊗ U)(δ ⊗ U) ≡ 1 reads i₁ ∘ pr ∘ φ ≡ 1, as maps to T. T₁ → T is monic, because the end 1 of I is, so this holds as maps to T₁.
4. So i₁ has the right inverse pr ∘ φ and the left inverse pr. The end 0 is dual. ∎

## 2. Maps from I ⊗ U to a groupoid

Let H be the object of crossing arrows of T: H := U ×_T [I, T] ×_T U, by Lemma 1. It has s, t : H → U and a universal arrow λ : H ⊗ I → T from i₀ s to i₁ t.

By (COLL′), T is the collage K(H): the pushout of U ⊔ U and H ⊗ I along the ends of H ⊗ I, in which certain cells already present are inverted (`collage-rule.md` §4). Let C be a groupoid. Every cell H ⊗ I → C is constant along I, and everything is inverted in C already. So:

> **(1)** A map T → C is the same as a triple (f, g : U → C, β : f s ≡ g t over H). Cells of type ≡ between two such maps are given in the same way, at every level.

U is a groupoid too, so pr ∘ λ : H ⊗ I → U is a cell **p : s ≡ t**. The map f ∘ pr is the triple (f, f, f p).

*Composites.* Let x, y : V → H be crossing arrows of the first and the second copy of T in [2] ⊗ U with t x ≡ s y by a cell m. Their composite is a crossing arrow of [2] ⊗ U over 0 → 2.

> **(2)** All crossing arrows of [2] ⊗ U over 0 → 2 are such composites: the object of them is H ×_U H, formed with t and s.

*Proof.* This is (coll) for the pushout T ⊔_U T, over I by χ′ : 0 ↦ 0 and 1, 2 ↦ 1. The object V ⊗ I of its §1 is collapsed onto V already, because its arrows lie in the groupoid U. So L = H ×_U (i₀ ↓ T). Restrict the target to the end of the second copy. ∎

## 3. Splitting an arrow

By (2), δ ⊗ U sends the universal crossing arrow h of T to a composite of h′ and h″, with m : t h′ ≡ s h″. All are maps out of H.

> **Lemma 2.** There is a cell e : h′ ≡ h″ of maps H → H with s(e) = m ∘ p_{h′} and t(e) = p_{h″} ∘ m.

*Proof.* A cell k of U from t h to a point v gives a crossing arrow k · h ≡ h, by contraction of k. The cell k · h ≡ h is refl under s and k under t. The same holds on the other side.
- Apply σ ⊗ U. It fixes the first copy and sends the second copy by i₁ ∘ pr. So h ≡ (p_{h″} ∘ m) · h′. This gives e₁ : h′ ≡ h with s(e₁) = refl and t(e₁) = p_{h″} ∘ m.
- Apply χ ⊗ U. It fixes the second copy and sends the first by i₀ ∘ pr. So h ≡ h″ · (m ∘ p_{h′}). This gives e₂ : h ≡ h″ with s(e₂) = m ∘ p_{h′} and t(e₂) = refl.

Put e := e₂ ∘ e₁. ∎

## 4. Proof of Theorem A

> **Proposition 3.** Let U and C be groupoids and c : I ⊗ U → C a map, with f := c i₀. Then c ≡ f ∘ pr, by a cell that is refl at the end 0.

*Proof.*
1. By (1), c is a triple (f, g, β). Define γ : f s ≡ g s as β followed by the inverse of g p. So β = g p ∘ γ.
2. *The reversed arrow.* Let c⁻ : T → C be the triple (g, f, β⁻), with β⁻ := f p ∘ γ⁻¹ : g s ≡ f t. This is a map by (1). No condition has to be checked, since H is an arbitrary object with two maps to U.
3. *The composite of c and c⁻.* The maps c and c⁻ agree at the middle U, so they give T ⊔_U T → C, that is, [2] ⊗ U → C. Restrict it along δ. This is the composite arrow in C/U. Its ends are f and f. On h it is, by §3,

       β⁻(h″) ∘ g(m) ∘ β(h′)  =  f(p_{h″}) ∘ γ(h″)⁻¹ ∘ g(m ∘ p_{h′}) ∘ γ(h′).

   By naturality of γ along e, γ(h″)⁻¹ ∘ g(s e) ∘ γ(h′) ≡ f(s e). By Lemma 2, s e = m ∘ p_{h′}. So the value is

       f(p_{h″}) ∘ f(m) ∘ f(p_{h′}).

   This is f applied to the image of h under pr. So the composite is the triple of f ∘ pr. By (1) it is ≡ f ∘ pr, which is the identity arrow of f in C/U.
4. *The other composite,* c after c⁻, is ≡ g ∘ pr by the same computation. β is g p ∘ γ and β⁻ is f p ∘ γ⁻¹, so the two play the same role with f and g exchanged.
5. So c, read as an arrow f → g of C/U, that is, as a cell between maps ⊤ → C/U, has a left and a right inverse. This is an element of Inv(c). By (eqv) c is the arrow of a cell f ≡ g. Contract that cell: c is joined to the identity arrow of f, which is f ∘ pr. ∎

*Theorem A.* An arrow of I\C in the last slot is a map I ⊗ V ⊗ I → C, so I ⊗ V → [I, C] ≃ C. So [I, I\C] ≃ I\C, and U := I\C is a groupoid. Apply Proposition 3 to the evaluation c : I ⊗ (I\C) → C. Transposed, it says that the identity of I\C is ≡ to "source, then constant". The other composite, C → I\C → C, is the identity. ∎

## 5. The other statements

*Corollary B.*
- *j = 1.* Z\C is a groupoid by the argument just given, with Z in place of I. A cell (Z, I, W ▸ C) is a map I ⊗ W → Z\C, that is, W → I\(Z\C) ≃ Z\C. So it is constant along I. This answers the correction in `core-and-points-operations.md` §2A: Z\C is known to be a groupoid on one side only, and Theorem A needs only that side.
- *j ≥ 2.* ⟦Dʲ⟧ is ⟦Dʲ⁻¹⟧ ⊗ I with its two ends ⟦Dʲ⁻¹⟧ collapsed to points. So a map ⟦Dʲ⟧ ⊗ W → C′, with C′ := Z\C, is a map ⟦Dʲ⁻¹⟧ ⊗ I ⊗ W → C′ with factorisations of its ends through W. By the case j = 1 it is a map ⟦Dʲ⁻¹⟧ ⊗ W → C′ with two such factorisations. By induction such a factorisation exists and is unique. So this is a map W → C′.
- *C/A.* Maps V ⊗ I → C/A are cells (V, I, A ▸ C). ∎

*Theorem C.* The square of t is □_t = sq(t; ev_W, ev_K), with ev_K : (I, I\K ▸ K) (spec §8.1). By Theorem A, ev_K is joined to I ⊗ (I\K) → I\K → K. So □_t is joined to a square that is degenerate in its second direction, and such a square is invertible. By conj, □_t is invertible. So W × K, which by (C1′) is W ⊗ K with its mixed cells inverted, is W ⊗ K. ∎

## 6. Does the proof go in a circle?

- *The source clause on the right, or Lemma A1.* I looked for a use in (COLL′), (coll), Core and Lemma 0 and found none. They work with arrows in the last slot. In particular (1) and (2) use only [I, C] ≃ C and [I, U] ≃ U.
- *Both variances.* Lemma 1 at the end 0 uses that the fibre over 0 preserves pushouts, which is descent for cartesian fibrations. (COLL′) already uses both variances.
- *Not used:* `inner-gap-without-globes.md`, which rests on Lemma A1.
- *Where the groupoid U is used:* p : s ≡ t, and that V ⊗ I is collapsed in (2). For U = I the statement is false, and there s and t differ: the crossing arrows of I ⊗ I are not all between equal points.

**Checked** (`reviews/groupoid-on-the-right-check-2026-12-23.md`), with these points:
1. *(1).* K(H) inverts only families Q ⊗ D² → Q ⊗ D²_inv, with the parameter on the left. A groupoid C inverts all of these already. **Condition:** any new form of (COLL′) has to keep the parameter on the left. A family I ⊗ Q would make this argument circular.
2. *(2).* The object V of (coll) contracts because its arrows lie in T₁ ≃ U, by [I, U] ≃ U.
3. *Lemma 2.* Both equations hold. σ δ ≡ 1 and χ δ ≡ 1 have refl at the ends, so s(e₁) and t(e₂) are refl exactly. Proposition 3 uses only s(e).
4. *Lemma 1, step 1* is step 1 of `collage-rule.md` §4, Proposition 1. *Step 3* uses that the ends of I are monic. (COLL′) needs the same fact. It was cited from a sketch, the meet argument of `truncation-of-initial-models.md` §5.2. Lemma 4 replaces that.

> **Lemma 4.** The ends 0, 1 : ⊤ → I are monic, and ⊤ ×_I ⊤ at the two different ends is ∅.

*Proof.* I is ⊤ ⊔ ⊤ with one arrow attached. By descent a fibration over I is a pair of objects F₀, F₁ with a map F₀ → F₁. So Theorem 2 of `archive/homs-of-glued-objects.md` (now `descent-and-what-it-gives.md` §3) gives Hom_I(0, 0) ≃ ⊤, Hom_I(1, 1) ≃ ⊤ and Hom_I(1, 0) ≃ ∅. It uses neither (COLL′) nor that the ends are monic.
- *Monic.* A map W → ⊤ ×_I ⊤ at the end 0 is a cell θ : 0 ≡ 0 over W. Its arrow |θ| is a map W → Hom_I(0, 0) ≃ ⊤, so |θ| ≡ |refl|. By Lemma E⁺ of `invertible-cells-by-coherence.md` §4, θ is joined to refl. So ⊤ ×_I ⊤ ≃ ⊤. The end 1 is the same.
- *Disjoint.* A cell 0 ≡ 1 over W has an inverse, whose arrow is a map W → Hom_I(1, 0) ≃ ∅. As ∅ is strict, W ≃ ∅. ∎

## 7. (C1′)

*Asked by the coordinator: does (C1′) follow from (gen) or the new descent, or does it imply (cen), or the converse?*

- **(C1′) gives (cen).** This is Theorem C. Given Theorem A, (cen) *is* the case of (C1′) in which the right factor is a groupoid, since the mixed cells of W ⊗ K are invertible without any rule.
- **(cen) does not visibly give (C1′).** (cen) is the case with one factor a groupoid. To go from there to all A and W by (gen), one compares the two objects on their cores and on their homs. The homs are again compared on their cores and homs, one dimension up, and this does not stop for general A and W. The new descent does not help either: it computes the arrows of S ⊗ I, but not of I ⊗ W, for W not a groupoid.
- **Without (C1′)** I get only Theorem A and Corollary B: groupoids as *targets*. For a general target Z, it is left open whether H → U is an equivalence. Theorem A says that U ⊔_H U → U is one for maps to groupoids, which is weaker.

So (C1′) stays, for the results it is kept for (function objects for ×, and natural transformations given by components). **It is independent:** `product-comparison.md` §1 has a model of the other rules, descent included, in which (C1′) and (cen) fail for sets. The same note derives the case of (C1′) with the right factor ⟦D¹⟧, and names the result that needs the general case: functions of two arguments are functions on pairs.

## 8. Items

| Item | Owner |
|---|---|
| Reading of Lemma 4, short. It also closes E5 of `reviews/collage-equivalence-new-kernel-check-2026-12-23.md` | "Extend classifiers and fibration colimits", which uses it in (COLL′) |
| Text of the source clause in spec §8.1, item *source*: "with Q in place of P" holds again | "Rewrite the kernel summary sheet" |

## 9. The same at level k ≥ 2 (ledger S108)

*2026-12-23, by the author of this note. Argument level. Read in `reviews/wanted-results-literature-check-2026-12-23.md`: gap D-1 in the first proof. **The proof below is new. It was read twice and holds** (`reviews/proposition-d-by-cubes-check-2026-12-23.md`, W-1 to W-4; `reviews/proposition-d-cubes-check-2026-12-23.md`, D-a). All five write-ins are in. Another route, by induction on k, is in `proposition-d-by-induction.md`. It needs a relative Corollary B, which is not proved, and which the proof below does not use. No row of `wanted-results.md` uses it. One row of the literature list does, that C/A is an n-category for C an n-category (`wanted-results-literature-compared.md` §2.2). For k = 2 there is another proof, without the gap: `literature-rows-written-out.md` Corollary 12 (unread).*

> **Proposition D.** Let C have a `grpd_k` datum, k ≥ 1, and let t : (X, ⟦Dʲ⟧, Y ▸ C) with j ≥ k. Then the top cell of t is invertible, in its gap.

The datum says this for Y = ⊤. For k = 1 it is Corollary B. So let k ≥ 2.

*Rewritten 2026-12-23 to close gap D-1 (the old step 1 took each number i by itself, and (cells) needs all i at once).*

*Proof.* X\C has the datum too, since its cells in the last slot are cells of C in the last slot. So take X = ⊤, and j = k. The claim is that C/Y has the datum, for every Y.

> **Lemma D1.** If T has the `grpd_k` datum, so has T/I.

*Proof.* Let t : (W, ⟦Dᵏ⟧, I ▸ T). By currying W away on the left, take W = ⊤. By (tensor) t is a cell of T for each pair (a, b) of cells of Dᵏ and I, and as a k-cell of T/I its top cell consists of the cells (top, 0), (top, 1), (top, i), of dimensions k, k and k + 1. Nothing stands to the right of them, so each is invertible by the datum. It remains that such a k-cell is invertible in T/I.
   - *k = 1.* T/I is the limit of two points of T and an arrow between them. An arrow [φ, m] into a limit with φ and m invertible is invertible: its inverse is [φ⁻¹, m*], with m* the inverse of m moved along φ, and the two composites are identities by (unit→).
   - *k ≥ 2.* ⟦Dᵏ⁻¹⟧\(T/I) ≅ (⟦Dᵏ⁻¹⟧\T)/I, since both have the W-points (⟦Dᵏ⁻¹⟧, W, I ▸ T). A k-cell of T/I is an arrow of this object whose ends are constant, since ⟦Dᵏ⟧ is ⟦Dᵏ⁻¹⟧ ⊗ I with its ends collapsed. So the case of arrows applies, with ⟦Dᵏ⁻¹⟧\T for T: the parts at the lower cells are identities, and the others are the three cells above. (The inputs stand in this order: the new direction is to the right of ⟦Dᵏ⁻¹⟧. The decomposition of cells of a cotensor by I is also in the proof of Lemma G of `k-core-by-classifier.md`, with P-3.) ∎

> **Lemma D2.** Let M → N be monic. If N has the `grpd_k` datum, so has M.

*Proof.* Let u : a → b be the universal k-cell of M. In N it is |c| for a cell c : a ≡ b. As M → N is monic, c lifts to M, and |c| ≡ u there, since the object of k-cells of M is monic in that of N too. ∎

> **Lemma D0 (W-2).** Let K → ℕ be a family with fibres K_i. There is U → ℕ, a last structure, such that the points of U over q : W → ℕ are the maps (W ⊗ K) ×_{ℕ×ℕ} ℕ → C. So its fibre at i is C/K_i, with all its cells.

*Proof.* ℕ ↓ W is taken along the diagonal ℕ → ℕ × ℕ. It is W ×_{ℕ×ℕ} ℕ, since ℕ × ℕ is a groupoid.
```
C′  :=  ∀( W;  w : W → ℕ × ℕ;  e : (ℕ ↓ W ▸ C) )
U   :=  ∀( W;  q : W → ℕ;  e : (W, K ▸ C′);  c : e ; π ≡ (q ⊗ p_K) )
```
Every entry starts from W, with fixed objects beside it. A map Z → C′ over Z → ℕ × ℕ is a map Z ×_{ℕ×ℕ} ℕ → C. ℕ ⊗ ℕ ≃ ℕ × ℕ, as ℕ is a groupoid. So the points of U are as stated. If q is constant at i, then (W ⊗ K) ×_{ℕ×ℕ} ℕ = W ⊗ K_i, since K_i is a summand of K, and W ⊗ – preserves coproducts. ∎

*The form with W ×_ℕ K in place of (W ⊗ K) ×_{ℕ×ℕ} ℕ gives the function objects for ×, and not C/K_i. The two agree when W is a groupoid, which is what (cells) uses in step 4.*

1. *Cubes.* Let Q → ℕ be the family of all cubes: Q₀ = ⊤ and Q_{i+1} = Q_i ⊗ I. It is a first structure over ℕ. Also Q_{i+1} ≃ I ⊗ Q_i, for all i at once. For I ⊗ – is a left adjoint, with right adjoint I\–, and I ⊗ (X ⊗ I) ≃ (I ⊗ X) ⊗ I. So it sends Q, the first structure with ⊤ over 0 and the step – ⊗ I, to the first structure with I over 0 and the same step. The family i ↦ Q_{i+1} is that one too.
2. *C/Q_i has the datum for all i.* Let U → ℕ be the family of the C/Q_i, by Lemma D0. Let L → ℕ be the locus of the i where the datum holds, relative to ℕ. It is monic, since the datum is a property. 0 is in L. Over a groupoid the relative and the absolute datum agree, since every cell of positive dimension of the base is invertible (`k-core-by-classifier.md` §4.1). So U_L is an object with the datum, and Lemma D1 applies to it as a whole: (U_L)/I has the datum. It is the family of the (C/Q_i)/I over L, since L → L/I is an equivalence for the groupoid L. A map (W, I ▸ C/Q_i) is a multimap (W, I, Q_i ▸ C), so this is the family of the C/Q_{i+1}, by step 1. So L is closed under successors. ℕ is the first structure with 0 and a successor, so L → ℕ has a section, and L = ℕ. *Here the hypothesis at i is about C/Q_i, and C/Q_{i+1} is made from the same object. With disks in place of cubes it would not be: Dⁱ⁺¹ is made from Dⁱ ⊗ I, with the new direction on the other side.*
3. *From cubes to disks.* The map Q → D over ℕ comes by recursion from the entry of D that is the collapse D_i ⊗ I → D_{i+1}. It is an epimorphism at every i, by the argument with the locus of step 2. So C/D_i → C/Q_i is monic (the family of the C/D_i is by Lemma D0 too), and C/D_i has the datum by Lemma D2.
   - First, G → [D_i, G] is invertible for a groupoid G: at 0 it is trivial, and a map D_{i+1} → G is a map D_i → [I, G] = G. So this is an induction on i for the fixed G.
   - So D_i → ⊤ is an epimorphism: a cell of type ≡ between two constant maps D_i → Z is a map from D_i to the groupoid of cells x ≡ y, so it is one cell x ≡ y.
   - D_{i+1} is D_i ⊗ I with its two ends collapsed to points, a pushout along D_i ⊔ D_i → ⊤ ⊔ ⊤. Epimorphisms are closed under ⊔, pushout, – ⊗ I and composition. So Q_i ⊗ I → D_i ⊗ I → D_{i+1} is one if Q_i → D_i is.
4. *All Y.* Let E be ⟦Dᵏ⟧ with its top cell inverted, so ⟦Dᵏ⁻¹⟧. The claim for all Y is that E\C → ⟦Dᵏ⟧\C is an equivalence, since its Y-points are (E, Y ▸ C) → (⟦Dᵏ⟧, Y ▸ C). By (cells) it is enough to take Y = V ⊗ D_i, for a groupoid V over ℕ. By Theorem C and Theorem C′ of `groupoid-on-the-left.md`, V commutes with ⟦Dᵏ⟧ and with E. So these are the multimaps (V, ⟦Dᵏ⟧, D_i ▸ C), the k-cells of C/D_i over V, and they are invertible by step 3. ∎

**So C/Y has the `grpd_k` datum when C has it.** The graded target clause of `mix` (P with `linv_p`, Q with `linv_q`, Z with `grpd_{p+q}`) is a different statement. No wanted result uses it (`ad-hoc-primitives.md` §2.1), and it is left out on purpose.
