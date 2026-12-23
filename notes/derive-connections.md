# The marks of min and max from the other rules

*2026-12-23, ledger E32, question (Q) of `primitive-rules.md` §2. Thread "Check the strict inner interchange proof". Argument level. **Read, and not proved** (`reviews/derive-connections-check-2026-12-23.md`): Lemma 4, step 1 fails as argued, so (CONN) stays. **The theorem is withdrawn by its author** (`without-fibration-types.md` §2). Lemmas 1, 2 and Corollary 3 are correct. It would remove (CONN) from the kernel without bringing back (GLB).*

## 0. Result

> **Theorem.** Every cell (X, ⟦D²⟧, Y ▸ I) is `inv`, for arbitrary X and Y. So every multimap (A, W ▸ I) has mix(A | W), by (MIX-intro). In particular min and max have mix(I | I).

`connection-marks.md` proves this with the right parameter Y restricted to U′ and U′ ⊗ ΣB, so with (GLB) on the right. The problem was that Lemma 1 there (parallel arrows of I are equal) is about the last gap only. Here the same is shown in a middle gap. The idea is that a map W → I is determined by the part of W over the end 1, and that this part, for W = V ⊗ I ⊗ Y, is determined by the two ends V ⊗ Y.

*Used:* limits and residuals, (FIB-tr) with (tr-lift) and (tr-comp), DESC₀ and DESC₁ over I at both variances, (DJ-uni), FULL at points, (MIX-intro) with unrestricted parameters. *Not used:* (CONN), (GLB), (G-abs), (EQ-pt), (DJ-sec), Lemma A1, the source clause, the certificate for Y → ⊤.

I has no cells of dimension ≥ 2, so DESC over I is legitimate at both variances (A3 of `eq-pt-derivation.md` §4).

## 1. Facts about I

By Lemma 1, step 1, of `connection-marks.md` (repaired, read twice): 0 ↓ 0, 0 ↓ 1 and 1 ↓ 1 are ⊤, 1 ↓ 0 is ∅, 0 ↓ I ≃ I and I ↓ 1 ≃ I. So the ends are monic and disjoint, and (Ends) holds: every generic point of I is an end (Lemma 4 of `collage-rule.md` §4.1, with this source of monicity).

For an object Z let Z^◁ → I be the cartesian family with transition Z → ⊤, by DESC₀. Its fibre at 1 is Z and its fibre at 0 is ⊤. For c : W → I write W₁^c for the fibre over 1. It is monic over W.

## 2. Maps into Z^◁

> **Lemma 1.** Maps W → Z^◁ over c : W → I are the same as maps W₁^c → Z, by restriction. The same holds for cells, and it is natural in W and Z.

This is formula (2) of `eq-pt-derivation.md`. The proof there uses the free cartesian family with (DJ-sec), which rests on (CONN). Here is one without it.

*Proof.* Let F := I ↓ c → I, by the source. It is cartesian (DJ-cocart_L at v = −), with fibres W at 0 and W₁ at 1, by §1. Let η : W → F be the identity arrows.
- *Existence.* A map W₁ → Z and the map W → ⊤ commute with the transitions. DESC₁ gives a preserving map F → Z^◁. Restrict it along η.
- *Uniqueness.* Let h : W → Z^◁ be over c. Its transport along the comma cell of F, by (FIB-tr) at v = −, is ĥ : F → Z^◁ over I, with ĥ η ≅ h. If every such ĥ preserves cartesian arrows, then it is determined by its fibre over 1, by DESC₁, and that is h restricted to W₁.
- *ĥ is preserving.* Let θ be the image of the universal family of cartesian arrows of F. We show that θ is `dist`.
  - *Components.* By (Ends) there are three cases for the source and target t′ → t in I. If t′ = t, the arrow of F is `inv`, so θ is. If t′ = 0 and t = 1, then θ is an arrow from the point of the fibre ⊤, and its comparison with the lift lies in ⊤.
  - *Naturality, at every level.* Let m → m′ be an arrow of the parameter. If the source of θ_m lies over 0, the naturality cell lies in a hom out of the point of ⊤, which is ⊤ by (CF-hom). If it lies over 1, then all four corners lie over 1, both arrows of F are `inv`, and so is the naturality cell. ∎

> **Lemma 2 (order).** The source and target give an equivalence [I, I] ≃ (I × I) ×_{I^◁} I, where I × I → I^◁ is the map over the first factor with fibre 1_I at 1, and I = ⊤^◁ → I^◁ comes from 1 : ⊤ → I. So for c, c′ : W → I there is an arrow c ⇒ c′ iff c′ restricted to W₁^c is ≅ 1, and any two such arrows are joined by an `inv` cell.

*Proof.* Both sides are cartesian over the first factor, and the map between them is preserving. At 0 it is 0 ↓ I → I, and at 1 it is 1 ↓ I → ⊤. Both are `inv` by §1. DESC₁ makes the map `inv`. ⊤ → I is monic, so ⊤^◁ → I^◁ is, by DESC₁ on the diagonal. So the right side is monic over I × I, and arrows between given ends are unique. The criterion is Lemma 1 with Z := I. ∎

> **Corollary 3.** If c, c′ : W → I have the same part over 1, that is W₁^c ≃ W₁^{c′} over W, then there is an `inv` cell c ≅ c′. It is the identity wherever c and c′ are already identified.

*Proof.* Lemma 2 gives arrows both ways. Their composites are identities by uniqueness, and so is any restriction. ∎

## 3. Parallel arrows in a middle gap

> **Lemma 4.** Let g, g′ : (V, I, Y ▸ I) have the same ends u, v : (V, Y ▸ I), with V and Y arbitrary. Then g ≅ g′, by an `inv` cell that is constant on the ends.

*Proof.* Put W := V ⊗ I ⊗ Y. By Corollary 3 it is enough to show W₁^g ≃ W₁^{g′} over W. By Lemma 1 the object W₁^g represents Z ↦ {maps W → Z^◁ over g}. Let U_u and U_v be the parts of V ⊗ Y over 1 for u and for v.
1. Let J be the residual with maps (S ▸ J) = maps (S, Y ▸ I), and E_Z → J the same residual of Z^◁. E_Z → J is cartesian, as a residual of a cartesian fibration. Read g as an arrow ĝ : V ⊗ I → J from u to v.
2. Maps W → Z^◁ over g are lifts of ĝ to E_Z. By (tr-lift) at v = −, such a lift is a lift ℓ₁ of v together with a vertical arrow from a lift ℓ₀ of u to the transport ĝ*ℓ₁.
3. By Lemma 1, lifts of v are maps U_v → Z, and lifts of u are maps U_u → Z. ĝ* is natural in Z, so it is composition with one map i_g : U_u → U_v.
4. *i_g is the inclusion over V ⊗ Y.* Take Z := V ⊗ Y. The map Z × I → Z^◁ of Lemma 1 (with fibre 1_Z at 1) preserves cartesian arrows, and in Z × I transport does not change the first component. So i_g followed by U_v → V ⊗ Y is U_u → V ⊗ Y. Since U_v → V ⊗ Y is monic, i_g is determined by this. So i_g ≅ i_{g′}.
5. So the functor of step 2, and the object W₁^g, depend only on u and v. The map W₁^g → W corresponds to the lift that comes from 1_W : W → Z, with Z := W, through Z × I → Z^◁. Its vertical arrow is the restriction of the universal cylinder V ⊗ I ⊗ Y to U_u, which does not mention g. So W₁^g ≃ W₁^{g′} over W. ∎

*Example.* V = Y = ⊤: an arrow g of I. If u = v = 1, then W₁ = I. If u = 0 and v = 1, then W₁ is the point 1. The case u = 1, v = 0 does not occur, since i_g would be a map ⊤ → ∅.

## 4. The theorem

Let α : (X, ⟦D²⟧, Y ▸ I). Precompose with the collapse D¹ ⊗ D¹ → D² that contracts D¹ ⊗ {0} and D¹ ⊗ {1}. This gives an arrow g : (V, I, Y ▸ I) with V := X ⊗ D¹, whose ends do not depend on D¹. The degenerate cell on the source face of α gives g′ with the same V and the same ends. By Lemma 4, g ≅ g′, constant on the ends. So α is joined to a degenerate cell, relative to its ends, and it is `inv`, by (S-conj) and (INV-fac). This is Lemma 2 of `connection-marks.md` with Y added.

(MIX-intro) asks exactly that the square sq(t; a, b) : (X, ⟦D²⟧, Y ▸ I) is `inv`, for generic X, Y, a, b. ∎

As in `connection-marks.md` §3, the same holds with I replaced by any Z that embeds in a product of copies of I.

## 5. What to check hardest

1. Lemma 1, "ĥ is preserving": the naturality clause at all levels, as a certificate of (FIB-coind), and that (Ends) may be used there through FULL.
2. Lemma 4, step 1: that the residual by a trailing Y of a cartesian fibration is cartesian over J, with no use of (CONN); and the side on which the vertical arrow of step 2 stands.
3. Lemma 4, step 5: that the comparison W₁^g ≃ W₁^{g′} is over W, and not only an abstract equivalence.
4. That nothing used here rests on (CONN): `derived-rules.toml` has no (CONN) under (tr-comp), (DJ-uni), DJ-cocart_L and (DESC-cc). The use of (Ends) must be read with the source of monicity given in §1, since `truncation-of-initial-models.md` §5.2 uses the meet.

## 6. If it holds

- (CONN) and the evidence `conn` leave the kernel, and (GLB) goes as decided. Existence of min and max as multimaps is the shape-pair row, as now.
- The order becomes: this note, then the certificate for groupoidal bases, then (DJ-sec), Lemma GM, (EQ-pt), Lemma A1 and the rest. Nothing here uses the later items, so the concern N1 of `reviews/g-abs-uses-check-2026-12-23.md` does not arise.

| Item | Owner |
|---|---|
| Independent reading | requested from the coordinator |
| The entry in `derived-rules.toml` and the spec change, after the reading | this thread |
