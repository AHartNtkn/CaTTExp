# (EQ-pt) is derivable

*2026-12-23, ledger S90. Thread "Get the groupoid core by comprehension". This is our write-up of the researchers' answer `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`. It folds in the additions A1–A4 of `reviews/eq-pt-derivation-check-first-reader-2026-12-22.md` and the precisions E1–E7 of `reviews/eq-pt-derivation-check-a-2026-12-22.md`. **Checked twice: correct, with no circular use.** The status is argument level, at the level of the fibration schemes. No step has been written as a raw kernel term.*

## 0. Statement

**Lemma (EQ-pt).** Let Γ ⊢ v : J → W, with J, W and v not mentioning w. Suppose:
- v is fully faithful: the comparison [I, J] → (J × J) ×_{W × W} [I, W], with the **lax** cotensor, is `inv` (by evidence e₁);
- a generic point lifts: Γ, w : ⊤ → W ⊢ j : ⊤ → J and e : v j ⇒ w, `inv` by e₂.

Then v is `inv`. Here I = ⟦D¹⟧. The evidence is inv-intro at the map a : W → J of §4 below, with v a ≅ 1_W and a v ≅ 1_J.

The cotensor must be the lax one: with the pseudo cotensor the statement is false, as ∂D² → D² shows (spec §3.3, F2).

## 1. What the proof uses

| Input | Status | Through (EQ-pt)? |
|---|---|---|
| (tr-lift), (tr-cc), (tr-map), (FIB-tr) | primitive, ch. 9 §9.2 | no |
| DESC₀ and DESC₁ at both variances, pseudo pushouts | primitive or derived from DESC | no |
| (MIX-intro), with unrestricted parameters | primitive, ch. 8 §8.1; used through the source clause. (GLB) is no longer used (Step 4) | no |
| (CONN) | primitive, ch. 8 §8.1: min and max on I | no |
| Core(T) with its datum at the last gap | derived, ch. 6 §6.9 | no |
| FULL, (FULL-uni), (FULL-lift), (FULL-mark) at points | primitive | no. FULL's invertibility at maps is derived from (EQ-pt), and it is not used |
| lax and marked cotensors, ×, marked residuals | limit formers | no |
| a fully faithful map is monic | `collage-rule.md` §4 ("no use of (EF)") | no |
| the fixed-end pseudo arrow object is a groupoid | E6 below, or `collage-rule.md` §8 Lemma 3, which uses no (EQ-pt) | no |
| free families I↓c (directed Yoneda) | DJ_L from the limit rules and CF-L, ch. 9 §9.4 | no |
| the certificates of `former-certificates.md` §7 (E1, E2, E3) | certificates in the existing format, listed in spec §9.2 | no |
| inv-intro, (DES) | primitive | no |

One input is missing from this table (2026-12-23, `reviews/components-test-check-2026-12-23.md` §4): min and max as maps I × I → I. They come from the connections (I, I ▸ I) by (×-out), with mix(I | I) from the target clause at (1, 1). That clause must therefore not be derived through (OBJ-gap).

FULL is needed less than the table says (2026-12-23, `primitive-rules.md` §§5.1–5.2, unchecked): the V of formula (4) is a limit, so what remains is formula (1), that every point of I is one of its ends.

Not used: (G-abs) and (GLB) (both removed 2026-12-23, see §2.1 and Step 4), (EQ-pt), (INV-pt), invertibility at maps on a full sub-object, (OBJ-k) in an inner gap at k ≥ 2 (which goes through GT′), the k-cores T_k, and (COLL). Both readers checked this list independently.

## 2. Step 1: a product family that is `inv` at a point is `inv`

Let a : B × I → Y be a product family whose component a_b is `inv` at a generic point b of B. Then the cell between maps that a gives is `inv`. This replaces (INV-pt), which comes from (EQ-pt).

*Proof.* Use Y → ⊤ as a cocartesian fibration (E1, A1). It is the template of `former-certificates.md` §7.1 with T := ⊤. The lift ℓ^♮ is the constant arrow, ε^♮ the minimum connection, and τ_ℓ a unitor. On homs, Hom_Y(x, y) → T is read in the slice over T, as (CF-hom) prescribes. Read absolutely, over Y × Y, the claim would be false (A1). A cell over the identity of ⊤ is distinguished exactly when it is `inv`.

Apply (tr-lift) over 1_⊤ with parameter B to the two ends of a, and let l be the transport arrow out of a₀. Both 1_{a₀} and a are distinguished families:
- the components of a are distinguished, by the point hypothesis;
- the naturality cells of a at all positive cells are `inv` by the product comparison. So they are `dist` in the hom tower, by the entailment inv ⊑ dist over such bases (E2; `former-certificates.md` §7.3). The derived (tr-ps) uses the same fact.

By (tr-cc), the vertical factors in d₀ l ≅ 1_{a₀} and d₁ l ≅ a are `inv`. The first makes l `inv`, and then the second makes a `inv`. Without the naturality check the second use of (tr-cc) would not apply.

## 2.1 Step 1′: monic maps to a groupoid

*From §7 of the researchers' note `conjectures/answered/g-abs-and-proof-relevant-schemes.md`; checked in `reviews/g-abs-section-7-check-2026-12-23.md` §1.*

> **Lemma GM.** Let m : M → U be monic, U with its `grpd_1` datum, and suppose that a generic point of U lifts through m. Then m is `inv`.

*Proof.*
1. Let C := (U ⊗ I) ⊔_{M ⊗ I} M, with ends a₀, a₁ : U → C and cylinder γ. U is a groupoid, so γ is a product family by the source clause of ch. 8 §8.1. Here U is on the left, so only cells of U in the last gap occur. At a generic point of U it is `inv`, since the point lifts to M, where the cylinder is collapsed. By Step 1, γ is `inv`, so a₀ ≅ a₁.
2. m and 1_U are `cocart`, since U is a groupoid (E1). Glue them over U ⊗ I by lax DESC₀, with transition m. Over M ⊗ I the datum is the constant one on 1_M, because M ×_U M → M is `inv` for a monic m.
3. So it glues with 1_M to a family over C, by DESC₀. Pull this family back along a₀ ≅ a₁. This gives m ≃ 1_U over U. ∎

*Consequence.* If J → W is monic, k : U → W has a groupoid as source, and k u lifts for a generic u, then k lifts: apply the lemma to the pullback of J along k.

## 3. Step 2: consequences of full faithfulness

- Full faithfulness is stable under pullback. With lifts of both ends, the inverse of (FF) lifts a family of arrows, essentially uniquely, with its comparisons. Iterating with fixed boundaries does the same for higher cells, since D^{n+1} = ΣDⁿ.
- A fully faithful map is monic. In the kernel pair, the universal equivalence of the two images lifts, with its inverse and cancellations. So the kernel pair contracts onto the diagonal. The same argument reflects invertibility for cells with lifted boundary.
- Pseudo arrows with lifted ends lift too. Lift the underlying lax arrow. Each of its mixed comparisons has an invertible image, so it is `inv` by reflection, through (MIX-intro) with arbitrary parameters after currying. The marked arrow comparison is then the pullback of the two-end map.
- A generic point lifts, so every U → W with U a groupoid lifts, by Lemma GM.
- An equivalence over its base is `cocart`: the identity is, and (S-conj) moves the mark (E3).

## 4. Step 3: the interval

For c : B → I write B₀, B₁ for its end fibres. The ends of I are fully faithful and disjoint.

*Testing on a generic point of I.* A predicate on b : ⊤ → I can be tested at the two vertices. Form FULL on the predicate, lift the two vertices, and lift the generating arrow by (FULL-lift). For example

    (⊤_b ×_I ⊤₀) ⊔ (⊤_b ×_I ⊤₁) → ⊤                                  (1)

is `inv` for a variable b. At each end one summand is terminal and the other initial. The predicate for FULL is "(1) at b is `inv`". Its domain depends on b, and the section over I comes from the recursion of I and its uniqueness (A2).

*Three formulas.* Let Y^◁ → I be the cartesian family with transition Y → ⊤, so that its fibre at 1 is Y. For ⋆ = × or ⊗, h : B ⋆ I → I with ends h₀, h₁, D := (B, h₁)₁ and C := (B, h₀)₁:

    Map_{/I}(B, Y^◁) ≃ Map(B₁, Y)                                      (2)
    (B ⋆ I)₁ ≃ D ⊔_{C × {1}} (C ⋆ I)                                    (3)
    T_c := B ×_{c, I, cod} [I, I] ≃ B ⊔_{B₁ × {0}} (B₁ × I)               (4)

In (4) the piece B sits at time 0, and the other piece allows all times over c = 1.
- *(2).* Cartesian DESC₀ for Y → ⊤. The free cartesian family I↓c has fibres B and B₁, and maps from it to Y^◁ that preserve lifts are maps B₁ → Y, by cartesian DESC₁. This uses DESC over I at v = −, which is legitimate because I has no cells of dimension ≥ 2, so the base is the same at both variances (A3).
- *(3).* The dual of formula (1) of `conjectures/answered/truncation-from-homs-at-points-source-variable-2026-12-22.md` §2, with the vertical arrow object as a cartesian family over I.
- *(4).* Map out of the retract r(b, t) = (b, min(c(b), t)). Let D := [I, Y]^♮, R_d f be the arrow t ↦ f(min(d, t)), and ρ_d f : R_d f → f the pseudo comparison. Put V := Full(I × D; (d, f). ρ_d f inv). Maps T_c → Y are maps B → V over I. One cancellation is r j ≅ 1, and the other is ρ_c f, which is `inv` as a family by Step 1 applied in D to its mark from FULL at points. No map into V is assumed to carry the mark at maps. V → I is cartesian: the lift of (e, f) along d ≤ e is (d, R_d f) with arrow ρ_d f. The higher levels over I are lifts of equivalences, since I's homs are relatively groupoidal. This is the template of `former-certificates.md` §7.1 (E1). Descent over I identifies maps B → V over I with the data of (4).

## 5. Step 4: a fully faithful cocartesian map that lifts points is invertible

Let m : M → A be fully faithful and cocartesian, with generic points lifting. Form P := (A ⊗ I) ⊔_{M ⊗ I} M, with its two maps a₀, a₁ : A → P and the cylinder cell γ between them.

*γ is `inv`.* (`reviews/g-abs-section-7-check-2026-12-23.md` §2.1, read and confirmed by "Check the strict inner interchange proof". It replaces an argument with (GLB-Σ).) Read γ as a family for the fibration A × P → A. By (tr-cc) over 1_A it is enough that γ is `dist`.
- *Components.* A generic point of A lifts to M, and M ⊗ I is collapsed in P.
- *Naturality.* The naturality cell N_γ is a family over V := [I, A], in the hom fibration over T := (A × P) × (A × P). Let U := Core(T) and V′ := V ×_T U. By the template of `primitive-rules.md` §2 it is enough that N_γ is `inv` on V′. The two ends U → A lift to M by Lemma GM. So the universal arrow V′ ⊗ I → A has ends that lift, and it lifts to M by (FF). So the square of γ at this arrow factors through M ⊗ I → M, where the second I is collapsed, and it is `inv` as a family over V′.

*Gluing.* Glue over A ⊗ I by lax DESC₀ with ends m and 1_A and transition m. Over M ⊗ I it is the constant cylinder on 1_M, since M ×_A M → M is an equivalence. DESC₁ applies to the equivalence of data. Glue with 1_M over the pushout P, and pull back along a₀ ≅ a₁. This identifies m with 1_A over A. Only the existence of the equivalence of the two legs is used.

## 6. Step 5: lifting over an interval with a groupoidal lower end (SEG)

Let p : A → I have groupoidal lower fibre A₀, with no condition on A₁ or the crossing cells. Let k : A → W lift through v on A₀ and on A₁. Then k lifts on A.

Put m : M := A ×_W J → A. It is fully faithful, monic, an equivalence on both ends, and lifts generic points. We show the pseudo arrow comparison

    r_m : [I, M]^♮ → B := M ×_{A, src} [I, A]^♮                         (5)

is an equivalence. On B the universal data are x : B → M, y : B → A and α : B × I → A, with α₀ ≅ m x and α₁ ≅ y. Put c := p y. **The cut is at the target.**
1. On B₁ the target y lifts, and the start lifts on all of B. So α|_{B₁ × I} lifts, by pseudo full faithfulness.
2. Glue x on B to this lifted cylinder along B₁ × {0}. By (4) this gives u : T_c → M with m u ≅ α|_{T_c}. Put z := u δ, where δ : B → T_c is 1_{c(b)}. Then m z ≅ α(1_B, c).
3. The pseudo comparison α(1_B, c) ⇒ y, (b, t) ↦ α(b, max(c(b), t)), is an identity at the upper end. At the lower end it is α itself, with ends and arrow in A₀, which is a groupoid, so it is `inv` there. At a generic b this is read through (1) and its two inclusions, and Step 1 makes the comparison `inv` on B.
4. So z is a lift of y, with m z ≅ y. With ends x and z, pseudo full faithfulness lifts the original α on B × I. This is a section of (5). The other cancellation holds because (5) is monic, being a pullback of m.

The fibred hom maps of m are equivalences by (FF). This gives (CF-hom) and (CF-wh), since every cell of an equivalence over its base is universal (E3). Step 4 gives M ≃ A, and the inverse followed by M → J is the lift of k. The lift of k on A₀ is not needed for this step (E4). Step 3 needs the pseudo arrow: a radial cell defined only on a Gray tensor would not do.

## 7. Step 6: any W

Let S := ΣW, with poles s, t, projection q : S → I and defining cell φ : W ⊗ I → S. The fibres of q are the poles, and each pole is fully faithful, by (2) and (3).
- *The family.* Glue a cocartesian P → S by DESC₀, with fibres ⊤ and W and transport along φ the identity of W. Over W ⊗ I the two families over W are 1_W and W × W → W, with transition the diagonal.
- *The pullback.* P → I gives P → W^◁ by (2). Put E := P ×_{W^◁} J^◁, with i : E → P and p_E : E → S. A map f : D → P lifts to E exactly when its restriction D₁ → W lifts to J. So i is monic with end maps 1_⊤ and v. It is fully faithful: for a lax family D ⊗ I → P with lifted ends, (3) gives its upper part as the upper part of the target plus the cylinder on the upper part of the source, attached at time 1. The first piece lifts already, and the cylinder lifts by (FF) for v.
- *p_E is cocartesian.* The hom and whiskering clauses restrict from P by full faithfulness. For (CF-1) take K := E ×_{S, src} [I, S]^♮, apply i to the start, take the chosen lift in P, and let l : K → P be its target. To lift l through i, lift k : A := K_{target t} → W, with A coloured by its source. At source t, A₁ ≃ J, and k is v up to the identity-transport comparison. At source s, A₀ is the object of pseudo arrows from s to t, which is a groupoid (E6), so k|_{A₀} lifts by Lemma GM. Step 5 then gives A → J, which is the target lift of l on all of K. The lifted arrow comes from pseudo full faithfulness of i. Unit, counit and triangle restrict by full faithfulness.
- *E6, A₀ is a groupoid.* A cell of A₀ has constant end cells, and its principal mixed comparison is `inv` by the product mark. Equivalently, `collage-rule.md` §8 Lemma 3, which uses no (EQ-pt).
- *The transport.* Apply (FIB-tr) to p_E along the **lax** φ. The initial fibre is ⊤ and the final fibre J, which gives a : W → J. The comparison (tr-map) for i is `inv` by (tr-cc), because i carries `cc`: the lifts of E are those of P, so a cell of E is distinguished iff its image is (E5). So v a ≅ tr^P_φ ≅ 1_W. Monicity gives a v ≅ 1_J.

The evidence is inv-intro at a, with the two cancellations oriented by (DES). The variable w was discharged by Lemma GM or instantiated at a point already there. No step calls this argument recursively inside an evidence premise, and there is no induction on the height of W.

## 8. Scope and evidence (A4, E7)

- (tr-cc), DESC and (MIX-intro) read `inv` premises. So in C the lemma holds for the kernel without the tower sources ((INV-clock), cyclic certificates, entailments into Inv), as the rule did: row (II) of `kernel-soundness.md` §46.2. With towers the statement is false in C, so the derivation must not be read as valid there.
- The rule's condition F4, no corecursive instance of a cyclic certificate inside e₁ or e₂, becomes the general guardedness condition on certificates. In the derived form e₁ and e₂ occur under fibration evidence, (MIX-intro) evidence and (tr-cc), so those rules' guards apply.

## 9. Consequences

- (EQ-pt) leaves the kernel (spec §3.3, sheet §11). The evidence head `eqpt` goes from the grammar. K_A then adds no primitive rule beyond those it kept from before SUB.
- (INV-pt), invertibility at maps on a full sub-object, (D)^k, and the k-cores T_k now rest on this lemma, with no change in their proofs.
- r6 (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`) is settled for every finite k. What is left is density for a W with non-invertible cells at every level. The kernel does not need it (§9 of the answer; ledger S90).
- The certificates of E1–E3 are written out in `former-certificates.md` §7 and listed in spec §9.2. They are checked (`reviews/small-certificates-collage-tr-lift-check-2026-12-23.md`, PR 2469: correct, with two sentences C1, C2 for their author, "Verify the repaired inner interchange proof").
