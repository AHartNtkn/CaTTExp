# Universality in the new kernel: one derivation from (DESC-po) and (DESC-lax)

> **Reading path:** (U1) is now (universal) at ≡, from last structures, and (C2) is Corollary 3 of [`descent-is-effectivity.md`](descent-is-effectivity.md), the reference for descent. Kept for the derivations of the wanted results cited from here.

*2026-12-23, "Extend classifiers and fibration colimits". Argument level. §§1, 4 checked (`reviews/u1-and-effective-quotients-check-2026-12-23.md`, U-1–U-5 applied), unchecked as a whole; the parts reused are checked (below). §1 is also in `descent-and-what-it-gives.md` §5, together with the other consequences of descent; §§2–4 are only here. *(DESC-po), (DESC-lax) and their levels are now the derived operations (DESC), (DESC-maps) of sheet §11, at both variances, and the Lemma of §5.1 is (universal) at → in the form of `descent-is-effectivity.md` Proposition 2, which needs no descent.*

**Sources.**
- K = `conjectures/answered/universality-from-descent-kernel-2026-12-23.md`, checked in `reviews/universality-from-descent-kernel-check-2026-12-23.md` (§§1, 3, 4, 6, 7 hold, with F3–F6).
- Fibrations as (E, p, α, a, Inv(α·ρ)) (`reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3).
- (DESC-po) and (DESC-lax), including their levels k ≥ 1 (`descent-from-algebras.md` §3.2).
- N3 = `alpha-lift-cocartesian.md`; N2 = `collage-equivalence-new-kernel.md`.
- (gen), (img) (`core-and-points-operations.md` §2A, `full-by-image.md`).

No FULL, (G-abs), Dist, test at points, or all-map descent is used anywhere.

## 0. Statements

- **(U1) Pseudo universality.** For a fibration E → S and a pseudo pushout S = S₁ ⊔_{S₀} S₂, the map E|_{S₁} ⊔_{E|_{S₀}} E|_{S₂} → E is invertible. The same holds for finite coproducts, including the empty one.
- **(C2) The relative cylinder.** For a fibration p : E → B, the map c : E ⊗ I → P := (B ⊗ I) ×_B E is the localisation that inverts the family of naturality squares N_θ(d) at vertical arrows. In particular c is epi.
- **(U) The general comparison.** For a finite index context Γ at full marking, colim_Γ[E] → G is invertible, where G is the glued fibration.

## 1. (U1), K §1

1. *Maps are cylinders.* Map_{/S}(X, Y) is the fibre of Fib(S ⊗ I) → Fib(S)² over (X, Y). This is K's (1). Precisely (U-1): the **core** of that fibre is the mapping space, since invertible maps over S ⊗ I fixing the ends are invertible cells of maps. That is all step 3 needs, since invertibility of a map is detected on mapping spaces.
   - (DESC-lax) glues the fibration, and its levels k ≥ 1 glue maps and cells.
   - Uniqueness comes from gluing the identity (§3.2: "uniqueness is derived").
   - In K this was the step that needed descent over an unlabelled arrow with an arbitrary transition. (DESC-lax) is exactly that statement (the check's §1).
2. *Cores over a pushout.* (DESC-po) with its levels shows that Fib(S)'s core is the pullback of the three cores. The same holds for Fib(S ⊗ I), since (S₁ ⊔_{S₀} S₂) ⊗ I = (S₁ ⊗ I) ⊔_{S₀⊗I} (S₂ ⊗ I) by cocontinuity of – ⊗ I.
3. *Maps out of E.* Take X = E and Y = S × Z. By steps 1–2, maps E → Z are pairs of maps out of E|_{S₁} and E|_{S₂} that agree over E|_{S₀} by an invertible cell. So the comparison map is invertible: take Z to be the pushout, and use the two uniquenesses. ∎
4. *Transport facts used.* (tr-nat) holds because α is a map over X and pullback commutes with the comma. Nothing else is used.

## 2. (C2), K §§2–4

*Read against the present sheet (`reviews/c2-present-kernel-check-2026-12-23.md`): it holds, with (lift) at arrows into a limit, and with one lemma added for step 2: a fibration over Q ⊗ ⟦D²⟧ whose 2-cell acts invertibly is pulled back from Q ⊗ I (`universal-from-descent.md`, Lemma 2). That note also gives (C2) and §5.1 by a shorter way (unread).*

1. *The ends of B ⊗ I are B and B.* This is K §2, via T_X, the right adjoint to evaluation at 1, glued by (DESC-lax) at the cartesian variance.
   - Directed Yoneda: p ↓ X is the free algebra, so pseudo-morphisms out of it are maps over X.
   - (tr-lift): N3.
2. *The collage presentation.* (COLL′) holds, K(H_T) ≃ T for every T → I (N2). The bifibration half H ≃ H_{K(H)} is K §2, and its gluing is (DESC-lax).
3. *Crossings of the cylinder.* K's (3): H_{B⊗I} ≃ [I, B] ×_{t,B,s} [I, B]. The check confirms this, given step 2.
4. *Splitting a crossing in P.* K §3, (4)–(6).
   - The lifting fact (5) is the Lemma of N3, applied in 𝒦(W, –).
   - Closure of distinguished cells under composites (the check's F3) is N3 §3.
5. *The universal property.* K §4.
   - Lemma N (F5) is replaced: N_λ(z) is α applied to the naturality cell of (e, u) in p ↓ X, built from N_u(z). α preserves invertible cells, so no certificate and no test at points is needed.
   - (tr-cc) is N3 §3. (INV-fac) is a cell rule.
   - The map out of P uses step 2. The pushout M and the collapse test use only path induction.
   - Result: c is the localisation at N_θ(d), and it is epi. ∎

K §5, the fibrewise form of C2 with the test at generic points, is **not** carried over. (U) does not need it (K's dependency check, confirmed by the check).

## 3. (U), K §§6–7

1. *Epis propagate* (K §6).
   - The composite E ⊗ K ⊗ I → P_K ⊗ I → P_{K⊗I} is c_{K⊗I}.
   - Its second map is (C2) at the base-changed fibration. The pullback of an algebra is an algebra.
   - Epis are closed under – ⊗ I, composites and pushouts. Pushouts of the P_K are handled by (U1).
   - The presentation Dⁿ⁺¹ = (Dⁿ ⊗ I) ⊔_{Dⁿ⊗∂I} ∂I is the defining pushout (F6). So c_v is epi at every Dᵈ⁻¹ and ∂Dᵈ⁻¹.
2. *The comparison* (K §7).
   - Present S by attaching the variables of Γ one at a time, each attachment a pushout along the fold (descent-from-algebras §3.2, "the general row").
   - At each step, (U1) gives the new datum of a map G → Z: a path on P_v between r_x pr_E and r_y E_v, relative to the boundary. For colim_Γ[E] the datum is the same path precomposed with c_v.
   - By step 1, restriction along c_v is an equivalence on those path spaces.
   - Transport along an invertible cocone cell is an equivalence: by the invertible cell α·ρ and the unit a ((tr-comp) with inverse).
   - So the comparison is invertible. ∎

The cartesian statement is the total dual, and it needs both variances of (DESC-po) and (DESC-lax).

## 4. What it gives in `wanted-results.md` §3

| Row | Through | Status |
|---|---|---|
| **Coproducts are stable under pullback** | (U1) over 2 = ⊤ ⊔ ⊤. 2 is a set by Theorem 2 of `archive/homs-of-glued-objects.md` (Hom_2 by (DESC-po) and its Lemma 1), so any map X → 2 is a fibration by Lemma G0 (any map into a groupoid) (U-3; no (coll), no N2). For X → A ⊔ B, compose with A ⊔ B → 2. (A ⊔ B) ×_2 {0} ≅ A is the restriction clause of the glued family with (U1) for its total. The empty coproduct (∅ strict) is not binary (DESC-po): it is the lemma that X → ∅ makes X a retract of X × ∅ ≃ ∅, since X × – has a right adjoint (U-2) | **yes**, from §1 only |
| **A family over a colimit is given piece by piece, with its total space** | Gluing is (DESC-po) itself. The total space is the colimit of the pieces by (U1) for pushouts, and for coequalisers and cell attachments **at full marking by iterated (U1)** (U-4): each attachment is along X × ∂Dⁿ_inv → X × Dⁿ_inv, Dⁿ_inv contractible, and a fibration over X × Dⁿ_inv is pulled back from X. No (C2) | **yes** |
| **ΩS¹ ≃ ℤ** | Theorem 2 of `archive/homs-of-glued-objects.md`, with no universality. (Alternatively: the cover's total space is coeq(ℤ ⇇ ℤ; 1, +1) by iterated (U1), contractible by the null-sequence lemma, Q-3 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`) | **yes** |
| **(J2), joins** | A ∗ B = A ⊔_{A×B} B is a pseudo pushout. The total space of the code family is the pushout of the totals by (U1). The connectivity estimate runs on pushouts of totals and uses truncations: ‖–‖ₙ as initial models and their universal property for maps into n-types (U-5) | **yes** |
| **Quotients of sets are effective** | **All equivalence relations** (U-5): `descent-and-what-it-gives.md` §4.10 builds the family with the quotient by stages, by descent at ≡ and recursion on ℕ; the sequential colimit is a pseudo coequaliser, so its total is iterated (U1). No (DESC-trunc) | **yes** |
| Disjoint coproducts, 0 ≠ 1, ℕ/ℤ/Bool sets | Theorem 2 of `archive/homs-of-glued-objects.md`; no universality, no N2 | not through (U) |
| Finite sets and BAut(F) classify | gluing and univalence; (U1) only in the step "a map into BAut(F) is a family", for total spaces over the cells of a presentation | partly |
| Yoneda; left Kan extension is the Kan extension | `yoneda-kan-and-quotients.md` §§2–3 (checked, pseudo homs): Yoneda from the data alone; Kan from (U1)⁻ and a localisation | **yes** |

**What serves what.**
- Every "yes" above uses (U1), iterated (U1) at full marking (U-4), or no universality at all. (U1) needs only §1: (DESC-po), (DESC-lax), and α as a map.
- **(C2) and §3 at index dimension ≥ 2 serve no row of the list.** The only candidates are the Kan-extension and Yoneda rows, and their need is not established.
- So the expensive part (C2, with N2, N3, (gen) and (img)) is needed only for **lax** colimits; (U) at full marking in every index dimension is iterated (U1). This is the reading of "labelled (pseudo) cell" in `descent-from-algebras.md`'s general row as an invertible globe Dⁿ_inv, confirmed (U-4). None is on the list now. I stop there, as asked.
- The cheap part, §1, is needed by four rows: stability of coproducts, total spaces of glued families, ΩS¹ and (J2).

## 5. (U) at partial marking: the total object as a lax colimit of its fibres

*2026-12-23, for the row "the total object of a family is the lax colimit of its fibres" (`wanted-results-additions.md`). Argument level. **Checked:** `reviews/u-lax-check-2026-12-23.md`: the statement and the counterexample are right; P-1 to P-3 are applied below. This is the one use of (C2) found so far.*

> **(U-lax).** Let Γ be a finite index context with any marking μ, with a family E of fibrations glued to G → S. Then colim^μ_Γ[E] → G is the **localisation at N := ∪_v N_v**, over the unmarked variables v. Here N_v is *defined* as the family that c_{D^{d−1}⊗I} inverts, as produced by the induction of step 3 (P-1). *Lemma (P-3):* N_v is the generic family of naturality cells over the object of vertical arrows of the base-changed fibrations. For d ≥ 2 it also contains the mixed cells with the D^{d−1} directions, and the triple mixed cells. Read at arrows only, point by point, it is too small (`dj-over-l.md` (L1)). Equivalently, G is the colimit of the fibres with cocones that are lax along the unmarked cells of Γ and pseudo along the arrows inside the fibres. At full marking N is empty, and this is (U).

**Why the localisation is needed.** Over Γ = one unmarked arrow, the data is h : F₀ → F₁. The Gray lax colimit is (F₀ ⊗ I) ⊔_{F₀} F₁, while the total object G is the collage (F₀ × I) ⊔_{F₀} F₁. These differ by the mixed cells of F₀ ⊗ I, which are exactly N, and F₀ ⊗ I[N⁻¹] ≃ F₀ × I is Theorem 1 of `product-comparison.md`. So "invertible" is false at partial marking. The Grothendieck construction is the colimit with mixed cells inverted. In Cat_1 the difference does not show, because the components of a lax transformation are strictly natural in the fibre.

**Proof.** This is K §7, steps 1–3, changed at each unmarked v of dimension d.
1. *The base.* The remaining datum of a cocone is now a *lax* path, relative to the boundary. So the new colimit is S′ ⊔ (B_v ⊗ I), glued along B_v ⊗ ∂I ∪ ∂B_v ⊗ I. This replaces the fold.
2. *The total over the new piece.*
   - By (DESC-lax), the fibration over B_v ⊗ I is (E_x|, γ(v)*E_y, transport along v).
   - (U1) handles the pushout that attaches B_v ⊗ I to S′.
   - *The total over the cylinder (P-2).* The total of G|_{B_v⊗I} is the collage P_{D^{d−1}⊗I} ⊔_{P|₁} γ(v)*E_y, with P_{D^{d−1}⊗I} := (B_v ⊗ I) ×_{γ(x)} E_x. This is the Lemma of §5.1, not (U1), and not level 1 of (DESC) either, because maps to Z need not preserve transport.
   - So the new datum of a map G → Z is a map out of P_{D^{d−1}⊗I}, relative to the boundary, with ends r_x pr_E and r_y E_v.
   - (tr-nat) gives the agreement on overlaps, as in K.
3. *The comparison.*
   - For C = colim^μ_Γ[E], the datum is a map out of E_x ⊗ D^{d−1} ⊗ I with the same ends, so it is the datum of G precomposed with c_{D^{d−1}⊗I}.
   - By (C2) (§2, K §4), c is a localisation. K §6 propagates only epis, which gives a monic restriction and not its image. So propagate *localisations with their families* through the same presentation (P-1), using three facts:
     1. Localisations are stable under – ⊗ I, with the family f becoming {f ⊗ 0, f ⊗ 1, f ⊗ i}. This holds because a cell of the lax cotensor is invertible iff its ends and its filler are.
     2. They are stable under composites, with the union of the pulled-back families.
     3. A map of pushout spans that is a localisation piece by piece is a localisation at the union. Restriction is a fibre product of monics.
   - The pushouts of the P_K are (U1), as in K §6. So c_K is a localisation for every K of the presentation, and restriction along c_{D^{d−1}⊗I} is monic on mapping spaces with image the maps that invert N_v.
   - Taking fibres over the prescribed boundary keeps this relative form.
4. *Induction over the variables.* At marked v the step is K's, an equivalence. At unmarked v it is a localisation at that stage's part of N. By facts 2 and 3 of step 3 (not "epis are closed under pushouts"), the comparison is the localisation at all of N. ∎

**Inputs.** (U1); (C2), with N2, N3, (gen) and (img) behind it; the propagation of localisations of step 3; the Lemma of §5.1, through (COLL′); (DESC-lax); and (tr-nat). At full marking neither §5.1 nor the propagation is needed, because the cylinder is then invertible (U-4). This is where the expensive part of §2 is used: (C2) supplies the image of restriction along c, which iterated (U1) cannot.

### 5.1 Lemma: the total object over a cylinder is the collage

> Let F → S ⊗ I be a fibration, glued by (DESC-lax) from (F₀, F₁, h). Then its total object is the collage of h over S ⊗ I: the pseudo pushout ((S ⊗ I) ×_S F₀) ⊔_{F₀-over-1} F₁, along h.

*Proof, through (COLL′).* Checked in `reviews/u-lax-check-2026-12-23.md` §6; its S-1 to S-3 are applied here.
- *The comparison map first (S-1).* Level 1 of (DESC-lax) gives a map (S ⊗ I) ×_S F₀ → F over S ⊗ I: the identity at the end 0, h at the end 1, and σ = refl. Together with F₁ → F, and the pushout property, this gives κ : T′ → T over S ⊗ I, hence over I. Building κ first means the actions on crossings match automatically, which a separate comparison of H_T with H_{T′} would also have to show.
- *Ends.* Over 0 and over 1, κ is the identity of F₀ and of F₁, by the restriction clause of (DESC-lax).
- *Crossings.* A crossing of S ⊗ I factors as c = (b, 1) ∘ (m ⊗ i) ∘ (a, 0) (K's (3)). Transport along it is b_! ∘ h ∘ a_! (S-2). The point where c crosses matters, because h does not commute with transport. By N3, an arrow of F over c from f to y is an arrow b_! h a_! f → y in F₁, so H_T(f, y) is that hom family over the crossings.
- *The same for T′ (S-3).* The inputs are:
  - the end fibres over I preserve pushouts (`groupoid-on-the-right.md`);
  - the homs of a pushout along a cosieve, by (coll), which is a lemma of (DESC-lax);
  - N3 for the pulled-back fibration (S ⊗ I) ×_S F₀;
  - the co-Yoneda reduction along the 1-end, which moves the crossing point to give b_! h a_!.
  Then κ induces H_{T′} ≃ H_T.
- So κ is fully faithful on crossings and the identity on the ends. (COLL′) gives T′ ≃ K(H_{T′}) ≃ K(H_T) ≃ T, and the composite is κ. ∎

*Inputs:* (COLL′) (N2, `collage-equivalence-new-kernel.md`), N3, (DESC-lax) and K's (3). This settles the item "the collage as total space at →" of `descent-and-what-it-gives.md` §7, modulo a check.

**Over a variable base.** Without a universe there is no diagram of fibres. The only reading of the statement takes lax cocones to be maps E → B × Z over B that need not preserve transport. Then it is the universal property of the product, a tautology. Presenting a variable base by cells meets the same obstruction as (gen) (`gen-from-cells.md` §3).
