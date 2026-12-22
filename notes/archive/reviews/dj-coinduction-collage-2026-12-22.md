# Review: F1 by coinduction (§12.4) and the cartesian collage (§15) in `dj-over-l.md`

Independent check, 2026-12-22, of `notes/dj-over-l.md` §12.4 and §15 as on main.

**Verdict.**
- **§12.4 is correct at sketch level.** All three checks asked about pass: orientation, Lemma P, and Lemma H's recursive clause. One step should be restated. The "Σ of fibres over fixed endpoints" should be a **pullback** of r_d(q) (A2). The coinduction should run over the class of pullbacks of r_d's (A3).
- **§15 is correct at sketch level.** Its two named points hold: the descent along A ⊠ D¹ → A × D¹, and the cartesian product in the one-vertex gluing. Three steps are unstated:
  - cocartesian maps over a μ = all colimit are detected on the pieces (B1);
  - (D-cc) applies over A × D¹ only after pulling back to A ⊠ D¹ (B2);
  - CF-1 is derived from the hom formula (B4).
- One step simplifies: over ⟦D¹⟧, CF-hom is trivial (B3).

## §12.4: r_d : B_d → p ↓ X is an equivalence

**(i) Orientation: correct.**
- *Top level.* A morphism of the lax cotensor [⟦D¹⟧, E] from γ̃ : e → ℓ to γ̃′ : e′ → ℓ′ is (u, w, τ : w γ̃ ⇒ γ̃′ u). This is `conventions.md` §3's lax square, G f ∘ α_x ⇒ α_y ∘ F f, with ends u, w and components γ̃, γ̃′. So the morphism has the same shape as p ↓ X's σ : v γ ⇒ γ′ · pu. In Lemma H the connecting cell τ has its *target* γ̃′ u fixed (u is given) and its source w γ̃ free over v γ. Lifts with target fixed are what a GH-cartesian q provides.
- *One level down.* The cartesian case runs the same way with the fixed end flipped. For a cartesian σ̃′, the dual of Lemma P is applied to u ↦ σ̃′ u, so the next connecting cell has its *source* fixed. That is the cocartesian variance, matching CF-hom's alternation.
- *Duality.* GH-cartesian is the coop dual (Def. 3.2.3), and (A ⊗ B)^{coop} ≅ A^{coop} ⊗ B^{coop}, so the dual statement uses the same lax cotensor with I reversed, not the oplax one. The oplax comma would ask a cartesian q for lifts with source fixed, and q has none. This is consistent with R1's calibration.
- *Check against the spec's convention for p ↓ X:* E ×_X [⟦D¹⟧, X] with the source at e. The same lax cotensor is used throughout.

**(ii) Lemma P: correct.**
- *The hom equivalence holds.* The spec's warning is that a lax adjunction gives hom-wise adjunctions, not equivalences. Here both transformations are pseudo: the unit is invertible (hence pseudo, `Locality/LaxInvertible`), and ε^♮ is marked `inv`. So the hom-wise adjunction is an equivalence, at every generalised element. This is exactly what the marked clause buys, and it should be said in one line.
- *Computing the two homs.* [⟦D¹⟧, E]^♮ is the cotensor with the generator of D¹ marked. By the product test (round 2, Response 2 §2) it is the cartesian Fun(D¹, E). So its hom is the strict pullback of homs, the cartesian line of Cor. 2.3.24:
  - Hom(γ̃, 1_{ℓ′}) ≃ Hom(ℓ, ℓ′) ×_{Hom(e,ℓ′)} Hom(e, ℓ′) ≃ Hom(ℓ, ℓ′);
  - likewise Hom_{(p↓X)^♮}((e, γ), (ℓ′, 1)) ≃ Hom(e, ℓ′) ×_{Hom(pe,x′)} Hom(x, x′).

  The lemma follows, as an equivalence of hom ω-categories, not only of their objects.

**(iii) Lemma H's recursive clause is B_d(q): correct**, with the fibred-hom reading (review F2b). B_d's (n+1)-cells have distinguished fillers at every level, and the filler component of a hom cell is a cell of [I, Hom(e, ℓ′)]. CF-hom defines q's level-k distinguished cells as E's level-(k+1) ones, so the condition is exactly membership in B_d(q).

**A2 (restate the hom step as a pullback).** "Σ_{u,v} of fibres", read for ω-categories, is a fibrewise statement, and a fibrewise equivalence over a base is not an equivalence without fibration hypotheses. The cleaner statement needs none. Write H := Hom(e, ℓ′) and B := Hom(pe, x′).
- By Cor. 2.3.24, Hom_{[D¹,E]}(γ̃, γ̃′) ≃ Hom(ℓ, ℓ′) ×_H [I, H] ×_H Hom(e, e′).
- Substituting Lemma P, Hom(ℓ, ℓ′) ≃ H ×_B Hom(x, x′), gives

  Hom_{B_d}(γ̃, γ̃′) ≃ (Hom(x, x′) × Hom(e, e′)) ×_{B × H} B_d(q),
  Hom_{p↓X}(rγ̃, rγ̃′) ≃ (Hom(x, x′) × Hom(e, e′)) ×_{B × H} ([I, B] ×_{B, tgt} H),

  along (– ∘ γ) × (γ̃′ ∘ –) and (source, target).
- r_d on homs is the base change of r_d(q) : B_d(q) → [I, B] ×_B H.

**A3 (the coinduction).** Run it over the class 𝒲 of base changes of r_d(q), for all q satisfying CF-1, CF-hom and CF-wh in either variance. The class is closed in the way the coinduction needs:
- Members of 𝒲 are essentially surjective, by CF-1 of q. Essential surjectivity is stable under the (homotopy) pullbacks of the kernel.
- The hom maps of a base change are base changes of hom maps.
- By A2, those are again in 𝒲.

So the coinductive definition of equivalence (chapter 7) applies to every member, r_d in particular. This needs CF-hom's tower data to be, at each level, the (dual) marked adjunction, so that Lemma P applies there. As far as I can tell, that is how spec §9.2 reads.

**Consequences paragraph.** h = r_d⁻¹(radial family) is fine. "Strongness" is then automatic, since h lands in B_d. DJ-uni_L from "maps into B_d over p ↓ X are unique" is right in outline. It should say that it uses r_d being an equivalence *over* p ↓ X, i.e. the fibre of r_d over the radial family is contractible.

## §15: G₁-tot for the cartesian collage, and lists

**Step 1, the descent of P_a's A × ⟦D¹⟧ piece: holds.**
- *Why A × ⟦D¹⟧ is reachable.* A × ⟦D¹⟧ is A ⊠ ⟦D¹⟧ with its mixed cells inverted (product test at T = I; C1′). So it is a pushout, and DESC₀ at μ = all applies. A fibration over A ⊠ ⟦D¹⟧ extends iff it extends over each inverted mixed cell. Over a cell, it extends iff its transport along that cell is invertible.
- *What that transport is.* Along the mixed cell at an n-cell of A, the transport is f_*'s naturality there. It is invertible iff f_* preserves the distinguished cells at that level. f_*(a′, φ) = (a′, fφ) preserves identity and invertible fillers at every level, because f is a functor.
- *The lemma §15 owes* is therefore: "a fibration over D^{n+1} whose transport along the top cell is invertible extends over D^{n+1}[top⁻¹]". That is a localisation statement for fibrations. It holds at citation level, since Fun(C[W⁻¹], U) → Fun(C, U) is the full subcategory of W-inverting functors. In house it is one more DESC-type fact. Only the "if" direction is used, as §15 says.

**Step 2: holds, with B1 and B2.**
- *The free property.* The free property must be for **cocartesian** maps: DJ's Yoneda is Fun^{cc}_A(a ↓ A, Q) ≃ Q_a.
- *The computation.* At the A × ⟦D¹⟧ piece, the invertible comparison v r₀ ≅ r₁ f_* is a cell between cocartesian maps out of a ↓ A. By DJ, it is an equivalence v(q₀) ≅ q₁ in Q_{fa}. So the data is Σ_{q₀, q₁} (v q₀ ≅ q₁) ≃ Q_{(a,0)}, as claimed.
- **B1.** (D-all) gives compatible pairs of *all* maps over the pushout. Restricting to cocartesian maps needs the fact that a map over S = colim S_i (μ = all) is cocartesian iff its restrictions are. At citation level this is straightening (Fun(–, U) sends colimits to limits). In house, it is not given by DESC₁ as stated, since DESC₁ says nothing about the output v being cocartesian. Using "every arrow of Coll(f) is a composite of piece arrows" would be circular, because that is what Step 3 computes. State it as a lemma, or add "v is cocartesian when the θ_x are" to DESC₁ at μ = all.
- **B2.** (D-cc) is DESC at a lax marking, and A × ⟦D¹⟧ is not of the form colim^μ γ. Apply it after pulling back along π : A ⊠ ⟦D¹⟧ → A × ⟦D¹⟧. On cocartesian maps π^* is fully faithful, because π is a localisation, so cartesian Fun(–, U) turns it into a monomorphism. Say this in one line.

**Step 3: correct.** The fibres of P_a and P_b are as stated. P_b's A × ⟦D¹⟧ piece (∅, f^*(b ↓ B)) has the vacuous cocartesian transport, and its free property is immediate. No groupoid hypothesis enters.

**Step 4: correct, with B3 and B4.**
- **B3 (simplification).** Over ⟦D¹⟧ every hom of the base is a point or empty. So CF-hom holds trivially: every map to a point is a fibration with identity lifts. The appeal to Lemma A is unnecessary. Only CF-1 needs checking.
- **B4.** "Its universal property is the hom formula" is the converse of Lemma P (§12.4): pointwise hom pullbacks give the marked adjunction ℓ^♮ ⊣ r^♮. This needs the pointwise lifts to assemble into a functor on (p ↓ X)^♮. That is standard (pointwise left adjoints assemble), but it is a step, and it is used here and in G generally. It belongs next to Lemma P.
- *The comparison.* Uniqueness of gluing applies as stated: an invertible θ is cocartesian, so DESC₁ is available.

**Lists over a directed B: correct.**
- *Fibrations over L_B.* By DESC₀ and DESC₁ (for invertible maps) over the pushouts, a fibration over L_B with fibre N at x is a fibration over B ⊠ ⟦D¹⟧ with both ends B × N. That is one map B × N → B × N over B, i.e. a functor B × N → N. The product is cartesian because the Gray direction of B ⊠ ⟦D¹⟧ is in the *base*. The fibres over B are B × N, and maps over B between them are cartesian. Desc^μ allows any map over an unmarked arrow, so non-cocartesian actions are included.
- *Maps between them.* Cocartesian maps over L_B are, by (D-all) and (D-cc) (with B1, B2), algebra maps (g, with act′ ∘ (B × g) ≅ g ∘ act).
- *The free one.* x ↓ L_B is free on a point by DJ. So its fibre M = Hom(x, x) is the free (B × –)-algebra on ⊤, i.e. the initial (⊤ ⊔ B × –)-algebra, which is ∐ₙ Bⁿ.
- *Cross-check.* Composition in an ω-category is a functor from the cartesian product, so Hom(x, x) of a B-labelled loop is ∐ Bⁿ with cartesian powers, as expected.

## Disposition

A2, A3, the Lemma P remark, and B1–B4 go to the author thread. None of them changes a conclusion. B1 and B4 are real (small) lemmas to write. The others are rewordings.
