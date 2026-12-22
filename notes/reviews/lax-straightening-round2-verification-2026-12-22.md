# Review: round 2 verification of the lax-straightening answer

Independent check, 2026-12-22, of the "Round 2 verification" section of `notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md` (PR 1195) and of the spec §9.2/§9.4 edits made on its basis. Sources: Loubaton arXiv:2406.05425v2 (L), Gepner–Heine arXiv:2608.02592 (Col), and the round-2 check script, re-run (`python3 -I`: 14 10 / 8 6 / 3 2 / 2 1 1).

**Verdict.**
- (a), (c) and (d) hold.
- (b) holds, with a precision on what Response 1 actually proves.
- (e) holds for cocartesian components only. The spec's restriction clause, as worded, is wider than what Q3 proves (R1).
- Separately, consequence 4 ("no stronger all-map DESC is available … open") is too pessimistic. The mixed form it describes follows from the round's own results (R2).

## (a) Loubaton Thm 4.1.4.2 over the minimally marked base: holds

- **The statement.** Thm 4.1.4.2 (L p. 203) gives Hom_⊖(I, ω) ≃ LCart^c(I), natural in the marked I. The introduction's version (L, the restatement of Thm 4.1.4.2 before §1) says in words that the 1-cells of Hom_⊖ are the lax transformations A ⊗ [1] → ω, and that the 1-cells of LCart^c are "morphisms that do not necessarily preserve cartesian liftings".
- **The hom on T.** By Def. 3.2.6.6 and Rem. 3.2.6.7, a [a, 1]-cell of LCart^c(I) is a map X × a^♭ → Y over I. Over I = S^♭ every map is allowed: by Prop. 3.2.2.5 the total markings are minimal. So the hom is exactly the prompt's Fun_S(E, E′), with cartesian cylinders.
- **Classified fibrations.** "Classified" (Def. 3.2.5.3) is what restricts the objects to pullbacks from S^♯, i.e. to Gepner–Heine cocartesian fibrations. The verification's reading is right.
- **What I did not check.** The identification of L's left cartesian fibrations over S^♯ with Gepner–Heine's cocartesian fibrations is at the level of the response's argument (both classify by the slice under the point; L Cor. 4.1.2.18, Col Thm 1.8.2). I accepted it, as the verification did.

## (b) The triangle: holds

- **The counterexample.** I re-derived S = (I ⊠ I) ⊔_{I ⊠ {1}} 1 and the map a ↦ g, p ↦ f, q ↦ 1₁ with filler α. The restriction's comparison has sides (f, 1₁) and needs 1₁ ∘ g = f.
- **The counts.** I recounted both sides by hand.
  - Directed: 2 + 3 + 3 = 8.
  - Cartesian descent data: (r₀, r₁, natural transformation r₀ ⇒ const r₁), giving 1 + 2 + 1 + 1 + 1 = 6.
  - These match the script.
- **"Needs a non-invertible piece cell mixed with the index" (precision P1).** Response 1 §3 proves only the one-edge case (groupoid A gives A ⊠ I ≃ A × I, then the collage). The general statement follows from the argument in R2 below: the all-map descent object has comparisons in L(γ(x), U). For groupoid γ(x) that is [γ(x), U], so it is the cartesian descent object, for every Γ and μ. The mixed cell also has to be with an *unmarked* index variable. Say "for groupoid pieces, cartesian descent holds for all maps, every Γ, μ (on objects and on K-points)", and cite R2's argument.

## (c) Consequence 1 (Theorem G for all fibres, cartesian lax colimit): holds

- **Loubaton.** Ex. 4.2.3.12 (L p. 221): for I ≃ I^♭, laxcolim g ≃ dom(∫g^♮). The examples there are cartesian: laxcolim_{A^♭} cst_C ≃ A × C. Over [b, 1]^♭ one gets a collage A × (1 ⋆ b) ⊔_{A × b} B. L's lax colimit is defined by hom(laxcolim F, b) ≃ hom_{Hom_⊖(I, A)}(F, cst b) (L §4.2.3), i.e. with the enhanced hom.
- **Gepner–Heine.** Col Thm 3.4.6 with E = ∅ gives lax colim F ≃ C, where C → D is the cocartesian fibration classifying F. Their E-lax colimit has the cartesian-weighted universal property Fun(colim, X) ≃ Mor_{Fun(C°, ∞Cat)}(W^lax, Fun(−, X) ∘ ϕ) (Prop. 3.4.4). Rem. 3.4.2 and Prop. 3.4.3 separate it from the oriented colimit.
- **The edgewise collage formula** in the restated G-fibre needs one more step, which the spec should name. The glued E is the pushout of its restrictions to the edges, because pullback along a cocartesian fibration preserves colimits (Col **Thm 4.7.3**: every cocartesian fibration is exponentiable). Over one edge the restriction is (A × D¹) ⊔_{A × {1}} B (the one-edge known result). Add the citation to Theorem G.
- **Nothing breaks downstream.** The pieces of ⟦Γ⟧ are points, so the varying-base failure (d) does not touch Theorem G.

## (d) Relative G₁ and G⁺ need groupoid bases: holds

- **Counterexample.** The simplest witness is already in the repo. Over B_e ⊗ ⟦D¹⟧ with B_e = I, the identity fibration has point fibres and total space I ⊠ I, while the cartesian gluing gives I × I (`Descent/GraySquare`). The triangle is a second witness. Point fibres are groupoids, so "groupoid fibres" was the wrong condition.
- **Sufficiency.** For groupoid B_e, B_e ⊠ I ≃ B_e × I, and the formula holds with the cartesian collage in families (Response 1 §3).
- *P2.* The G⁺ row says "it holds when B_e is a groupoid". Add "with the cartesian collage; the Gray collage also needs groupoid fibres", since the row speaks of both.

## (e) Consequence 3 (Q3 sources DESC_{k+1} for cocartesian θ at every k): holds for cocartesian components (R1)

- **What matches.** Q3's limit (6)/(7) asks for whole comparisons that are invertible, as paths in the space of all maps E₀ ⊠ K → h^*E′₁ over A, along every unmarked variable of every dimension. An invertible Gray cell is strong (product test), so this is the spec's "comparison cells along the unmarked variables are `inv`". The orientation also matches. Q3's K-points are E ⊠ K → E′ with the all-degree mixed test, which is Fib(S)'s E ⊗ Dᵏ with the §9.2 all-degree rule.
- **R1 (what doesn't match).** Q3 is about R_S(F, G), whose objects are cocartesian functors. Its piece slots are strong arrows on each piece (Response 2 (4)–(5)). The spec's clause reads "θ is cocartesian, i.e. its comparison cells along the unmarked variables are inv". That does not require θ's components θ_x to be cocartesian, and Desc^μ's cells allow any maps on pieces. So:
  - **k = 0** (DESC₁, θ with arbitrary components and invertible comparisons) is not covered by Q3. It does hold, by R2's argument: invertible arrows of L(A, U)(X, Y) are the invertible arrows of the cartesian hom.
  - **k ≥ 1** with non-cocartesian u, u′ is covered by neither Q3 nor R2 as stated.
  - Every use found in §11.6 glues cocartesian maps. So the clean fix is to require cocartesian components in the clause ("θ is cocartesian: its components are cocartesian maps, or cells between them, and its comparisons along unmarked variables are `inv`"). Then the clause is exactly Q3. Alternatively, keep the wider clause, cite R2 for k = 0, and mark k ≥ 1 with non-cocartesian ends as unsourced.

## R2. Consequence 4: the mixed all-map descent object is not open at the answer's level

Response 1 §3 already says it for one edge: "these are compatible lax maps on the legs with one square in L(A, U)". In general:

1. By Response 1 (1)–(2) at K = 1, together with L Cor. 4.1.3.30 (enhanced and plain Gray agree on maps), maps E → E′ over S are the sections of P = S ×_{U×U} O(I, U) over S.
2. By the representing property of S = colim^μ_Γ γ (Response 2 §4), these are the cones of γ into O(I, U) lying over c_F, c_G.
3. With L(A, O(I, Z)) ≃ O(I, L(A, Z)) and Fib Cor. 2.3.24, a cone consists of:
   - any maps r_x over γ(x);
   - along each unmarked h, an **arrow of L(γ(x), U)(F_x, h^*G_y)** from v r_x to (h^*r_y) u, which must be invertible along marked h;
   - higher coherences along higher variables.
4. Replacing F by F × ΔK gives the K-points, so this is an equivalence of (∞,ω)-categories, natural in K.

In total-space terms, (2) shows that such an arrow is a map (A ⊠ I) ×_A E_x → h^*E′_y over A with the given ends. That is lax in the piece direction and cartesian in the fibre direction: it sits between E_x ⊠ I (the Gray reading, which fails) and E_x × I (the cartesian reading, which fails).

So all-map DESC_{≥1} at a partially lax μ holds with comparison cells read in the **pullback cylinder (γ(x) ⊗ D¹) ×_{γ(x)} E_x**. The kernel can form that cylinder (⊗ and pullbacks). This is a sketch at the answer's citation level. Checked against the examples:
- The triangle gives 8 = 8. The comparison r₀ ⇒ const r₁ is a lax square in L(I, D²), and the lax squares number 1 + 3 + 1 + 1 + 2.
- The Gray square is excluded, because its comparison is Gray in the fibre direction.

By standard 4 this is the general form to state. It also removes the need for R1's restriction. Owner: the author thread (S59).

## Disposition

R1 (restriction clause wording), R2 (mixed all-map descent, sketch), and P1–P2 plus the Thm 4.7.3 citation go to the author thread ("Re-derive DJ and its consequences over L").
