# Check of `kernel-soundness.md` §§22–23 and the homotopy-canonicity prompt

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Level: paper argument, nothing formalised. ORW = Ozornova–Rovelli–Walde, arXiv:2603.11005v2, read for the statements cited.

| Item | Verdict |
|---|---|
| §22 Q0 | true; the product statement is not in ORW, short proof in §1 |
| §22 Q1 | true; the sketch has a gap at the object level, replaced by the proof in §1 |
| §22 DESC₀, -tr in D | pass, given Q1 |
| §22 DESC-univ in D | conclusion holds; **the argument given does not prove it**, short proof in §1 |
| §23.1 freeness of N⟦Θ⟧ | holds after redefining "hom-coherence"; the proviso is not needed |
| §23 "Where it stalls" | **wrong**: the r5 result it says is unknown is verified, and removes the obstruction |
| §23 route (G2), functor 𝓛N | **gap**: N is not a functor into strict CaTT maps; repair in §3 |
| §23 step 2 | limits and DESC justified wrongly, repaired; **⊗, \, / and the multimap judgment are missing** |
| §23.2 (PR 1424, added during this check) | sees the strictness problem, but **the fix has a gap**: the cells of NΓ are not defined (§3) |
| Consistency with corrected S40.1 | consistent |
| Prompt | rewritten in place; **ready to send** |

## 1. §22: the transfer to coinductively complete categories

C is the inductive theory, D ⊂ C the coinductively complete objects, Q the reflection. Facts from ORW: the units A → QA are ∞-surjective (Prop. 5.29, as used in the proof of 5.30), and an ∞-surjective map between objects of D is an equivalence (Lemma 5.28). Two precisions on the note's wording. Q is the localisation at the ∞-surjective maps, but the maps it inverts are those that are ∞-surjective *up to coinductive isomorphism* (Cor. 5.31, Remark 5.32), which is a larger class. And the ∞-surjective maps are lifting-defined (every k-cell between images of parallel cells lifts), so they are stable under composition, under **every base change**, and under passing to homs.

**Principle (P).** If f : A → B is ∞-surjective and B ∈ D, then f is the unit, i.e. B ≃ QA. *(Factor f through QA; the map QA → B is inverted by Q and lies in D.)*

- **Q0.** A × B → QA × QB is a composite of base changes of units, hence ∞-surjective, and its target is in D. By (P), Q(A × B) ≃ QA × QB. ∎
- **Q1.** *Gap in the sketch.* It factors a coinductively invertible e → e′ as a cocartesian lift followed by a map in the fibre, and uses completeness of the fibre. That needs the second map to be coinductively invertible *in the fibre*, and its inverse data are only given in E. *Proof without this.* Since S ∈ D, E → S factors through u : E → QE. For a point s, E_s → (QE)_s is a base change of u, so it is ∞-surjective between objects of D, hence an equivalence. So u induces an equivalence on spaces of objects. On homs, Hom_E(e, e′) → Hom_{QE}(ue, ue′) is ∞-surjective with target in D, so by (P) it is again a unit. Hom_E(e, e′) → Hom_S(pe, pe′) again has base in D and complete fibres (they are homs of fibres, by CF-hom, in the alternating variance), and the same holds at every further level. So by induction on n, u induces an equivalence on spaces of n-cells for every n, hence is an equivalence. ∎
- **DESC₀.** Pass. Cat_D is complete: its homs Fun(A, B) are, and a coinductively invertible functor A → B has fg ≃ 1 and gf ≃ 1 because Fun(A, A) and Fun(B, B) are complete. The lax form uses in addition that ⊗ descends to D, i.e. that S ⊗ – sends units to maps inverted by Q. That is Campion's Gray tensor on the coinductive version, already assumed by Theorem K; cite it here.
- **DESC-univ.** The argument given ("Q preserves products and cocartesian fibrations are exponentiable", then "locally a twisted product") is not a proof. The statement is immediate from (P). Let S = colim_D γ, S′ = colim_C γ, so S = QS′, and let p : E → S be cocartesian with E ∈ D. The map E ×_S S′ → E is a base change of the unit S′ → S, hence ∞-surjective, so E ≃ Q(E ×_S S′). By universality in C, E ×_S S′ ≃ colim_C (E ×_S γ(x)). Hence E ≃ colim_D (E ×_S γ(x)). ∎ Exponentiability is not used.
- **DESC-tr.** Pass by Q1, since groupoids are in D.

## 2. §23.1: N X is free on its neutral cells

True, with three corrections.

1. **Wrong map cited.** t : 𝕋_L → 𝕋 is the change of coherator. It sends L-heads to CaTT terms, and t* turns CaTT models into L-models. The CaTT structure on a hom comes from *suspension*, (Θ, A) ↦ (ΣΘ, ΣA). That every suspended CaTT head is an L-head is `Gray/SingleHom` and `archive/conjectures/single-hom-conservativity.md`.
2. **Hom-coherences must be defined as heads in the image of Σ.** "Context a suspension" is too wide. The unary composite coh_{D¹, x→y}[f] and the unitor coh_{D¹, 1_x∗f → f}[f] are over D¹ = ΣD⁰ and are not suspensions of CaTT heads: the first would come from "coh_{D⁰, ⋆}", and the type of the second uses an identity at the pole. Under the note's wording these cells are neither neutral nor CaTT operations of the hom.
3. **The proviso is not needed.** Bijectivity with the single-hom heads fails, by the two examples, and freeness does not require it. It needs only that Σ is injective on heads, which is syntactic, and that its values are admitted, which is 1. Every other head is neutral, i.e. one more generator.

With this, steps 1–4 are right: the decomposition is unique, arguments are smaller, the boundary has lower dimension, and (U) in Known (X) covers infinite computads.

**Against the corrected S40.1.** No conflict. The reverse interchanger D² → D² ∨₀ D² is, as a cell of the hom 𝒦(⊤, ⟦D² ∨₀ D²⟧), the suspension of a CaTT coherence. So it is a hom-coherence of N⟦Θ⟧, and L admits it, because inside one hom L's side condition is CaTT's. It is not an L-term over Θ itself. The gluing conclusion produces a CaTT term over Θ, which is the corrected C5⁺.

## 3. §23: the gluing

**The stall was not real.** The note says that the derived adjunction between CaTT models and (∞,ω)-categories is not known to be an equivalence, and that no model structure is known. Both are answered and verified in `conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md`: Mod(CaTT)[W⁻¹] ≃ ∞Cat^coind, Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪 (Known (X)), and full model structures with every object fibrant (Q2). The derived unit is therefore an equivalence at every model, cofibrant or not. E11's text for (S1) is stale in the same way.

**Gap: 𝓛N is not defined on maps.** For a closed f : X → Y, post-composition N X → N Y does not preserve hom-coherences strictly. f ∘ coh[σ] has a composition head, so it is neutral, while coh[f ∘ σ] is a hom-coherence; they are connected by an invertible cell but are not the same term. So N is not a functor from 𝓕 to CaTT models and strict maps, 𝓛N has no value on f, and the comma 𝒱 ↓ 𝓛N is not defined.

**Repair.** Use the directed comparison instead of the one-hom one. 𝓕 is an L-model. Let 𝓕̂ be the oriented category it presents under Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪. The derived unit is an equivalence on homs, so 𝓕̂(X, Y) is presented by 𝓕(X, Y), and equivalences between closed cells are derivable invertible cells. Put G := 𝓕̂(⊤, –) : 𝓕̂ → 𝒱. It is a representable functor of oriented categories, so it is coherent by construction. Glue along G. Then §23.1 is not needed at all.

**Step 2 over G, former by former [sketch].**

| Former | Glued interpretation | Status |
|---|---|---|
| ⟦Θ⟧ | (Free_∞(Θ), ⟦Θ⟧, e). Maps to (S, X) are Θ-diagrams in S ×_{GX} 𝓕̂(⊤, X), by the universal properties on both sides, using G⊤ ≃ 1 | holds |
| limits | S-part lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ). This works for any G, and is lim Sᵢ because the representable G preserves limits. The note's reason (N representable, hence 𝓛N preserves limits) fails: 𝓛 is a left adjoint | holds |
| colimits | (colim Sᵢ → colim GXᵢ → G colim Xᵢ) | holds |
| FULL, SUB | components, with the mark required in both | holds |
| ⊗, \, /, multimaps | **not in the note.** Gluing along a lax monoidal functor: (S ⊗ T → GX ⊗ GY → G(X ⊗ Y)), and (S\T) ×_{S\GY} G(X\Y). Theorem S40(a)′ part 3 does this for chapter 8 alone, over the nerve on grids | **open:** 𝓕̂ as a monoidal oriented category, and G lax monoidal on it |
| INIT | (μ_𝒱 → G μ_𝓕), the unique algebra map. It needs G μ_𝓕 to be an algebra: S(GX) → G(SX) for sources (from colimits and ⊗), and G(TX) → T(GX) for targets (an equivalence for limits and cotensors). A map to a glued algebra (A_𝒱 → G A_𝓕) exists and is unique because μ_𝒱 is initial. "Initial over 𝓛N(μ_𝓕)" is the same object | holds, given the ⊗ row |
| DESC | a fibration over (S → GX) is E_𝓕 over X, E_𝒱 over S and a map E_𝒱 → S ×_{GX} G E_𝓕 over S preserving cocartesian cells. Descent is componentwise. It needs only that G preserves pullbacks, which it does; no lex property of 𝓛 and no preservation of colimits | sketch, to write out |
| BREP-β | Theorem R over Gl | sketch; inherits the open rows |

**Strictness.** The syntax must be interpreted in Gl with strict substitution, and over the tautological interpretation of 𝓕 in 𝓕̂. Otherwise the second component of ⟦e⟧ is only *some* interpretation of e, not e itself.

*§23.2's proposal.* It glues along contexts, with NΓ the closed substitutions into Γ, because substitution acts strictly. That is right on the points of NΓ. But NΓ is said to be "a CaTT model in the evident way", and it is not evident. A cell σ ⇒ σ′ of NΓ has to be a transformation of Γ-diagrams (for a variable f : x → y, a cylinder cell over f). For a context map τ : Γ → Δ to act on it one needs the naturality cells τ↑ of the terms of τ. Those are chosen terms, and neither (τ ∘ ρ)↑ = τ↑ ∘ ρ↑ nor compatibility with the CaTT operations on NΓ holds strictly. So the same failure of strictness returns one dimension up. For Γ = (x : ⋆) the cells of NΓ are not specified at all. "§23.1 applies componentwise" and the fibration argument both use this undefined structure. (The conjugation argument itself, that invertible cells lift, is fine.) Its lexness argument for 𝓛 is not needed with G, which preserves limits.

*Expected route.* 𝓕 is free as an L-model on its cells whose head is not an L-coherence, by the argument of §23.1 (heads are syntactic, no relations). So it is computad-cofibrant, and by Known (X) the *actual* unit 𝓕 → S_L(Y) is a strict map in W_L, with Y an algebraically fibrant presentation of 𝓕̂. S_L(Y) has strict substitution, so this is a strict tautological interpretation. Then present Gl → 𝓕̂ by a fibration over Y and choose Theorem K's fillers over those already chosen for the base, as §21 item 3 does for faces of cubes. This has not been written out: in particular, the structure of the formers on S_L(Y) must be chosen to be the image of the syntactic one.

**The last step holds.** ⟦e⟧ gives x ∈ Free_∞(Θ) with s(x) ≃ e in G⟦Θ⟧. C5-full's comparison gives a CaTT term w with x ≃ w, so e ≃ w[η] in 𝓕̂, i.e. derivably. For cells of dimension ≥ 1 the statement must fix the ends: C5⁺ should be stated as "F(Θ) → N⟦Θ⟧ is an ω-weak equivalence". "Every closed cell is connected to some w[η]" does not typecheck when the ends are not themselves of the form t[η].

**Status of C5⁺:** open. It is reduced to the ⊗ row, strictness, and writing out DESC and BREP-β.

## 4. The prompt

Rewritten in place. Defects found in the old text:

- **Question 1** quantified over "any extension by formers of kinds 1–5", with rules described only loosely, and used the ill-typed form of canonicity for higher cells. It now asks whether F(Θ) → T(⊤, ⟦Θ⟧) is an ω-weak equivalence, for formers given by their universal properties in an oriented category, and for a general criterion.
- **Question 2** presented a dichotomy (glue CaTT models or (∞,ω)-categories) that rests on the unknown removed in §3, and a belief about cofibrancy that is no longer relevant.
- **Labels.** The unit theorem was attributed to Fujii–Hoshino–Maehara, who only define the equivalences; it is ours and unpublished. Soundness was labelled "known"; it is at sketch level (Theorem K), and now says so.
- **Missing.** The biclosed structure had no internal homs' universal property and was folded into the limits item. The chapter 8 case is proved and is now listed as known.
- The question now comes first.

**Already answered?** Not found. Our C5-full and Theorem S40(a)′ are partial cases and are stated as known. Search of 2026-12-22: ICaTT is conservative over CaTT (arXiv:2602.16602, Cor. 6.2) but has none of these formers; Bocquet (arXiv:2311.05849) proves homotopy canonicity for HoTT by gluing over a strict Rezk completion of the syntax, which is the analogue of passing to 𝓕̂ in §3. Mikhail's lax limits in CaTT (arXiv:2412.13310) do not discuss conservativity or canonicity.

**Ready to send.** The in-house route of §3 looks workable, so it should continue in parallel.

## 5. Open items

All with "Prove the whole kernel sound", the owner of E11 and C5⁺: fold §1 into §22; replace 𝓛N by G in §§23 and 23.2 and correct §23.1, keeping its L-model form for strictness; the ⊗ row; strictness of the glued interpretation; DESC and BREP-β over Gl; the stale (S1) text of E11.
