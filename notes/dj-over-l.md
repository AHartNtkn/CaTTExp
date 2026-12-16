# DJ and cocartesian fibrations over uniform L

*Ledger S58 (and S59(a) in part). Thread "Re-derive DJ and its consequences over uniform L" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbEQqiZvEqQp4brkvZyQ3EaF`), 2026-12-16. Agda: `src/CaTTExp/Descent/DJLaxCounterexamples.agda`.*

## 0. Summary

The S56 audit found that the Riehl–Verity derivation of DJ (spec §9.4) is P-only, because step DJ-sec uses middle-four interchange of the non-invertible cocartesian lift χ_φ. Working it out over L shows that the problem is earlier and larger, and also that it has a repair.

1. **The definition of cocartesian fibration in spec §9.2 is too weak over L** (§2). Over L a "left adjoint with invertible unit" to r : [⟦D¹⟧, E] → p ↓ X is a *lax* adjunction (its counit is a lax transfor). In the lax model 𝒢 = 2-Cat (strict 2-categories, lax transformations), the map E → ⊤ for a four-arrow E has two non-isomorphic such left adjoints. Under one of them the lift of an identity is a non-invertible arrow, and DJ-sec fails already over C = ⊤. So the §9.2 definition does not determine the cocartesian 2-cells. **Agda-checked** (`Part1`).
2. **DJ-cocart as stated is false over L** (§3): "every 2-cell into a ↓ C is π_a-cocartesian" fails in the lax slice of the walking 2-cell, which has a non-invertible 2-cell over an identity. The correct clause: the π_a-cocartesian 2-cells are those whose lax-square filler is invertible. **Agda-checked** (`Part2`) in the classical 1-dimensional sense of cocartesian; the step from CF-L-cocartesian to that sense (in a locally posetal antisymmetric 2-category) is on paper.
3. **DJ-uni as stated is false over L** (§4): extensions of ρ : h ι ⇒ h′ ι to lax cells h ⇒ h′ over C are not unique (a collage over D¹ with a non-invertible vertical 2-cell has two). They are unique among extensions whose square against the universal cocartesian cell is pseudo. **Agda-checked** (`Part3`).
4. **Repair (CF-L), §2.3.** Add to the definition that ℓ restricts to the marked (pseudo) comma and cotensor, with a pseudo counit there. This excludes the spurious structure, holds for identity lifts, for every comma projection π_a (§3.2), and in Cat_ω (classical cocartesian arrows have the hom-wise universal property).
5. **DJ_L, §5.** With CF-L, a corrected DJ (DJ-cocart_L, DJ-sec_L, DJ-uni_L) is derived over L by the Riehl–Verity argument run on the marked cotensors, using interchange only with an invertible factor. The step S56 flagged (interchange of χ_φ with τ) becomes, for the cells τ that DJ-sec_L needs, an instance of "ℓ preserves pseudo squares", which is part of CF-L.
6. **Downstream, §6.** Encode–decode uses DJ only through DJ-sec_L and the invertible case of DJ-uni_L for endomaps of a ↓ ⟦Γ⟧, so encode–decode, T-graph, T-loc and ℤ ≃ Hom(x, x) are derived over uniform L (sketch), given CF-L. G₁-tot, G, G⁺ and object-indexed colimits for a general index wait on the open step of §4.2.

Status: findings 1–3 are Agda-checked in finite models. Items 4–6 were independently checked (`notes/reviews/dj-over-l-2026-12-16.md`). §2.3, §3.2 and DJ-sec_L are correct (sketch). **DJ-uni_L as first stated was false**: the review gives a CF-L fibration over D² with two cocartesian-preserving maps h₀, h₁ out of 0 ↓ D² that agree at ι and have no lax transformation h₀ ⇒ h₁ extending the identity. §4.2 now restates it for *strongly cocartesian* maps, and whether DJ-sec_L's h is strongly cocartesian is open. The outbox prompt is rewritten around CF-L (§7).

## 1. Setting and conventions

**The model 𝒢.** Strict 2-categories, strict 2-functors, lax natural transformations and modifications, as a category enriched over 2-Cat with the lax Gray tensor. It is the strict, 2-truncated shape of the kernel's ambient: cells between maps are lax, interchange of two cells across an object is a directed 3-cell. Every counterexample below lives in a locally posetal 2-category with antisymmetric homs (at most one 2-cell between two 1-cells, invertible 2-cells are identities), so all 2-cell equations hold and every axiom reduces to the existence of 2-cells.

**Orientation.** The kernel's interchanger is χ_{α,β} : (f◁β);(α▷g′) → (α▷g);(f′◁β) (spec §2.1). Read in 𝒢:
- a 1-cell of the lax cotensor [D¹, E] from ζ₁ to ζ₂ (arrows of E) is (u, ū) with a 2-cell Σ : ū ∘ ζ₁ ⇒ ζ₂ ∘ u (the interchanger of the 1-cell with the universal cell ev : s ⇒ t);
- the naturality cell of a lax transfor ε : F ⇒ G at a 1-cell V : x → y is G V ∘ ε_x ⇒ ε_y ∘ F V;
- a 1-cell of the comma a ↓ C from (c, f) to (c′, f′) is (g, θ : g ∘ f ⇒ f′): a ↓ C is the **lax slice**. Its fibre over c is the full Hom_C(a, c), as spec §9 requires.

Sanity check of the orientation: for any E, the identity-arrow map const : E → [D¹, E] is a left adjoint of s : [D¹, E] → E with identity unit, and the naturality cell of its counit at V = (u, ū, Σ) is Σ itself, which runs in the required direction (`Part1.const-adj`).

**Cocartesian fibrations (spec §9.2).** p : E → X with a left adjoint ℓ to r : [D¹, E] → p ↓ X with invertible unit. A 2-cell into E is *cocartesian* if it lies in the essential image of ℓ.

**Pseudo cells.** A 2-cell of p ↓ X (or of [D¹, E]) is *pseudo* if its square filler (the Θ or Σ above) is invertible. The pseudo cells are the 2-cells of the **marked** comma (p ↓ X)^♮ := E ×_X [D¹, X]^♮ and the marked cotensor [D¹, E]^♮, the partially lax limits of chapter 6 with the generating cell marked. Both have the same 1-cells W → (–) as the lax ones and fewer 2-cells.

## 2. The definition of §9.2 is too weak over L

### 2.1 Two left adjoints

Let E be the full sub-2-category, on [0] and [1], of categories with a chosen initial object and functors preserving it strictly. Its arrows: id, z : [0] → [1] (picks 0), λ : [1] → [0], id, k : [1] → [1] (constant at 0), with one non-identity 2-cell c : k ⇒ id. Take p : E → ⊤, so r = s.

- **const**: ℓ(x) = 1_x, counit ε_ζ = (1, ζ, id). A lax left adjoint with identity unit.
- **spurious**: ℓ([0]) = 1_{[0]}, ℓ([1]) = λ, ℓ(u) = (u, 1_{[0]}), counit ε_ζ = (1, ζ ∘ m_x, ζ c) for ζ out of x, where m_{[0]} = 1 and m_{[1]} = z (so ζ ∘ m_x is "ζ at the initial object" and ζ c : ζ m_x λ ⇒ ζ is the unique map out of the initial object). Identity unit. Its counit is lax natural: at V = (u, ū, Σ_V) the naturality cell is ū ζ₁ m ⇒ ζ₂ m, whiskering Σ_V by m (u preserves 0). Both triangle identities hold strictly: ε at λ is λ m λ… = the identity square, and s ε = 1.

Both satisfy every clause of the definition (`Part1.LaxLeftAdj`, checked exhaustively by evaluation), and ℓ([1]) = λ is not isomorphic in [D¹, E] to 1_{[1]}, because [0] ≇ [1] (`Part1.not-iso`). The mechanism is general: in a lax adjunction the hom-wise statement is an adjunction Hom(ℓy, ζ) ⇄ Hom(y, rζ) with a fully faithful right adjoint, not an equivalence, so ℓ(y) only has to admit a *terminal* square over each u, which an arrow such as λ (a right adjoint with invertible unit, along which every arrow has a right Kan extension) also does.

### 2.2 Consequences

- "Cocartesian 2-cell" (essential image of ℓ) depends on the chosen ℓ, and a lift of an identity need not be invertible (`Part1.lift-of-id-not-invertible`).
- **DJ-sec fails for (E → ⊤, spurious) at e = [1]**: over C = ⊤, a ↓ C = ⊤ and h must be e, but h(1) = 1_{[1]} is not spurious-cocartesian; and the Riehl–Verity h has h ι = target of λ = [0] ≇ e.
- Fib(X) as a context (spec §9.2) has elements (E, p, ℓ) that are not cocartesian fibrations in the semantic sense, so its intended reading Fib(X) ≃ coCart(X) fails over L. This bears on the soundness of DESC (S59(a)).

### 2.3 The repair (CF-L)

**Definition (CF-L).** p : E → X is a cocartesian fibration if r : [D¹, E] → p ↓ X has a left adjoint ℓ with invertible unit η, and
- (♮) ℓ restricts to the marked comma and cotensor, ℓ ∘ j ≅ j ∘ ℓ^♮ for a map ℓ^♮ : (p ↓ X)^♮ → [D¹, E]^♮, and ℓ^♮ ⊣ r^♮ with unit η and a counit ε^♮ whose components are pseudo squares and which is marked `inv` as a transfor (its naturality cells are invertible).

With (♮), ℓ^♮ ⊣ r^♮ is an adjunction whose unit and counit are invertible-natural, so it gives hom-wise equivalences Hom^♮(ℓ^♮ y, ζ) ≃ Hom^♮(y, r ζ): the classical universal property of a cocartesian arrow, against pseudo squares, with all higher cells (modifications between pseudo squares, which need not be invertible). In particular cocartesian 2-cells are determined up to isomorphism, a 2-cell is cocartesian iff ε at it is invertible, identities are cocartesian, cocartesian cells compose and left-cancel (the 1-truncated proofs in `Descent/CocartLemmas.agda` go through verbatim against pseudo squares). The lax part (ℓ ⊣ r on the full comma) is kept: it is what makes 2-cells of X act on fibres and what the lax-square lift in G, DESC at a lax marking and DJ-uni_L's existence use.

- *const satisfies CF-L* (its counit components are identity squares, checked as `Part1.const-repaired`; its naturality cell at V is Σ_V, invertible when V is pseudo, and ℓ(u) = (u, u, id) is pseudo: on paper). *spurious does not*: ε at 1_{[1]} has filler c, which is not invertible (`Part1.spurious-not-repaired`). No other counit works either. ℓ^♮([1]) ≅ λ, and the iso is pseudo, since invertible 1-cells of a lax cotensor have invertible fillers. A pseudo square λ → 1_{[1]} has source component k, because ū ∘ λ factors through [0]. The triangle identity would then need k ≅ 1_{[1]}, which is false. (Review, `notes/reviews/dj-over-l-2026-12-16.md` §1.)
- *Kernel form.* (♮) is a map into a marked limit with an invertible comparison cell and an `inv` mark on a transfor: finite data over limits, of the kind Desc^μ(Γ; γ) already uses. Fib(X) gains these components.
- *Soundness in Cat_ω.* A cocartesian fibration of (∞,ω)-categories (Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425, §4.1) has cocartesian lifts with the hom-wise universal property Hom(γ_!e, z) ≃ Hom(e, z) ×_{Hom(qe, qz)} Hom(c, qz), which is exactly (♮) for the cartesian cotensor Fun(D¹, –) = [D¹, –]^♮. The lax part is the spec's existing claim. (Sketch.)

## 3. DJ-cocart over L

### 3.1 The all-cells clause fails

Let C = D², the walking 2-cell α : f ⇒ g : 0 → 1, and a = 0. In the lax slice 0 ↓ D² the 1-cell (1₁, α) : (1, f) → (1, g) lies over the identity of 1 and is not invertible (there is no 1-cell (1, g) → (1, f), since there is no 2-cell g ⇒ f). A cocartesian 2-cell over an identity is invertible for any structure whose cocartesian cells have the classical universal property (CF-L gives it; in a locally posetal antisymmetric 2-category it is the on-the-nose 1-dimensional property of `CocartLemmas.Over.IsCocart`). So (1₁, α) is not π_0-cocartesian (`Part2.αc-not-cocart`, from the general `cocart-over-iso`). It is not in the essential image of the natural ℓ_π of §3.2 either: ε at it has target component (1, α), not invertible.

So "every 2-cell into a ↓ C is π_a-cocartesian" is false over L as soon as C has a non-invertible cell in a hom. It holds under P, and over L when every hom of C is a groupoid (C `grpd_2`, Lemma 9.0's case).

### 3.2 The corrected clause

**DJ-cocart_L.** π_a : a ↓ C → C is a cocartesian fibration (CF-L), and a 2-cell τ = (π τ, Θ_τ) into a ↓ C is π_a-cocartesian iff its filler Θ_τ : π τ ∘ φ x ⇒ φ y is invertible.

*Proof (in 𝒢; general case by the same computation through the universal property of the lax cotensor, sketch).* Define ℓ_π(x, σ) := (σ, 1) : x → (c, σ ∘ φx) from the comma's 1-dimensional universal property; the unit is an identity. The counit at τ : x → y is ε_τ := (1_x, k_τ) with k_τ := (1, Θ_τ) : (c_y, πτ ∘ φx) → y; its square commutes strictly (k_τ ∘ ℓ_π r τ = τ). At a 1-cell V = (u, ū, Σ_V) of [D¹, a ↓ C], the two composites V ∘ ε_{τ₁} and ε_{τ₂} ∘ ℓ_π r V have target parts with the same C-component π ū and Θ-components Θ_ū ∘ (π ū Θ_{τ₁}) and Θ_{τ₂} ∘ (π τ₂ Θ_u) ∘ (π Σ_V φ x₁), which are equal by the 2-dimensional condition on Σ_V as a 2-cell of the lax slice. So ε is strictly natural, in particular pseudo. Triangle identities: ε at (σ, 1) is the identity, r ε = 1. For (♮): ℓ_π(Y) has filler Θ_Y, invertible when Y is pseudo, and ε's components are strict squares. The essential image of ℓ_π consists of the τ with k_τ invertible, i.e. Θ_τ invertible. ∎

## 4. DJ-uni over L

### 4.1 Lax extensions are not unique

Let M = ({e, x}, max) with e ≤ x, a monoidal poset, and E → D¹ the collage of the functor ⊤ → BM: objects s over 0 and b over 1, E(s, b) = E(b, b) = M, E(b, s) = ∅. The arrow e : s → b is cocartesian (precomposition with it, E(b, b) → E(s, b), is an order isomorphism; `Part3.pre-e-bij`). Take C = D¹, a = 0, so a ↓ C ≅ D¹, and h = h′ : D¹ → E sending the arrow to e, which preserves cocartesian cells. A vertical lax transfor ρ : h ⇒ h over C has ρ_0 = 1_s (forced) and ρ_1 = m ∈ M, with naturality cell e ⇒ m ⊗ e = m. Both m = e and m = x qualify: two extensions of the identity at ι, not isomorphic (`Part3.two-ext`, `Part3.ext-not-iso`). Only m = e has an invertible naturality cell at the cocartesian arrow (`Part3.pseudo-unique`).

So "ρ extends uniquely to a transformation h ⇒ h′ over C" is false over L when "transformation" means a cell of the kernel (a lax transfor). The pseudo extension is the terminal one among lax extensions in this example.

### 4.2 The corrected clause

**Strongly cocartesian maps.** A map h : F → E over C between CF-L fibrations is *strongly cocartesian* if [D¹, h] ℓ_F ≅ ℓ_E (h ↓ C). Equivalently, ε_E, including its naturality cells, is invertible along h of every square between cocartesian cells, lax ones included, and not only along pseudo ones. Under P this is "cocartesian-preserving". Every cocartesian-preserving map *into a comma* a ↓ C is strongly cocartesian, because ε_π is strictly natural (§3.2). The stronger hypothesis is needed. In the review's counterexample (`notes/reviews/dj-over-l-2026-12-16.md` §3, `scripts/s58/dj_uni_lax_counterexample.py`), h₀, h₁ : 0 ↓ D² → E preserve cocartesian cells in the sense of spec §9.2, also along pseudo squares. They differ only on the vertical cell (1, α) (A₀ ≤ A₁ ≤ α_! = A₁), and there is no lax h₀ ⇒ h₁ over D² extending 1_s. Only h₁ is strongly cocartesian.

**DJ-uni_L.** Let h, h′ : a ↓ C → E be strongly cocartesian maps over C, and let φ̃ : ι ! ⇒ 1 be the universal 2-cell of a ↓ C (over φ, with identity filler, so cocartesian by DJ-cocart_L). Every ρ : h ι ⇒ h′ ι over a extends to κ : h ⇒ h′ over C such that the square (ρ !, κ) from h φ̃ to h′ φ̃ is pseudo, uniquely up to invertible cell among such κ; κ is invertible iff ρ is. At every level: the same for k-cells, by the marked cotensors [⟦Dᵏ⟧, –]^♮ fibrewise, as in Riehl–Verity's FYL §6.

## 5. DJ_L derived over L, given CF-L

**Theorem DJ_L.** For a : ⊤ → C:
- *DJ-cocart_L* (§3.2);
- *DJ-sec_L*: for q : E → C cocartesian (CF-L) and e over a, there is h : a ↓ C → E over C that sends cocartesian 2-cells to cocartesian 2-cells, with h ι ≅ e;
- *DJ-uni_L* (§4.2).

*Proof of DJ-sec_L (sketch).* As in Riehl–Verity, h := t ∘ ℓ_q ∘ (e ×_C 1) : a ↓ C → q ↓ C → [D¹, E] → E, i.e. the target of the cocartesian lift χ := ℓ_q(e !, φ) of the comma cell.
1. *h ι ≅ e.* χ ι = ℓ_q(e, 1_a). By (♮), 1_e has the classical universal property, so it is isomorphic to ℓ_q(e, 1_a) (two cocartesian cells over isomorphic objects of the comma are isomorphic). No interchange.
2. *h preserves cocartesian cells.* By DJ-cocart_L and stability under restriction it suffices to treat the universal cocartesian cell T := ev ∘ ℓ_π : X ⇒ Y over π_a ↓ C, which has identity filler, so it is a 2-cell of the marked comma, and so is (e ×_C 1) T (its filler is the identity). By (♮), ℓ_q((e ×_C 1) T) is a pseudo square (1_{e!}, h T, Σ) from χ X to χ Y. So h T ∘ χ X ≅ χ Y with χ X, χ Y cocartesian, and h T is cocartesian by left cancellation (CF-L, §2.3).

The only interchanges used are with invertible factors (η, and the isomorphisms of step 1), accepted by (INV-fac). The middle-four interchange of χ with an arbitrary τ, which S56 flagged, is not used: for the cells τ DJ-sec_L is about (Θ_τ invertible), its role is taken by (♮). For the remaining τ there is nothing to prove, because they are not cocartesian (§3.1). ∎

*Proof of DJ-uni_L (sketch, repaired by the review).* h φ̃ is not a pseudo family: along a 1-cell (g, θ) of a ↓ C its square has filler h(θ). So (♮) alone does not apply, and the first version of this proof was wrong there. Because h is strongly cocartesian, h φ̃ ≅ ℓ_q r(h φ̃) as lax families. Existence: S := ε_{h′φ̃} ∘ ℓ_q(ρ !, 1_π, id), precomposed with that iso, is a square from h φ̃ to h′ φ̃ with pseudo components (ℓ_q and ε have pseudo components at pseudo arguments). κ := its target component, over 1_π. Uniqueness among pointwise pseudo squares S′ over (ρ !, 1_π, id): the local-adjunction cell S′ ⇒ ε ∘ ℓ r S′ has as components ε's naturality cells at the pseudo squares S′_w. These are invertible by (♮), so the cell is an invertible modification. Restricting along ι: φ̃ ι is the identity, so κ ι ≅ ρ. If ρ is invertible, the extension κ′ of ρ⁻¹ gives κ′ κ, an extension of 1 with pseudo square, hence ≅ 1 by uniqueness; likewise κ κ′. Higher levels: replace E by the marked cotensors fibrewise over C. ∎

**Open: DJ-sec_L with h strongly cocartesian.** The h of DJ-sec_L has been shown to preserve cocartesian cells along pseudo squares only. For DJ-uni_L it must commute with ℓ along the lax squares of a ↓ C too. There the interchange of χ with a non-invertible τ, which S56 flagged, comes back. It holds in the review's example, where the Riehl–Verity h is h₁. Ledger S58.

**What is not derived.** Riehl–Verity's statement that Fun^cc_C(a ↓ C, E) → E_a is an equivalence on the full lax hom is false (§4.1); the right statement is DJ-uni_L's, with pseudo squares. Whether the lax hom has the pseudo extension as a terminal object in general (as in §4.1) is not claimed.

## 6. Downstream over uniform L

**Encode–decode (spec §9.4).** Its uses of DJ:
- step 2, enc : a ↓ ⟦Γ⟧ → E with enc ι ≅ nil, cocartesian-preserving: DJ-sec_L, for E glued by DESC₀ (CF-L holds for glued fibrations once Fib(X) carries the (♮) components and DESC₀ produces them; this is part of reading DESC with CF-L, §8).
- step 4, dec ∘ enc ≅ 1: both are cocartesian-preserving endomaps of a ↓ ⟦Γ⟧ over ⟦Γ⟧ (dec is assembled by DESC₁ from fibrewise maps that commute with transport by INIT-J1, so its squares over edges are pseudo), and they agree at ι up to an invertible ρ. They map into a comma, so they are strongly cocartesian (§4.2), and the invertible case of DJ-uni_L gives the isomorphism. Uniqueness among lax cells is not used. enc needs only DJ-sec_L as proved.
- INIT-J2 for enc ∘ dec ≅ 1 is fibrewise, over sets.

So encode–decode holds over uniform L given CF-L (sketch), and with it Hom_{⟦Γ⟧}(a, b) ≃ Π_b, T-graph, T-loc (relative to T-hom⁻ and T-init, which are unchanged) and ℤ ≃ Hom(x, x) in the localised loop.

**G₁-tot, G, G⁺, G_k.** G₁-tot computes the homs of the collage through DJ applied to cocartesian-preserving maps out of k(a) ↓ cyl(f) and the glued triple, which is DJ-sec_L with DJ-uni_L at invertible ρ. The maps into the glued triple are not maps into a comma, so DJ-uni_L needs them strongly cocartesian, which is the open step of §4.2. G and G⁺ use DESC and G₁. Object-indexed colimits for a general index read the diagram through G. All of these are **not yet derived over uniform L**. They follow given CF-L and the open step, or from a version of G₁-tot in which every DJ-uni use targets a comma.

**Where L and P differ in the statements, not only the proofs.** Two DJ clauses change content: DJ-cocart's cocartesian cells, and DJ-uni's class of cells together with its hypothesis (strongly cocartesian maps). Nothing downstream used the dropped content. Encode–decode meets the new hypothesis automatically, and the G-chain meets it once the open step of §4.2 closes.

## 7. The outbox prompt

`conjectures/outbox/fibrations-with-lax-interchange.md` asked whether DJ-cocart, DJ-sec and DJ-uni as stated hold in every lax Gray-enriched 𝒢 and in 𝒦. §2–§4 answer this negatively in 𝒢 = 2-Cat, which embeds in 𝒦. The prompt is rewritten (standard 11): its main question is now the general theorem, that under CF-L the formal theory (DJ_L at every level, the Grothendieck construction for lax colimits) holds in every lax Gray-enriched category with the marked limits, together with whether CF-L agrees with Loubaton's and Gepner–Heine's cocartesian fibrations in 𝒦, or the exact hypothesis that is missing.

## 8. Open items left by this note

- **Independent check** of §2.3, §3.2, §5, §6: done (`notes/reviews/dj-over-l-2026-12-16.md`). It refuted DJ-uni_L as first stated, which §4.2 repairs.
- **DJ-sec_L for strongly cocartesian h** (§4.2). This blocks G₁-tot, G, G⁺ and object-indexed colimits over L. Ledger S58.
- **Agda for the DJ-uni_L counterexample** (review §3; Python check `scripts/s58/dj_uni_lax_counterexample.py`). Ledger S58.
- **DESC read with CF-L** (S59(a)): DESC₀ must produce the (♮) components of the glued fibration, and the identification of Fib(S)'s lax cells with Gepner–Heine's morphisms (*Fibrations in oriented category theory*, arXiv:2607.18418, Cor. 1.8.4) is now to be made for CF-L. The spurious structures of §2 show the old Fib(X) was not the intended object.
- **Agda for the positive results**: the characterisation half of DJ-cocart_L is Agda-checked for every locally posetal C (`Descent/DJCocartLaxSlice.agda`, §3.2; see §9). Still open: DJ-sec_L and DJ-uni_L in locally posetal 2-categories, and the full CF-L adjunction data for π_a. This thread.
- **Spec**: §9.2's definition replaced by CF-L, §9.4's DJ by DJ_L, §9.0's rows updated (done in the same PR as this note).

## 9. Follow-up, 2026-12-16

### 9.1 DJ-cocart_L in Agda for every locally posetal C

`src/CaTTExp/Descent/DJCocartLaxSlice.agda` takes an arbitrary locally posetal 2-category C (proof-irrelevant, antisymmetric 2-cells, composition monotone) and a : C, builds the lax slice a ↓ C with the kernel's orientation, and proves on the underlying 1-categories, for the classical notion `CocartLemmas.Over.IsCocart`:
- every (g, 1) : (c, f) → (c′, g f) is π-cocartesian (`lift-cocart`), so π has cocartesian lifts of all 1-cells;
- a 1-cell is π-cocartesian **iff** its filler is invertible (`filler-iso→cocart`, `cocart→filler-iso`).

This is the characterisation clause of DJ-cocart_L for every locally posetal C, for global elements (1-cells of a ↓ C) and the classical notion of cocartesian. The case of arbitrary generalised elements X → a ↓ C, and the agreement of the classical notion with CF-L's for π_a, are on paper. The adjunction data of CF-L for π_a (§3.2) and DJ-sec_L, DJ-uni_L remain paper.

### 9.2 What Gepner–Heine say (S59(a))

- **Citations.** The numbers used in spec §9.0, §9.2 and ledger S59 (Def. 3.3.6, Thms 1.8.1–1.8.2, Cor. 1.8.4) are from *Colimits in oriented category theory* (arXiv:2608.02592), not from *Fibrations in oriented category theory* (arXiv:2607.18418), whose main results are numbered 1.7.x. The earlier version of the outbox prompt attributed Thms 1.8.1–1.8.2 and Cor. 1.8.4 to the fibrations paper; corrected there. In 2608.02592: Thm 1.8.1 (= 4.3.7) identifies the Gray tensor with the oriented colimit of a constant functor; Thm 1.8.2 (= 4.3.2, 4.4.2) is the oriented Grothendieck construction (mapping out of slices is fully faithful); **Cor. 1.8.4** identifies the morphism ∞-category between F, G : S → ∞Cat in Fun^⊠(S, ∞Cat) with Fun^{oplax,cocart}_S(∫F, ∫G): cocartesian functors over S, with oplax transformations as higher cells (their orientation names; `notes/conventions.md`).
- **Their definition matches CF-L's two parts.** In 2607.18418, Thm 1.7.1 (= 4.4.3) characterises cartesian fibrations equivalently by lifts of 1-arrows together with the condition that every induced map of mapping ∞-categories is itself a (co)cartesian fibration, and §1.4 defines cocartesian fibrations of oriented categories as enriched cartesian fibrations whose hom functors are cartesian fibrations. Classical lifts of 1-arrows is CF-L's marked clause (♮); the fibration condition on hom maps is what the lax clause (lifts of lax squares) encodes. Their adjunctions are taken in the 2-category of enriched categories, with enriched (strong) natural transformations (2607.18418, Def. 2.1.9), never with lax 2-cells, which is where the spec's definition went wrong (§2).
- **An alternative repair.** 2607.18418 Thm 1.7.4 (= 4.3.14): p is cartesian iff Fun^{oplax,cart}(D¹, Y) → Fun^{oplax}(D¹, X) ×_X Y is an equivalence, i.e. the comparison restricted to the full sub-object of cartesian arrows is an equivalence (dually for cocartesian). In kernel terms: r restricted to the cocartesian arrows has an inverse. This needs "cocartesian arrow" defined first (by the classical universal property), so it is CF-L's (♮) plus the lax lifting stated as an equivalence. CF-L is kept, because it is finite data over the kernel's limits. The comparison is in the outbox prompt's Question 2.
- **The identification still to write (S59(a)).** Fib(S)'s cells, read with CF-L: a 1-cell between elements (E, ℓ) and (E′, ℓ′) is a map i over S together with a comparison cell between ℓ′ ∘ (i ↓ S) and [D¹, i] ∘ ℓ. Where that comparison is marked `inv`, i is cocartesian, which matches Cor. 1.8.4's Fun^{cocart}. The higher cells are Gray cylinders, matching its oplax transformations up to the naming convention. Desc^μ's "any maps over unmarked arrows" are lax morphisms of fibrations, a wider class than Cor. 1.8.4's. Owner: this thread.

### 9.3 Fib(S)'s cells under CF-L and Cor. 1.8.4 (S59(a), paper)

Read Fib(S) as the context of §9.2 with CF-L. Its cells unfold as follows (over S fixed, W a generalised point).

- **0-cells**: (E, p, ℓ, ℓ^♮, the comparison j ℓ^♮ ≅ ℓ j, η, ε^♮). By §2.3 and CF-L, ℓ^♮ is determined up to unique invertible cell by p (pseudo adjoints with invertible-natural unit and counit are unique). ℓ is determined by ℓ^♮ through the comparison on the pseudo part. On the lax part ℓ is the lax extension, unique up to invertible cell given (♮), because its value on a lax square is fixed by the hom-wise universal property of the cocartesian arrows ℓ^♮ produces (the factorisation step of DJ-sec_L, §5). So up to equivalence a 0-cell is a map p that admits CF-L. This is a property, which is the reading Fib(S) ≃ coCart(S) needs. *Status: sketch. The uniqueness of the lax extension is the step to check.*
- **1-cells** (E, ℓ) → (E′, ℓ′): a map i : E → E′ over S with a cell κ_i : ℓ′ ∘ (i ↓ S) ⇒ [D¹, i] ∘ ℓ (or the reverse, depending on orientation), plus its marked restriction. κ_i is the comparison between "lift, then apply i" and "apply i, then lift". It is invertible exactly when i preserves cocartesian cells. So:
  - the 1-cells whose comparison carries an `inv` mark are the **cocartesian maps** over S, Fun^{cocart}_S(E, E′);
  - the general 1-cells are **lax morphisms of fibrations**: maps over S with a directed comparison. Desc^μ's "any maps over unmarked arrows" are of this kind.
- **Higher cells**: k-cells of Fib(S) between 1-cells are Gray cylinders over S, i.e. lax transfors E ⊗ Dᵏ⁻¹ → E′ over S, compatible with the comparisons.

**Matching Gepner–Heine.** Cor. 1.8.4 of arXiv:2608.02592 gives LMor_{Fun^⊠(S, ∞Cat)}(F, G) ≃ Fun^{oplax,cocart}_S(∫F, ∫G): cocartesian functors over S, with their (op)lax transformations as higher cells. Under that identification:
1. the 1-cells of Fib(S) with `inv`-marked comparison match the objects of Fun^{cocart}_S;
2. the higher cells of Fib(S) between such 1-cells, the Gray cylinders, match Fun^{oplax} with Gepner–Heine's naming (`notes/conventions.md`). The name differs, the orientation does not;
3. hence the full subcontext of Fib(S) on cocartesian maps has cells matching LMor in Fun^⊠(S, ∞Cat), which is what DESC_{≥1} at μ = all needs, and at a general μ the oriented limit of these (arXiv:2608.02592, Def. 3.3.6) is what DESC needs.

Two gaps remain before S59(a) closes:
- (i) DESC_{k+1} quantifies over *all* k-cells of Fib(S), including lax morphisms of fibrations (directed comparison). Cor. 1.8.4 says nothing about those. Either DESC_{k+1} is restricted to the `inv`-comparison subcontext, which suffices for every use in chapter 9: encode–decode's dec, G-nat and Prop. U all glue cocartesian maps. Or descent for lax morphisms of fibrations needs its own source. One candidate is the lax-transformation side of straightening (arXiv:2404.03971), which is not checked.
- (ii) DESC₀ must produce the (♮) components of the glued fibration. Semantically the glued map is a cocartesian fibration (Gepner–Heine), and CF-L holds for it by §2.3's soundness sketch, so a head producing those components is sound. The spec should list them among DESC₀'s outputs.

Recommendation for the spec (not yet made): state DESC_{k+1} for the cocartesian-map subcontext Fib^{cc}(S), whose 1-cells carry an `inv`-marked comparison. That reading is backed by Cor. 1.8.4 and is the one chapter 9 uses. Keep (i)'s lax version as an open extension.
