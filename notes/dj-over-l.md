# DJ and cocartesian fibrations over L

*Ledger S58 (and S59(a) in part). Thread "Re-derive DJ and its consequences over L" (first titled "… over uniform L") (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbEQqiZvEqQp4brkvZyQ3EaF`), 2026-12-16. Agda: `src/CaTTExp/Descent/DJLaxCounterexamples.agda`.*

## 0. Summary

The S56 audit found that the Riehl–Verity derivation of DJ (spec §9.4) is P-only, because step DJ-sec uses middle-four interchange of the non-invertible cocartesian lift χ_φ. Working it out over L shows that the problem is earlier and larger, and also that it has a repair.

1. **The definition of cocartesian fibration in spec §9.2 is too weak over L** (§2). Over L a "left adjoint with invertible unit" to r : [⟦D¹⟧, E] → p ↓ X is a *lax* adjunction (its counit is a lax transfor). In the lax model 𝒢 = 2-Cat (strict 2-categories, lax transformations), the map E → ⊤ for a four-arrow E has two non-isomorphic such left adjoints. Under one of them the lift of an identity is a non-invertible arrow, and DJ-sec fails already over C = ⊤. So the §9.2 definition does not determine the cocartesian 2-cells. **Agda-checked** (`Part1`).
2. **DJ-cocart as stated is false over L** (§3): "every 2-cell into a ↓ C is π_a-cocartesian" fails in the lax slice of the walking 2-cell, which has a non-invertible 2-cell over an identity. The correct clause: the π_a-cocartesian 2-cells are those whose lax-square filler is invertible. **Agda-checked** (`Part2`) in the classical 1-dimensional sense of cocartesian; the step from CF-L-cocartesian to that sense (in a locally posetal antisymmetric 2-category) is on paper.
3. **DJ-uni as stated is false over L** (§4): extensions of ρ : h ι ⇒ h′ ι to lax cells h ⇒ h′ over C are not unique (a collage over D¹ with a non-invertible vertical 2-cell has two). They are unique among extensions whose square against the universal cocartesian cell is pseudo. **Agda-checked** (`Part3`).
4. **Repair (CF-L), §2.3.** Add to the definition that ℓ restricts to the marked (pseudo) comma and cotensor, with a pseudo counit there. This excludes the spurious structure, holds for identity lifts, for every comma projection π_a (§3.2), and in Cat_ω (classical cocartesian arrows have the hom-wise universal property).
5. **DJ_L, §5.** With CF-L, a corrected DJ (DJ-cocart_L, DJ-sec_L, DJ-uni_L) is derived over L by the Riehl–Verity argument run on the marked cotensors, using interchange only with an invertible factor. The step S56 flagged (interchange of χ_φ with τ) becomes, for the cells τ that DJ-sec_L needs, an instance of "ℓ preserves pseudo squares", which is part of CF-L.
6. **Downstream, §6.** Encode–decode uses DJ only through DJ-sec_L and the invertible case of DJ-uni_L for endomaps of a ↓ ⟦Γ⟧, so encode–decode, T-graph, T-loc and ℤ ≃ Hom(x, x) are derived over L (sketch), given CF-L. G₁-tot, G, G⁺ and object-indexed colimits for a general index need DJ-sec_L's h strongly cocartesian. That is proved when the ambient is locally posetal (§5.1) and sketched in general.
7. **Kernel switch, §10.** The kernel is now two-tier L. Everything here concerns interchange of cells between maps (across objects), where uniform and two-tier L agree, so all of it holds over two-tier L unchanged.

Status: findings 1–3 are Agda-checked in finite models. Items 4–6 were independently checked (`notes/reviews/dj-over-l-2026-12-16.md`). §2.3, §3.2 and DJ-sec_L are correct (sketch). **DJ-uni_L as first stated was false**: the review gives a CF-L fibration over D² with two cocartesian-preserving maps h₀, h₁ out of 0 ↓ D² that agree at ι and have no lax transformation h₀ ⇒ h₁ extending the identity. §4.2 now restates it for *strongly cocartesian* maps. §5.1 proves that DJ-sec_L's h is strongly cocartesian in every locally posetal antisymmetric 2-category with a CF-L fibration, and sketches the general case. The outbox prompt is rewritten around CF-L (§7).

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

**DJ-uni_L.** Let h, h′ : a ↓ C → E be maps over C with h strongly cocartesian (h′ need not be; it must be strongly cocartesian too for the invertibility clause, `Descent/DJUniL.agda` Part B), and let φ̃ : ι ! ⇒ 1 be the universal 2-cell of a ↓ C (over φ, with identity filler, so cocartesian by DJ-cocart_L). Every ρ : h ι ⇒ h′ ι over a extends to κ : h ⇒ h′ over C such that the square (ρ !, κ) from h φ̃ to h′ φ̃ is pseudo, uniquely up to invertible cell among such κ; κ is invertible iff ρ is. At every level: the same for k-cells, by the marked cotensors [⟦Dᵏ⟧, –]^♮ fibrewise, as in Riehl–Verity's FYL §6.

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

### 5.1 DJ-sec_L's h is strongly cocartesian

**Theorem 5.1.** Let 𝒢's objects be locally posetal antisymmetric 2-categories (at most one 2-cell between two 1-cells, invertible 2-cells are identities). Let q : E → C satisfy CF-L and let e lie over a. Then h := t ∘ ℓ_q ∘ (e ×_C 1) : a ↓ C → E is strongly cocartesian.

Notation. For φ : a → c write χ_φ := ℓ(e, φ) : e → E_φ, so h(c, φ) = E_φ. A 1-cell k : (c, φ) → (d, ψ) of a ↓ C (so k φ ≤ ψ) goes to h(k) := ℓ̄(1_e, k), the top edge of ℓ applied to the comma 1-cell (1_e, k) : (e, φ) → (e, ψ). For a comma 1-cell Y write ℓ̄(Y) for the top edge of the lax square ℓ(Y). For a 1-cell z of E, ε_z is the top edge of the counit at z.

*Proof.* Strong cocartesianness asks for the counit's naturality cell to be invertible, here an equality, along h of every lax square of a ↓ C between cocartesian cells. By DJ-cocart_L such a square is t₁ = σ : (c, φ) → (c′, σφ), t₂ = τ : (d, ψ) → (d′, τψ), u = k : (c, φ) → (d, ψ), ū = k′ : (c′, σφ) → (d′, τψ), with k′σ ≤ τk. Put χ^σ := ℓ(E_φ, σ), χ^τ := ℓ(E_ψ, τ), e₁ := ε_{h σ}, e₂ := ε_{h τ}, and Z := (h k, k′) : (E_φ, σ) → (E_ψ, τ), the image under r of the square h(square). The claim is h(k′) ∘ e₁ = e₂ ∘ ℓ̄(Z).

0. *Injectivity lemma.* If y is in the comma, a, b : t ℓ(y) → Y lie over the same base 1-cell, and a ∘ ℓ(y) = b ∘ ℓ(y), then a = b. Indeed (1, a) and (1, b) are pseudo squares ℓ(y) → z := a ℓ(y) with the same image under r. By (♮) the counit's naturality cell at a pseudo square V : ℓ(y) → z is an equality V̄ ∘ ε_{ℓ y} = ε_z ∘ ℓ̄(r V), and ε_{ℓ y} = 1 (triangle identity). So a = ε_z ∘ ℓ̄(r V) = b.
1. *Lax naturality* of ε at the square h(square) = (h σ, h τ, h k, h k′) gives h(k′) ∘ e₁ ≤ e₂ ∘ ℓ̄(Z).
2. *Identifications*, each by (♮) and step 0: ℓ̄(χ_φ, σ) = χ^σ, where (χ_φ, σ) : (e, φ) → (E_φ, σ) factors as (1, σ) ∘ (χ_φ, 1) and both factors are pseudo; e₁ ∘ χ^σ = h(σ), since ε has pseudo components; e₂ ∘ ℓ̄(χ_ψ, 1) = 1, where (χ_ψ, 1) : (e, τψ) → (E_ψ, τ), since both sides are pseudo endo-squares of χ_{τψ} over (1_e, 1), using h(τ) ∘ χ_ψ = χ_{τψ}.
3. *The reverse inequality after χ^σ.* In the comma, A₁ := Z ∘ (χ_φ, σ) = (h(k) ∘ χ_φ, k′σ) and A₂ := (χ_ψ, 1) ∘ (1_e, k′σ) = (χ_ψ, k′σ) are parallel 1-cells (e, φ) → (E_ψ, τ), and A₁ ≤ A₂ because h(k) ∘ χ_φ ≤ χ_ψ (the square ℓ(1_e, k)). ℓ is a 2-functor, so ℓ̄(A₁) ≤ ℓ̄(A₂), i.e. by step 2 and functoriality of h, ℓ̄(Z) ∘ χ^σ ≤ ℓ̄(χ_ψ, 1) ∘ h(k′) ∘ h(σ). Postcompose with e₂ and use step 2: e₂ ∘ ℓ̄(Z) ∘ χ^σ ≤ h(k′) ∘ h(σ) = h(k′) ∘ e₁ ∘ χ^σ.
4. Steps 1 and 3 give h(k′) e₁ χ^σ ≤ e₂ ℓ̄(Z) χ^σ ≤ h(k′) e₁ χ^σ, so equality by antisymmetry, and h(k′) ∘ e₁ = e₂ ∘ ℓ̄(Z) by step 0 with y = (E_φ, σ). ∎

Only (♮) and the 2-functoriality of ℓ are used. There is no interchange with a non-invertible factor: the step S56 flagged is replaced by monotonicity of ℓ on the 2-cell A₁ ≤ A₂ of the comma.

*Agda.* `src/CaTTExp/Descent/DJSecStrong.agda` checks Theorem 5.1 for an arbitrary CF-L fibration between locally posetal antisymmetric 2-categories (`Theorem.strongly-cocartesian′`, for every lax square of a ↓ C between cocartesian 1-cells, and `component-inv`, invertibility of the counit's components at h of cocartesian 1-cells; no postulates). CF-L is encoded as the lax adjunction data (identity unit, lax natural counit, both triangle identities, ℓ a 2-functor) plus the marked clause with its own counit ε♮. That the lax counit equals ε♮ and has pseudo components is derived there (`ε≡ε♮`, `ε-ps`), which is the extra line the independent check asked for. No normalisation ℓ(x, 1) = 1_x is needed. The identity fibration is given as an instance, so the hypotheses are satisfiable.

*Finite checks.* `scripts/s58/rv_h_strong_cocart.py` computes all lax left adjoints with identity unit for small E over the base 0 ⇉ 1 → 2 (with f ≤ f′), keeps those satisfying CF-L, and tests strong cocartesianness of the Riehl–Verity h directly. It tries oplax Grothendieck constructions of random poset-valued 2-functors and every sub-2-category of each with fewer 2-cells (145 2-categories in the recorded run). The 45 CF-L instances are exactly the full Grothendieck constructions (none of the 2-cell-deleted variants is CF-L), and all 45 pass. This is weak evidence on its own; the proof above is what settles the posetal case. A hand-built E in which ℓ̄ on lax squares would be the greatest filler is not CF-L at all (no lax left adjoint exists), which is how the search first went wrong: ℓ is a 2-functor, so its value on a lax square is forced by composites, not by maximality.

*General 𝒢 (sketch).* Without local posetality the same four steps produce a cell n : h(k′) e₁ ⇒ e₂ ℓ̄(Z) (step 1) and a cell m : e₂ ℓ̄(Z) χ^σ ⇒ h(k′) e₁ χ^σ (step 3). The marked adjunction makes precomposition with χ^σ locally fully faithful on cells over identities: a cell b χ^σ ⇒ a χ^σ over 1 lifts uniquely to b ⇒ a, by applying the hom-wise adjunction to the lax square (1, b, m) and comparing with the pseudo square (1, a, 1). What is left is to check that n χ^σ and m are mutually inverse, which is a coherence computation (ℓ's 2-functoriality against the modification axioms of ε). Not written. The outbox prompt asks for the general theorem (DJ_L at every level), which includes this.

*General 𝒢, progress 2026-12-16 (sketch).* Four reductions narrow the obligation.
0. **Review of the second pass (2026-12-16, `notes/reviews/dj-sec-general-and-fib-cells-2026-12-16.md`).** Reductions 2–3 and steps (a)–(d) below hold at sketch level. For (a), any iso V ∘ ε ≅ Φ(Z) suffices. For (b), the base components are identities, so the 2-dimensional cocartesian property lifts the iso. The gap is reduction 1's use of ε ≅ ε^♮. In general there is only the comparison c : ε^♮ ⇒ ε, the unit of r ⊣ Φ at ε^♮, and its invertibility is equivalent to the theorem itself. **Resolution:** CF-L in spec §9.2 now also requires that ε restricts to ε^♮ (true in Cat_ω; derived in the posetal case, `ε≡ε♮`). Whether the other clauses imply it is an open question, recorded under S58. With the clause, the general argument is complete at sketch level. One coherence fact is used in (a): ε's naturality cell θ_z := ε_{ε_z} at the square ε_z itself (from ℓ(r z) to z) is the identity. An earlier version of this item said it follows from the triangle identities and the modification axiom. That is wrong: the triangles only give r(θ_z) = 1. θ_z = 1 is the swallowtail, and it does not follow from the lax adjunction axioms (Agda counterexample, `Descent/LaxAdjSwallowtail`). It does follow under CF-L, because θ_z is always idempotent and the clause makes it invertible. See (a) below.
1. **Identity bottom suffices.** In a ↓ C, every lax square V = (σ, τ, k, k′, λ : k′σ ⇒ τk) between cocartesian cells factors as V = W ∘ U.
   - U = (1_X, ū, λ) goes from σ to the cocartesian cell σ′ := (τk, 1), where ū := (k′, λφ) : (c′, σφ) → (d′, τkφ).
   - W = (k, m, 1) goes from σ′ to τ, where m := (1, τθ) : (d′, τkφ) → (d′, τψ).

   W is a pseudo square: both composites are (τk, τθ). Naturality cells of a lax transformation compose along composites of squares, and at the pseudo square h(W) the cell is invertible by (♮), given ε ≅ ε^♮, which is the general form of `ε≡ε♮`. So it suffices to treat squares with identity bottom edge.
2. **Those squares are values of ℓ_π.** With ℓ_π(x, σ) = (σ, 1) (§3.2), U = ℓ_π(r U) on the nose. So strong cocartesianness of h is equivalent to [D¹, h] ℓ_π ≅ ℓ_q (h ↓ C), checked only on the image of ℓ_π.
3. **Step 3 becomes an equation.** For identity bottom (k = 1, ψ = φ), the comma 1-cells A₁ = Z ∘ G₁ and A₂ = G₂ ∘ F₃ of step 3 are equal, 2-cell component included. Both are (χ_φ, k′σ, λφ) up to the identities p χ_φ = φ. So ℓ_q(A₁) = ℓ_q(A₂) as squares, and the square cell of ℓ_q(Z) is, after the invertible cells of the pseudo squares ℓ_q(G₁) and ℓ_q(G₂), the cell h(λ).
4. **n χ^σ is determined by square cells.** The naturality cell n is a 2-cell of [D¹, E] between two squares out of χ^σ, with identity bottom component. The 2-cell condition of the lax cotensor gives Σ_{ε₂ ℓ(Z)} ∘ (n χ^σ) = Σ_{V ε₁}, where Σ denotes the square cell. By 3, both Σ's are h(λ) up to invertible cells.

Cancellability of h(λ) would close the argument directly. The next paragraph avoids needing it.

*General 𝒢, second pass (sketch, 2026-12-16).* Keep the notation of reduction 1, with identity bottom: U = (1_X, ū, λ) from σ to σ′, V := h(U), y := (E_φ, σ), Z := r V = (1, k′, pλ) : y → (E_φ, σ′), Φ := ε_{hσ′} ∘ ℓ(–) : (q ↓ C)(y, r hσ′) → [D¹, E](ℓ y, hσ′).
- (a) *The hom-adjunction (in detail, 2026-12-16).* Work in 2-Cat_lax with a lax adjunction ℓ ⊣ r between 2-categories A and B: ℓ and r are 2-functors, the unit is the identity (rℓ = 1), the counit ε : ℓr ⇒ 1 is a lax transformation with components ε_z : ℓ r z → z and naturality cells ε_f : f ∘ ε_z ⇒ ε_{z′} ∘ ℓ r f, and both triangles are strict as lax transformations. So ε_{ℓy} = 1 and ε_{ℓg} = 1 (εℓ = 1), and r ε_z = 1 and r(ε_f) = 1 (rε = 1). Fix y in A and z in B, and put R := r : B(ℓy, z) → A(y, r z) and Φ := ε_z ∘ ℓ(–) : A(y, r z) → B(ℓy, z).
  *Scope.* Items 1–8 assume an identity unit and strict triangles, as in the Agda encodings. Spec §9.2 asks only for an invertible unit, which the next paragraph treats.
  *Invertible unit (sketch, 2026-12-16).* With η : 1 ≅ rℓ pseudo and invertible triangle cells τ : εℓ ∘ ℓη ≅ 1, ρ : rε ∘ ηr ≅ 1, put R(V′) := r V′ ∘ η_y and keep Φ. Then RΦ ≅ 1 through η's invertible naturality cell and ρ. The unit at V′ is (ε_{V′} ∘ ℓη_y) conjugated by τ_y. The second triangle again reduces to θ_z = ε_{ε_z}, now conjugated by τ and ρ, being the identity, together with the swallowtail coherence between τ and ρ. Under CF-L, θ_z is invertible (item 7). Then the swallowtail composite Ψ_z, made of θ_z and the triangle cells, is invertible, and correcting the unit (or ρ) by Ψ_z⁻¹ gives a hom-wise adjunction with invertible counit. This is the analogue of adjointifying a biadjunction (Gurski, *Biequivalences in tricategories*, TAC 26, 2012), but Gurski's setting has pseudo transformations, while here the interchanger in the swallowtail is θ_z itself. That is also why the counterexample of item 6 cannot be repaired: there θ = m is not invertible. Items 6–8 then hold up to these invertible cells. The idempotence of θ_z (item 5) uses the strict triangles; in this setting it holds up to the same conjugation. Independently checked at sketch level (`notes/reviews/lax-adj-swallowtail-2026-12-16.md` §5).
  1. *Counit.* RΦ(g) = r ε_z ∘ r ℓ g = g, so RΦ = 1 on the nose. Take the counit to be the identity.
  2. *Unit.* For V′ : ℓy → z, u_{V′} := ε_{V′} : V′ = V′ ∘ ε_{ℓy} ⇒ ε_z ∘ ℓ r V′ = ΦR(V′). It is natural in V′ by the 2-cell axiom of the lax transformation ε.
  3. *First triangle.* R(u_{V′}) = r(ε_{V′}) = 1, which is rε = 1 at naturality cells.
  4. *Second triangle.* u_{Φg} = ε_{ε_z ∘ ℓg} = (ε_{ε_z} ∘ ℓg) · (ε_z ∘ ε_{ℓg}) = θ_z ∘ ℓg, by the composition axiom and ε_{ℓg} = 1, where θ_z := ε_{ε_z} : ε_z ⇒ ε_z (its source is ε_z ∘ ε_{ℓrz} = ε_z and its target ε_z ∘ ℓ(rε_z) = ε_z). So the second triangle holds iff θ_z = 1 (take g = 1_{rz} for "only if"). This is the swallowtail. The "only if" holds for *any* adjunction R ⊣ Φ with these R and Φ, not only for the one with unit ε_V: R(θ_z ∘ ℓg) = R(1), and the hom bijection of the adjunction then forces θ_z = 1.
  5. *θ_z is idempotent.* The 2-cell axiom of ε at the cell θ_z : ε_z ⇒ ε_z reads θ_z · (θ_z ∘ ε_{ℓrz}) = (ε_z ∘ ℓ r θ_z) · θ_z. Here ε_{ℓrz} = 1 and r θ_z = r(ε_{ε_z}) = 1, so θ_z θ_z = θ_z.
  6. *The swallowtail is not automatic.* Take A = 1, so a lax adjunction 1 ⇄ B is an object t with a lax ε : Δ_t ⇒ 1 and ε_t = 1. Let B have objects t, z, one non-identity 1-cell e : t → z, and endo-cells of e forming the monoid {1, m} with m·x = m. Then ε_z = e with ε_e = m is a lax transformation (the 2-cell axiom at α asks m·α = m), all axioms hold, and θ_z = m ≠ 1. The hom-adjunction would make e terminal in B(t, z), which fails, and no object of B is lax-initial in the hom-wise sense. This is checked in Agda (`Descent/LaxAdjSwallowtail`, `Counterexample`, for an arbitrary strict 2-category in the general part): θ is idempotent (`θ-idem`), it is the identity once it has a left inverse (`θ-inv→id`), and θ = 1 at every z iff every ε_z is terminal in its hom with the canonical cell (`swallowtail→terminal`, `terminal→swallowtail`). The Agda covers A = 1. The computation for general A is items 1–5.
  7. *Under CF-L, θ_z = 1.* By the clause "ε restricts to ε^♮", ε_z is isomorphic to the pseudo square j(ε^♮_z), and a square isomorphic to a pseudo square is pseudo. So ε_z = j(w) for a 1-cell w of the marked cotensor, from ℓ^♮ r z (identified with ℓ r z through the comparison j ℓ^♮ ≅ ℓ j) to z. Take the modification axiom of the invertible modification κ : j ε^♮ ≅ ε j at w. It gives ε_{j w} = (κ ∘ ℓ r j w) · j(ε^♮_w) · (j w ∘ κ)⁻¹, up to the comparison cells of j ℓ^♮ ≅ ℓ j at the endpoints. Every factor is invertible, since ε^♮ is marked `inv`. So θ_z = ε_{ε_z} is invertible. This uses the comparison j ℓ^♮ ≅ ℓ j, the invertibility of ε^♮'s naturality cells, and the clause. An invertible idempotent is the identity (5), so the swallowtail holds. In the locally posetal case θ_z = 1 trivially.
  8. *Conclusion.* Under CF-L, R ⊣ Φ with identity counit. So Φ is fully faithful, and u_{V′} is invertible iff V′ is in the essential image of Φ. (If V′ ≅ Φg, then u_{Φg} = θ_z ℓg = 1 and naturality transports invertibility. Conversely, u_{V′} itself is an iso V′ ≅ ΦR V′.) Now take V′ := V ∘ ε_{hσ}, with y = r hσ. The composition axiom gives u_{V ∘ ε_{hσ}} = (ε_V ∘ ℓ r ε_{hσ}) · (V ∘ θ_{hσ}) = ε_V = n, using r ε_{hσ} = 1 and θ_{hσ} = 1. So n is invertible iff V ∘ ε_{hσ} ≅ Φ(Z), with Z = r V = R(V ∘ ε_{hσ}). This is what (b)–(d) show. Invertibility of ε_{hσ} is not needed here.
  9. *What this changes elsewhere.* Without the clause, a lax adjunction in the sense of items 1–5 need not give the hom-adjunction. §5.2 takes CF-L⁻ to include the hom-wise (lax universal) form. If CF-L⁻ is read with the triangle form only, it is weaker still, and θ_z is a second idempotent that the clause kills, besides §5.2's δ.
- (b) *Testing after ℓ(G₁).* G₁ := (χ_φ, σ) : (e, φ) → y. The pseudo square ℓ(G₁) : χ_φ → χ^σ has bottom χ_φ and top ≅ χ^σ, both cocartesian. By (♮), precomposition with χ_φ and with χ^σ is injective on 1-cells over a fixed base 1-cell and bijective on 2-cells over a fixed base 2-cell, which is the 2-dimensional cocartesian property. So precomposition with ℓ(G₁) reflects isomorphisms of squares over a fixed base. It suffices to show Φ(Z) ∘ ℓ(G₁) ≅ V ∘ ε_{hσ} ∘ ℓ(G₁).
- (c) *Both sides.* Φ(Z) ∘ ℓ(G₁) = ε_{hσ′} ∘ ℓ(Z ∘ G₁) = ε_{hσ′} ∘ ℓ(G₂ ∘ F₃), by reduction 3 (Z ∘ G₁ = G₂ ∘ F₃ in q ↓ C). Here F₃ = (1_e, k′σ, λφ) = F_ū ∘ F_σ, so ℓ(F₃) has top h(ū) h(σ) and some square cell ζ. ε_{hσ′} ∘ ℓ(G₂) is a pseudo square with identity top up to the invertible cell e₂ ℓ̄(G₂) ≅ 1. On the other side, ε_{hσ} ∘ ℓ(G₁) ≅ (χ_φ, hσ, 1), so V ∘ ε_{hσ} ∘ ℓ(G₁) ≅ (χ_φ, hū ∘ hσ, h(λ) χ_φ). The two squares have the same edges, and their cells are ζ followed by the pseudo iso hσ′ χ_φ ≅ χ_{σ′φ}, and h(λ) χ_φ.
- (d) *ℓ on the 2-cell λ.* h(λ) is ℓ applied to the comma 2-cell (1, λ) : F_ū ∘ F_σ ⇒ F_{σ′}. That ℓ maps it to a 2-cell of the lax cotensor, ℓ(F₃) ⇒ ℓ(F_{σ′}), whose cotensor compatibility condition reads Σ_{ℓ(F_{σ′})} ∘ (h(λ) χ_φ) = ζ. Σ_{ℓ(F_{σ′})} is the pseudo iso hσ′ χ_φ ≅ χ_{σ′φ}. So the two cells in (c) agree, and Φ(Z) ∘ ℓ(G₁) ≅ V ∘ ε_{hσ} ∘ ℓ(G₁).

By (b) and (a), n is invertible. With reduction 1, h is strongly cocartesian. The inputs are ℓ's 2-functoriality, including its action on 2-cells of the comma, the 2-dimensional cocartesian property from (♮), and the structure of the hom-adjunction. No interchange with a non-invertible factor is used. Points to check: ~~the description of the hom-adjunction in (a)~~ (done in (a): it needs the swallowtail θ = 1, which CF-L's clause gives); ε ≅ ε^♮ in general (reduction 1, now the CF-L clause); and that the 2-dimensional cocartesian property follows from (♮)'s equivalence of marked hom-categories. In the posetal case (d) is reduction 3's equality, and the argument specialises to Theorem 5.1. **Status: sketch, unchecked.**

### 5.2 Does CF-L⁻ imply CF-L? (in-house, 2026-12-16)

CF-L⁻ is CF-L without the clause "ε restricts to ε^♮" (spec §9.2), with ℓ ⊣ r taken in the hom-wise sense (r ⊣ ε_z ∘ ℓ(–) on hom-categories, with identity counit). Under the triangle form alone this is an extra hypothesis, namely the swallowtail of §5.1 (a), items 4–6. Item 2 below uses it. Fix z : x → Y in E, put y := r z and χ := ℓ(y), and write ε_z = (1, ε̄, Σ_ε) and ε^♮_z = (1, ε̄^♮, Σ^♮) with Σ^♮ invertible.

1. **ε_z pseudo ⟺ CF-L at z.** If Σ_ε is invertible, then ε_z lies in the marked hom, where both ε_z and ε^♮_z represent r (the lax universal property restricts). So ε_z ≅ ε^♮_z. Conversely, CF-L makes ε_z pseudo.
2. **Σ_ε is split epi.** The lax hom-adjunction r ⊣ Φ (Φ = ε_z ∘ ℓ(–)) applied to the pseudo square ε^♮_z gives β : ε̄^♮ ⇒ ε̄ over the identity, with Σ_ε ∘ βχ = Σ^♮. So s := βχ ∘ (Σ^♮)⁻¹ is a section of Σ_ε, and δ := s ∘ Σ_ε is an idempotent endo-cell of ε̄χ with Σ_ε ∘ δ = Σ_ε.
3. **Reduction.** CF-L holds at z iff δ = 1. If δ = δ′χ for some δ′ : ε̄ ⇒ ε̄ over the identity, then uniqueness in the lax universal property (V = ε_z itself) gives δ′ = 1, so δ = 1. So CF-L⁻ ⇒ CF-L as soon as precomposition with cocartesian cells is *full* on endo-cells over identities. (♮) gives fullness only for *invertible* cells, because the marked hom-equivalence sees only pseudo squares. The non-invertible idempotent δ is exactly what it cannot lift. In the locally posetal case every endo-cell is an identity, which is `ε≡ε♮`.
4. **A failed counterexample.** Over C = D¹, take objects x, T, T′, a cocartesian χ : x → T, and g, g′ : T → T′ with β : g ⇒ g′, ζ : g′ ⇒ g, ζβ = 1. Add one non-whiskered cell Σ : g′χ ⇒ gχ with Σ ∘ βχ = 1 and Σ ≠ ζχ. Then (1, g′, Σ) has the lax universal property at z = gχ, while ε^♮_z = (1, g, 1) does not. But the lax counit then fails to exist at z′ = g′χ: the idempotent βχ ∘ Σ of g′χ is not a whiskering and admits no factorization. So the cell that would break CF-L also breaks CF-L⁻ elsewhere. This suggests an argument: apply the lax universal property at z₂ := ε̄χ, whose counit has the same ℓ(r z₂) = χ, to the lax square (1, ε̄, δ). Not yet closed. The naturality cells of ε at the squares (1, 1, Σ_ε) : z₂ → z and (1, 1, s) : z → z₂ compose to the identity on ε̄_z, which is one half of what is needed.

5. **Reformulation: CF-L ⟺ CF-L⁻ + the full 2-dimensional cocartesian property (2026-12-16).** Say p has **(FF)** if, for every cocartesian χ : x → T and all v, v′ : T → Y over the identity of p T, precomposition (–) ∘ χ is a bijection from cells v ⇒ v′ over the identity to cells vχ ⇒ v′χ over the identity. Given CF-L⁻ (hom-wise), CF-L holds iff (FF) holds. The two directions:
   - *(⇐)* (FF) at (ε̄, ε̄) gives δ = δ′χ, and item 3 gives δ = 1. Only fullness on endo-cells of ε̄ is used.
   - *(⇒)* Put w := v′χ. Since p v′ = 1, r w = r(χ) = y and ℓ r w = χ. Then P := (1, v′, 1) : χ → w is a pseudo square over 1_y, and so is ε^♮_w. Because ε^♮ is marked `inv`, the marked hom-adjunction has invertible unit, so B^♮(χ, w) ≃ A^♮(y, y), and P ≅ ε^♮_w. By the clause, P ≅ ε_w. So P is terminal among lax squares χ → w over 1_y, in the sense of a unique cell over the identity cell of 1_y (A(y, y) may have non-trivial endo-cells of 1_y; the argument only uses those over the identity). A lax square (1, v, Σ : vχ ⇒ v′χ) maps to P by b : v ⇒ v′ exactly when bχ = Σ. So terminality is the bijection of (FF) at (v, v′).

   Items 1 and 5 give CF-L pointwise. Assembling the isomorphisms ε_z ≅ ε^♮_z into the clause's modification is automatic: both sides of the modification axiom have the same R-image, and the hom-wise bijection makes them equal.
   CF-L at all arrows of the form v′χ already gives (FF), hence CF-L everywhere. The marked clause supplies (FF) only on *invertible* cells (item 3). So the open question is exactly whether CF-L⁻ forces (FF) on non-invertible cells. In Cat_ω, (FF) is the usual 2-dimensional universal property of cocartesian arrows. The swallowtail θ of §5.1 (a) plays no role here: under the hom-wise reading it is 1 automatically (§5.1 (a) item 4).
6. **A retract.** With z₂ := ε̄χ, the lax squares S := (1, 1, Σ_ε) : z₂ → z and S′ := (1, 1, s) : z → z₂ satisfy S S′ = 1 and S′ S = (1, 1, δ). Terminality of ε_z and ε_{z₂} among squares over 1_y gives unique m : S ε_{z₂} → ε_z and n : S′ ε_z → ε_{z₂}, with m n = 1 by terminality of ε_z, and δ = Σ₂ ∘ nχ, where ε_{z₂} = (1, ε̄₂, Σ₂). So δ = 1 iff n is an isomorphism onto ε_{z₂}, i.e. iff CF-L holds at z₂. This is the case w = ε̄χ of item 5.
7. **Monoid search (negative so far).** Small one-fibre candidates, where E(x, T) = {χ}, the endo-cells of χ form a monoid M and those of 1_T a monoid N, reduce CF-L⁻-without-CF-L at χ to a non-invertible σ ∈ M for which n ↦ σ·(nχ) is a bijection N → M and nχ = 1 only for n = 1. In a finite monoid, left multiplication by σ is bijective only if σ is invertible. For the bicyclic monoid ⟨σ, a | σa = 1⟩, the image of N would have to contain a and avoid aσ, and no submonoid does both. Larger shapes (several objects in the fibre) are not yet searched.

**Answered 2026-12-22 (§11): CF-L⁻ ⇒ CF-L in strict 2-Cat_lax.** Item 3's claim that the marked clause gives (FF) only on invertible cells was wrong: ℓ^♮ acts on all 2-cells of the marked comma, which lifts every m (§11.1). Earlier status: open. CF-L (with the clause) is the definition in use. The question is Question 1 of `conjectures/outbox/fibrations-with-lax-interchange.md`.

**What is not derived.** Riehl–Verity's statement that Fun^cc_C(a ↓ C, E) → E_a is an equivalence on the full lax hom is false (§4.1); the right statement is DJ-uni_L's, with pseudo squares. Whether the lax hom has the pseudo extension as a terminal object in general (as in §4.1) is not claimed.

## 6. Downstream over L

**Encode–decode (spec §9.4).** Its uses of DJ:
- step 2, enc : a ↓ ⟦Γ⟧ → E with enc ι ≅ nil, cocartesian-preserving: DJ-sec_L, for E glued by DESC₀ (CF-L holds for glued fibrations once Fib(X) carries the (♮) components and DESC₀ produces them; this is part of reading DESC with CF-L, §8).
- step 4, dec ∘ enc ≅ 1: both are cocartesian-preserving endomaps of a ↓ ⟦Γ⟧ over ⟦Γ⟧ (dec is assembled by DESC₁ from fibrewise maps that commute with transport by INIT-J1, so its squares over edges are pseudo), and they agree at ι up to an invertible ρ. They map into a comma, so they are strongly cocartesian (§4.2), and the invertible case of DJ-uni_L gives the isomorphism. Uniqueness among lax cells is not used. enc needs only DJ-sec_L as proved.
- INIT-J2 for enc ∘ dec ≅ 1 is fibrewise, over sets.

So encode–decode holds over L given CF-L (sketch), and with it Hom_{⟦Γ⟧}(a, b) ≃ Π_b, T-graph, T-loc (relative to T-hom⁻ and T-init, which are unchanged) and ℤ ≃ Hom(x, x) in the localised loop.

**G₁-tot, G, G⁺, G_k.** G₁-tot computes the homs of the collage through DJ applied to cocartesian-preserving maps out of k(a) ↓ cyl(f) and the glued triple, which is DJ-sec_L with DJ-uni_L at invertible ρ. The maps into the glued triple are not maps into a comma, so DJ-uni_L needs them strongly cocartesian. They are DJ-sec_L's h, which is strongly cocartesian by §5.1 (proved for a locally posetal ambient, sketched in general). G and G⁺ use DESC and G₁. Object-indexed colimits for a general index read the diagram through G. So all of these are **derived over L given CF-L at the level of the §5.1 sketch**: with full proof when everything is locally posetal, and with §5.1's general step (the 2-cell bookkeeping) still to be checked otherwise.

**Where L and P differ in the statements, not only the proofs.** Two DJ clauses change content: DJ-cocart's cocartesian cells, and DJ-uni's class of cells together with its hypothesis (strongly cocartesian maps). Nothing downstream used the dropped content. Encode–decode meets the new hypothesis automatically, and the G-chain meets it through §5.1.

## 7. The outbox prompt

`conjectures/answered/fibrations-with-lax-interchange-2026-12-22.md` (formerly in the outbox; answered 2026-12-22, §11) asked whether DJ-cocart, DJ-sec and DJ-uni as stated hold in every lax Gray-enriched 𝒢 and in 𝒦. §2–§4 answer this negatively in 𝒢 = 2-Cat, which embeds in 𝒦. The prompt is rewritten (standard 11): its main question is now the general theorem, that under CF-L the formal theory (DJ_L at every level, the Grothendieck construction for lax colimits) holds in every lax Gray-enriched category with the marked limits, together with whether CF-L agrees with Loubaton's and Gepner–Heine's cocartesian fibrations in 𝒦, or the exact hypothesis that is missing.

## 8. Open items left by this note

- **Independent check** of §2.3, §3.2, §5, §6: done (`notes/reviews/dj-over-l-2026-12-16.md`). It refuted DJ-uni_L as first stated, which §4.2 repairs.
- **DJ-sec_L for strongly cocartesian h** (§4.2): proved for a locally posetal ambient, general case sketched (§5.1). Independently checked (`notes/reviews/dj-sec-strong-cocart-2026-12-16.md`). Agda for the posetal proof: `Descent/DJSecStrong.agda` (honesty review passed). Ledger S58.
- **Agda for the DJ-uni_L counterexample** (review §3; Python check `scripts/s58/dj_uni_lax_counterexample.py`). Ledger S58.
- **DESC read with CF-L** (S59(a)): DESC₀ must produce the (♮) components of the glued fibration, and the identification of Fib(S)'s lax cells with Gepner–Heine's morphisms (*Fibrations in oriented category theory*, arXiv:2607.18418, Cor. 1.8.4) is now to be made for CF-L. The spurious structures of §2 show the old Fib(X) was not the intended object.
- **Agda for the positive results**: the characterisation half of DJ-cocart_L is Agda-checked for every locally posetal C (`Descent/DJCocartLaxSlice.agda`, §3.2; see §9). DJ-sec_L (strongly cocartesian h, `Descent/DJSecStrong.agda`), DJ-uni_L and the full CF-L adjunction data for π_a (`Descent/DJUniL.agda`) are now Agda-checked in locally posetal antisymmetric 2-categories, for global elements (§9.5).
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

### 9.4 The two §9.3 gaps (S59(a), 2026-12-16)

**(ii) DESC₀'s outputs.** The spec now lists them: glue^μ_Γ(e) → S with all of Fib(S)'s data (ℓ, ℓ^♮, the comparison, the unit, ε^♮). Semantically the glued map is a cocartesian fibration, and CF-L holds for it by §2.3's soundness sketch, so the head is sound.

**(i) DESC_{k+1} over lax morphisms of fibrations.** The rule is kept in its general form (all k-cells of Fib(S)), following standard 4, because there is now a source for it beyond cocartesian maps:
- *(∞,1) data.* Haugseng–Hebestreit–Linskens–Nuiten (arXiv:2011.08808, Thm E) give Cocart^lax(B) ≃ Fun^lax(B, Cat_∞), an equivalence of (∞,2)-categories that is straightening on objects. Here all functors over B correspond to lax natural transformations. A lax transformation F ⇒ G is a map B ⊠ D¹ → Cat_∞. For S = colim_Γ γ (μ = all), S ⊠ D¹ ≃ colim_Γ (γ(x) ⊠ D¹), because the Gray tensor of (∞,2)-categories is closed, so it is cocontinuous in each variable, and the inclusion Cat_∞ → Cat_(∞,2) is a left adjoint. So maps out of it are the limit of the maps out of the pieces, which is DESC₁ for all maps over S. Higher cells use S ⊠ Dᵏ the same way. At a general μ, the same argument needs ⊠ D¹ to commute with oriented colimits. That follows from Gepner–Heine's description of oriented colimits through Gray tensors (arXiv:2608.02592, Thm 1.8.1), together with associativity of ⊠ (sketch).
- *(∞,2) data.* ~~Abellán–Gagna–Haugseng (arXiv:2404.03971) prove unstraightening for lax transformations of (∞,2)-categorical functors, and the same argument applies (sketch).~~ **Corrected (§9.6):** AGH Thm A covers only the maps that preserve cartesian 2-morphisms, not all maps.
- *Cat_ω in general.* No source is known. It is written up as the outbox prompt `conjectures/outbox/lax-straightening-all-functors.md`: lax straightening Cocart^lax(S) ≃ Fun^lax(S, Cat_ω) at every dimension, and descent for all functors over an oriented colimit.

Every use in chapter 9 glues cocartesian maps: encode–decode's dec, G-nat, Prop. U. So the open part only affects DESC_{k+1}'s lax reading, never a derivation.

### 9.5 DJ-uni_L and π_a's CF-L data in Agda (S58(iii))

`src/CaTTExp/Descent/DJUniL.agda`, locally posetal antisymmetric 2-categories, no postulates:
- **Part A** (`CommaCFL`): π_a : a ↓ C → C satisfies the CFL record of `DJSecStrong`, with ℓ(x, σ) = (σ, refl) and counit (1, θ_z), strictly natural, as in §3.2.
- **Part B** (`DJUni`): DJ-uni_L. Let h be strongly cocartesian: invertible counit components at h of cocartesian 1-cells, and equalities along h of lax squares between them. Let h′ be any map over C. Then ρ : h ι → h′ ι over 1_a extends to κ := ε(h′φ̃) ∘ ℓ(ρ, 1) ∘ ε(hφ̃)⁻¹. It has the following properties.
  - κ is lax natural in the kernel's orientation.
  - The square against φ̃ is pseudo.
  - κ is unique among families over identities with that pseudo square. Lax naturality of the competitor is not needed.
  - κ ι = ρ.
  - If h′ is also strongly cocartesian and ρ is invertible, then κ is invertible (`Inv`).

  So only h needs the strong hypothesis for existence and uniqueness, which is weaker than §4.2's statement, where both are assumed.
- **Part C** (`DJSec`): DJSecStrong's Riehl–Verity h is a map over C with h ι = t ℓ(e, 1_a), and it is strongly cocartesian in Part B's sense. So DJ-sec_L and DJ-uni_L combine.

### 9.6 Corrections from the independent check of §9.3–§9.4 (S59(a))

The check (`notes/reviews/fib-cells-lax-straightening-2026-12-16.md`) confirmed the 0- and 1-cell match with Gepner–Heine Cor. 1.8.4, DESC₀'s outputs, and the (∞,1) case via HHLN Thm E. It raised three points.

**(A) Higher cells must be pseudo along cocartesian arrows.** Cor. 1.8.4's Fun^{oplax,cocart}_S is a non-full subcategory: its n-morphisms correspond to maps X → Y^{lax}_{Dⁿ} *of cocartesian fibrations* (GH Lemma 2.3.29), i.e. they are pseudo along cocartesian arrows. *Claim (sketch).* In Fib^{cc}(S) this condition is automatic. A k-cell of the computed context Fib(S) between (i, κ_i) and (i′, κ_{i′}) has, besides its E-component α (a cylinder over S), a component on ℓ. That component is a cell between [D¹, α] ∘ ℓ and ℓ′ ∘ (α ↓ S), compatible with κ_i and κ_{i′}. When κ_i and κ_{i′} are `inv`, this identifies [D¹, α] ∘ ℓ with ℓ′ ∘ (α ↓ S) up to invertible cells. At y in p ↓ S, (α ↓ S)(y) = (α_x, 1) is a pseudo square of the comma, so ℓ′ sends it to a pseudo square by (♮). Hence α's naturality square at the cocartesian arrow ℓ(y) is isomorphic to a pseudo square, i.e. α is pseudo along cocartesian arrows. This is the same mechanism as DJ-uni_L's pseudo square against φ̃. *Status: sketch.* It depends on reading a cell of a computed context componentwise, which is chapter 5's reading.

*Correction after the second check.* The ℓ-component of a 2-cell of Fib(S) is a directed 3-cell, so `inv` comparisons alone do not make [D¹, α] ∘ ℓ ≅ ℓ′ ∘ (α ↓ S). The argument goes through the ℓ^♮ variable instead. Its type, (p ↓ S)^♮ → [D¹, E]^♮, depends on E. The Gray tensor of contexts (chapter 5, §5.3) gives the cylinder component of a variable over the cylinder of the variables its type mentions, so the ℓ^♮-component of a k-cell is a map (p ↓ S)^♮ ⊗ Dᵏ → [D¹, E′]^♮ lying over the cylinder α of the E-component. Its 1-cell components therefore lie in the marked cotensor, i.e. they are pseudo squares. Evaluated at ℓ^♮(y), these components are α's naturality squares there. So α is pseudo at ℓ^♮(y), which is Gepner–Heine's condition (Lemma 2.3.29). It does not require α to be pseudo at every arrow. *Reading to confirm:* that chapter 5's cylinder of a variable typed by a map into a marked limit is typed into the marked limit. Chapter 5 states the Gray tensor of contexts only for pasting-shaped contexts, so the reading is now stated in spec §9.2 with the definition of Fib(X).

**(B) Orientation.** By `notes/conventions.md` §3, Gepner–Heine's Fun^{oplax}_S(X, Y) has n-morphisms Dⁿ ⊠ X → Y, the oplax row, while the kernel reads cells between maps as lax, E ⊗ D^{k−1} → E′ (spec §9.0, item 1). So Cor. 1.8.4 as stated matches Fib(S)'s cells only on 0- and 1-cells. Whether the oplax and lax readings differ affects only cells of dimension ≥ 2 whose components lie in the fibres, since by (A) the cells are pseudo along cocartesian arrows. A source is still needed. The dual statement (RMor, or Fun^{lax,cocart}) is not in arXiv:2608.02592: Corollary 4.4.3 is the only one of its kind there (checked 2026-12-16). Fallbacks: the duality (−)^{co}, which swaps the two Gray orders but turns the hom-level cocartesian condition of Gepner–Heine's definition into a cartesian one; or a direct proof. *Open, in S59(a)(B); asked as Question 2 of `conjectures/outbox/lax-straightening-all-functors.md`.* Nothing in chapter 9 uses Fib(S) cells of dimension ≥ 2 with non-invertible fibre components. At μ = all the derivation from DESC-univ below works for either orientation, since both Gray orders are cocontinuous in each variable.

*(B′) Duality does not give the lax counterpart (in-house, 2026-12-16).* Record three features of a fibration p : E → S:
- (i) the variance of its distinguished 1-arrows (cocartesian or cartesian);
- (ii) the variance of the hom functors Mor_E(x, y) → Mor_S(px, py) (cocartesian or cartesian fibrations);
- (iii) the Gray order of the cells between maps (lax or oplax).

Gepner–Heine's fibrations have opposite variances in (i) and (ii). By 2607.18418, Thm 1.7.1 (3), a cartesian fibration has cocartesian hom functors and conversely. Defs. 3.2.3 and 3.2.6 there fix the direction: a cocartesian fibration is the co-dual of an anticocartesian one, so its hom functors are naive cartesian, i.e. they lift a target in the base's own 2-cell direction. The kernel's CF-L fibrations have the same pattern. π_a has cartesian hom functors: over α : g ⇒ g′, the 2-cell (α) : (g, θ′ ∘ αf) → (g′, θ′) is the canonical lift of a target. So do the Grothendieck constructions of `scripts/s58/rv_h_strong_cocart.py`, where F(α) : Fg ⇒ Fg′ makes existence over g′ imply existence over g. So CF-L matches Gepner–Heine's *cocartesian* fibrations in (i) and (ii), and only (iii) differs.

How the three non-trivial dualities act (on (ii) for 2-dimensional data, through their effect on 2-cells; on (iii) by AM Prop. A.20–A.23, `conventions.md` §3.3):
- op reverses 1-cells: (i) flips, (ii) is kept, (iii) swaps.
- co reverses 2-cells: (i) is kept, (ii) flips, (iii) swaps.
- ° reverses both: (i) flips, (ii) flips, (iii) is kept.

Only the identity and ° preserve "opposite variances in (i) and (ii)", and both keep (iii). So no duality turns Cor. 1.8.4 (oplax cells, Gepner–Heine fibrations) into a statement about lax cells between fibrations of Gepner–Heine's kind. By AM Remark A.21 there are no other dualities of this kind. That remark covers global dualities only. Dualising fibrewise (applying Cor. 1.8.4 to d∘F and d∘G for a duality d of ∞Cat) moves laxity on the functor side, but the fibration side is still Cor. 1.8.4's oplax cells, so the conclusion is unchanged. Independently checked (`notes/reviews/fib-cells-lax-straightening-2026-12-16.md` §6). The op- and co-duals of Cor. 1.8.4 are statements about lax cells, but between fibrations with equal variances in (i) and (ii), which are not CF-L fibrations. The lax counterpart is therefore a genuinely separate statement and needs a proof, not a dualisation. This narrows S59(a)(B) to that statement, which is outbox Question 2 of `lax-straightening-all-functors.md`. Caveat: (ii) is read for 2-dimensional data. For higher data the hom functors are themselves fibrations of (∞,ω)-categories, and the bookkeeping recurses one dimension down. We expect the parity argument to survive that, but this has not been checked.

**(C) Which maps.** AGH Thm A identifies lax transformations of (∞,2)-functors with the maps of (0,1)-fibrations that preserve cartesian 2-morphisms. The first S58 review's h₀ (over D²) is a map outside that class. So "(∞,2) data, same argument" was wrong, and the spec rows and the outbox prompt were corrected by the check, around maps preserving cartesian cells at every hom level.

**New: at μ = all, descent for all maps follows from DESC-univ (sketch).** For a pseudo colimit S = colim_Γ γ and cocartesian E → S, DESC-univ gives E ≃ colim_x E_x with E_x := γ(x) ×_S E. Hence, for any E′ → S:
- *1-cells:* maps E → E′ over S are the limit of the maps E_x → E′ over S, by the colimit's universal property in the slice, and these are maps E_x → ι_x^* E′ over γ(x), by the pullback's.
- *Higher cells:* E ⊗ Dᵏ ≃ colim_x (E_x ⊗ Dᵏ), since − ⊗ Dᵏ has a right adjoint (chapter 8's closed structure), so the same holds for k-cells over S. Here a k-cell over S is a map E ⊗ Dᵏ → E′ whose composite to S factors through the projection to E.
- *The ℓ-components:* for any map i over S, the comparison κ_i : ℓ′ ∘ (i ↓ S) ⇒ [D¹, i] ∘ ℓ is the mate of the identity r′ [D¹, i] ℓ = (i ↓ S) under ℓ ⊣ r and ℓ′ ⊣ r′. So it is determined by i, as long as Fib(S)'s 1-cells take κ_i to be that mate. **Adopted (spec §9.2, DESC_{k+1}):** the ℓ- and ℓ^♮-components of the cells DESC_{k+1} quantifies over are the mates of their total-space components. For lax 1-cells κ_i would otherwise be free data and not unique (compare §4.1), and DESC-univ gives no descent for it, because p ↓ S need not decompose along the colimit.

So DESC_{k+1} over all maps of fibrations, at μ = all, is a consequence of DESC-univ together with the universal properties of colimits and pullbacks at every level. It needs no straightening and holds for every kind of data, (∞,ω) included. What stays open is the partially lax case (μ not all), where DESC-univ fails (§9.0) and lax gluing is genuinely about straightening. There the cocartesian-map reading is backed by Cor. 1.8.4 (modulo (B)), and the all-maps reading is open for the class in (C). *Status: sketch; needs an independent check.*


## 10. Restated over two-tier L (2026-12-16)

The kernel is now two-tier L (spec chapter 2; uniform L is archived in `notes/uniform-l-alternative.md`). Uniform and two-tier L differ only in interchange of the cells *inside* an object, which two-tier L makes an equation (for every object, as uniform L did for `ord` objects). This note never uses that kind of interchange:
- the model 𝒢 of §1 (strict 2-categories, lax transformations, lax Gray tensor) is the strict 2-truncated shape of the two-tier ambient as well: composition inside each object is strict, and the only directed interchange is that of cells between maps;
- CF-L (§2.3), DJ_L (§3–§5), Theorem 5.1 and the downstream derivations (§6) concern cells between maps and the marked/lax limits of chapter 6, which are the same in both cores;
- nothing here mentions `ord`, `iord` or a non-`ord` object.

So every statement above holds over two-tier L as written, with "L" read as the kernel. S59(b) (soundness of chapter 9 in the wider model class of uniform L, which had non-`ord` objects) is moot: Cat_ω is a model of two-tier L directly (spec §2.2), and every soundness claim of chapter 9 is a claim about Cat_ω. S59(a) (§9.3) is unaffected. The outbox prompt never mentioned the inner-interchange question and is correct as framed.

## 11. After the researcher response of 2026-12-22

The response and its verification are in `conjectures/answered/fibrations-with-lax-interchange-2026-12-22.md`. This section records what changes here and in the spec.

### 11.1 Settled at the strict height (2-Cat_lax)

- **CF-L⁻ ⇒ CF-L.** The (FF) lemma follows from the marked clause alone. For v, w : T → Y over 1 and m : vχ ⇒ wχ over 1, the marked comma 1-cells D_v = (vχ, 1, 1) and D_w : y → i_Y carry the comma 2-cell (m, 1). ℓ^♮ sends it to a 2-cell of pseudo squares, whose upper component, conjugated by the marked comparisons j_v, j_w : H_– ≅ d_Y(–), satisfies (j_w t j_v⁻¹)χ = d_Y m. Cancelling the equivalence d_Y = ℓ(i_Y) gives the lift. Faithfulness follows by factoring D_v through i_T. Then §5.2 item 3 gives δ = 1. §5.2's item 3 remark and item 7's search are superseded.
- **Theorem 5.1 in general (strict 2-Cat_lax).** A square out of a cocartesian arrow is local for the hom-wise adjunction iff its filler is cartesian for the hom functor. For a ↓ C every 2-cell is cartesian (its hom projection is a discrete fibration), and c_l (h(b) χ_x) = c_k with c_k cartesian, so h(b)χ_x is cartesian, and h(b) is cartesian by FF with prescribed image. So h is strongly cocartesian with no local posetality. This replaces the general sketch of §5.1 (reductions 1–4 and the second pass), which is kept only as history. The CF-L clause "ε restricts to ε^♮" becomes a theorem at this height. It stays in the spec, harmlessly, until §11.3's redefinition.
- **DJ-cocart_L for families (repair).** The clause "a cell τ into a ↓ C is cocartesian iff Θ_τ is invertible" is true at points and false in a non-empty context (the restriction of the contraction to (1, α) in 0 ↓ D² has identity fillers and non-invertible naturality). Repaired statement: τ is cocartesian iff τ is pseudo (factors through the marked cotensor) and Θ_τ is pointwise invertible. The lax image is all families with pointwise invertible Θ_τ.

### 11.2 Refuted at full height: the hom-wise reading of CF-L

At height ≥ 3 the hom-wise adjunction forces every cell of dimension ≥ 3 to be distinguished. So CF-L excludes D³ → 1, and π_a for C = D⁴. Read at full height, then, the spec's CF-L defines the cocartesian fibrations with (∞,2)-categorical fibres, and DJ-cocart_L is false. Nothing proved in-house is affected: every in-house proof is at the strict height, where the two readings agree.

### 11.3 Decision: the definition of cocartesian fibration

Adopt Gepner–Heine's cocartesian fibrations (2607.18418, Defs. 3.2.3–3.2.9, Thm 1.7.1, Cor. 4.3.15), stated in kernel form:
- **(CF-1)** the marked clause as now: ℓ^♮ ⊣ r^♮ with invertible unit, counit marked `inv` with pseudo-square components (1-cocartesian lifts);
- **(CF-hom)** for all x, y : E, the hom map E(x, y) → X(px, py) is a cartesian fibration in the dual sense, i.e. a cocartesian fibration of the co-dual, recursively in every hom, with distinguished cells stable under whiskering.

(CF-hom) is a tower, like the Inv scheme's (chapter 3). The kernel already admits towers of that shape for mark schemes. We considered "r restricted to the distinguished arrow object is an equivalence" (Cor. 4.3.15) as an alternative. It needs the distinguished cells first, so it is not simpler. The old lax ℓ ⊣ r with hom-wise adjunction becomes a theorem at the strict height (§11.1). Above it, it holds only for (∞,2) fibres, so it is dropped as an axiom. Reasons: this is the most general class for which straightening holds (standard 4), it is the class the semantics cites (Loubaton, Gepner–Heine), and it fixes DJ-cocart_L.

Consequences for DJ_L. DJ-cocart_L (π_a is cocartesian) is Gepner–Heine's Env(a) (2607.18418 §4.5). DJ-sec_L and DJ-uni_L at every height follow from their Thm 4.5.6, Fun^cocart_C(a ↓ C, E) ≃ E_a. Here "strongly cocartesian" becomes "preserves distinguished cells at every height", which agrees with the old notion at the strict height (response 1 §4). For the lax orientation of cells, being pseudo on the radial arrows already implies being strong (response 2 §6). The in-house Agda (`DJSecStrong`, `DJUniL`) proves the strict-height, locally posetal case of these statements and stays valid.

### 11.4 Refuted: DESC_{≥1} at lax markings with Gray comparison cells, and Theorem G as stated

In Cat_ω, the cocartesian fibration with fibres I and identity transport over D¹ is I × D¹. The kernel's lax colimit of that edge diagram is the Gray collage I ⊗ I (Gepner–Heine 2608.02592, Thm 4.3.7). Maps out of I × D¹ restrict to descent maps with *pseudo* comparison. Spec §9.2's Desc^μ instead reads the comparison along an unmarked arrow as a Gray (lax) 2-cell. So:
- **DESC₁ at the lax marking of D¹, for all maps of fibrations, is false in Cat_ω.** The universal Gray cocone (Z = I ⊗ I) is a 1-cell of Desc between glue(I, I, 1) and glue(Z, Z, 1) that is not the restriction of any map over D¹.
- **Theorem G** ("a diagram over ⟦Γ⟧ has a lax colimit, which is the total space of the glued cocartesian fibration") is false for the same diagram. So is G₁-tot ("the total space is the collage").
- **Both hold when every fibre is a groupoid**, since then A ⊗ D¹ ≃ A × D¹ (x ⊗ y is invertible when either factor is). This covers every downstream use in chapter 9 that has set or groupoid fibres: encode–decode for graphs, T-graph, T-loc, ℤ ≃ Hom(x, x), coequalisers of sets.
- **For cocartesian maps** (comparisons invertible along unmarked arrows), DESC₁ is sound at citation level: Gepner–Heine Cor. 1.8.4 together with the Gray mapping object of an oriented colimit. The orientation of the higher cells is the (B′) question.

Uses of G with general fibres (object-indexed colimits for a general index, §9.7; G⁺; G_k in `higher-inductive.md` §6) need one of two repairs: either "lax colimit" must be the cartesian-cylinder colimit (descent maps with pseudo comparison, the HHLN form), or the statement must be restricted to groupoid fibres. Choosing between these is §11.5's work item (b).

### 11.5 Work items (owner: this thread unless stated)

- (a) Spec §9.2 and §9.4: the CF-L definition per §11.3; DJ-cocart_L's family clause per §11.1; the status rows of §9.0. *Done 2026-12-22: spec §9.2 now states CF-1, CF-hom, CF-wh with the earlier rule kept as a strict-height theorem; DJ-cocart_L has its marked and distinguished forms.* Open: an in-house proof (not only the citation) of DJ-cocart_L^♮ and of DJ-sec_L/DJ-uni_L under the new definition above the strict height; the D³ hom computation stays on paper.
- (b) Spec §9.2 and §9.4: DESC_{≥1} at partially lax μ restricted to cocartesian maps (with Cor. 1.8.4 as the source), or with comparisons pseudo in the fibre direction. Theorem G restated, either for groupoid fibres or with the cartesian-cylinder colimit. Each use of G gets checked against the restated version. *Done 2026-12-22 for (b): restricted to cocartesian maps, G restated for groupoid fibres, uses audited in §11.6; F10g and F11c reopened and owned here.*
- (c) Agda (standard 9): the Gray-square defect (no functor I × D¹ → I ⊗ I over the pieces restricts to the universal Gray cocone), and the families defect for DJ-cocart_L. The D³ hom computation needs 3-cells, which the 2-categorical Agda does not have, so it stays paper and script.
- (d) `conjectures/outbox/lax-straightening-all-functors.md`: its descent question (Q1) is refuted as posed when Cocart^lax's cells are Gray (the Gray square is a counterexample on one edge). Its conventions for Fun^lax(S, Cat_ω) mix the cartesian and the Gray enrichment. It is withdrawn from "ready to send" and gets rewritten, around which enrichment makes straightening and descent hold together. *Done 2026-12-22: rewritten around the general question (Q1: which enrichment e ∈ {×, ⊠} and class of functors make straightening and descent both hold; Q2: total space as the e-colimit, which would restore G for general fibres; Q3: orientation (B′)). Ready to send.*


### 11.6 Audit of the affected uses (2026-12-22)

Every use, across the spec, the notes, the checker and the Agda, of DESC_{≥1} at a partially lax marking for all maps, or of G / G₁-tot with non-groupoid fibres. "Survives" means the use only needs groupoid (or set) fibres, gluing (DESC₀), invertible DESC₁ (uniqueness), or cocartesian maps.

| Use | Where | Verdict | Action |
|---|---|---|---|
| DESC_{k+1} at partially lax μ, all maps | spec/09 §9.2 schema | fails (Gray square) | restricted to cocartesian θ; HHLN-style relaxation is the rewritten outbox question |
| DESC semantics status ("(∞,1) data for all maps by lax straightening") | spec/09 status | fails as worded (HHLN's comparisons are pseudo, not Gray) | reworded |
| G-fibre, "lax colimit = total space" | spec/09 Theorem G, status rows | fails for non-groupoid fibres; holds for groupoid fibres | restated |
| G₁ existence, transport, uniqueness of gluing | spec/09, universe-free-principles §3.3 | survives (DESC₀, invertible DESC₁) | none |
| G₁-tot (homs of the collage from DESC-or and DJ) | universe-free-principles §3.3 steps 1–4 | fails at step 3 for non-groupoid homs | revision note; F10g reopened |
| Relative G₁, G⁺ total-space formula | spec/09 G⁺ row; §3.3 | survives for groupoid C_v, fails in general | row revised |
| Lists via G⁺ | spec/09 | survives (set-valued pieces) | none |
| §9.7 object-indexed colimits | spec/09 row 9.7 | "lax colimit as total space": groupoid-valued only; localisation of the glued total space survives as a statement about the DESC₀ total space | row revised; check pending (S59) |
| Prop G_k, Fib(⟦Γ⟧) ≃ lax diagrams | higher-inductive §6 | survives on objects and cocartesian maps; fails on all maps | revision note; F11c reopened |
| ℕ, ℤ, encode–decode, T-graph, T-loc, EX, coequalisers | notes passim | survive (set/groupoid fibres) | none |
| Checker vignette 16, `desc_datum` | checker | survives (DESC₀, discrete colimits, groupoid pieces) | none |
| EffectiveGroupoidQuotient | Agda | survives (groupoid data) | none |
| Map^{cc} in universe-classifiers | notes | survives (cocartesian maps) | none |
| Collage.agda | Agda | survives as the cartesian collage; its header's identification with the Gray pushout holds only for groupoid A | header corrected |
| RelCollage.agda, strict cylinder | Agda | survives | none |
| RelCollage.agda, "lax form over the Gray cylinder" remarks | Agda comments | the lax form is now suspect (it would make the collage the Gray pushout) | left as remarks; superseded by this table |

**What replaces the lost uses.** No use found needs the general (non-groupoid) total-space formula or DESC₁ for all maps: every concrete construction downstream uses set or groupoid fibres or cocartesian maps. The general statement that would restore them, which cylinder (cartesian, pseudo-in-the-fibre comparisons) makes straightening of all maps and descent hold together for all fibres, is the lead question of the rewritten `conjectures/outbox/lax-straightening-all-functors.md` (§11.5 (d)).
