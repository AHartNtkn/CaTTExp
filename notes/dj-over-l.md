# DJ and cocartesian fibrations over L

*Ledger S58 (and S59(a) in part). Thread "Re-derive DJ and its consequences over L" (first titled "… over uniform L") (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbEQqiZvEqQp4brkvZyQ3EaF`), 2026-12-16. Agda: `archive/agda/src/CaTTExp/Descent/DJLaxCounterexamples.agda`.*

## 0. Summary

The S56 audit found that the Riehl–Verity derivation of DJ (spec §9.4) is P-only, because step DJ-sec uses middle-four interchange of the non-invertible cocartesian lift χ_φ. Working it out over L shows that the problem is earlier and larger, and also that it has a repair.

1. **The definition of cocartesian fibration in spec §9.2 is too weak over L** (§2). Over L a "left adjoint with invertible unit" to r : [⟦D¹⟧, E] → p ↓ X is a *lax* adjunction (its counit is a lax transfor). In the lax model 𝒢 = 2-Cat (strict 2-categories, lax transformations), the map E → ⊤ for a four-arrow E has two non-isomorphic such left adjoints. Under one of them the lift of an identity is a non-invertible arrow, and DJ-sec fails already over C = ⊤. So the §9.2 definition does not determine the cocartesian 2-cells. **Agda-checked** (`Part1`).
2. **DJ-cocart as stated is false over L** (§3): "every 2-cell into a ↓ C is π_a-cocartesian" fails in the lax slice of the walking 2-cell, which has a non-invertible 2-cell over an identity. The correct clause: the π_a-cocartesian 2-cells are those whose lax-square filler is invertible. **Agda-checked** (`Part2`) in the classical 1-dimensional sense of cocartesian; the step from CF-L-cocartesian to that sense (in a locally posetal antisymmetric 2-category) is on paper.
3. **DJ-uni as stated is false over L** (§4): extensions of ρ : h ι ⇒ h′ ι to lax cells h ⇒ h′ over C are not unique (a collage over D¹ with a non-invertible vertical 2-cell has two). They are unique among extensions whose square against the universal cocartesian cell is pseudo. **Agda-checked** (`Part3`).
4. **Repair (CF-L), §2.3.** Add to the definition that ℓ restricts to the marked (pseudo) comma and cotensor, with a pseudo counit there. This excludes the spurious structure, holds for identity lifts, for every comma projection π_a (§3.2), and in Cat_ω (classical cocartesian arrows have the hom-wise universal property).
5. **DJ_L, §5.** With CF-L, a corrected DJ (DJ-cocart_L, DJ-sec_L, DJ-uni_L) is derived over L by the Riehl–Verity argument run on the marked cotensors, using interchange only with an invertible factor. The step S56 flagged (interchange of χ_φ with τ) becomes, for the cells τ that DJ-sec_L needs, an instance of "ℓ preserves pseudo squares", which is part of CF-L.
6. **Downstream, §6.** Encode–decode uses DJ only through DJ-sec_L and the invertible case of DJ-uni_L for endomaps of a ↓ ⟦Γ⟧, so encode–decode, T-graph, T-loc and ℤ ≃ Hom(x, x) are derived over L (sketch), given CF-L. G₁-tot, G, G⁺ and object-indexed colimits for a general index need DJ-sec_L's h strongly cocartesian. That is proved when the ambient is locally posetal (§5.1) and sketched in general.
7. **Kernel switch, §10.** The kernel is now two-tier L. Everything here concerns interchange of cells between maps (across objects), where uniform and two-tier L agree, so all of it holds over two-tier L unchanged.

Status: findings 1–3 are Agda-checked in finite models. Items 4–6 were independently checked (`notes/archive/reviews/dj-over-l-2026-12-16.md`). §2.3, §3.2 and DJ-sec_L are correct (sketch). **DJ-uni_L as first stated was false**: the review gives a CF-L fibration over D² with two cocartesian-preserving maps h₀, h₁ out of 0 ↓ D² that agree at ι and have no lax transformation h₀ ⇒ h₁ extending the identity. §4.2 now restates it for *strongly cocartesian* maps. §5.1 proves that DJ-sec_L's h is strongly cocartesian in every locally posetal antisymmetric 2-category with a CF-L fibration, and sketches the general case. The outbox prompt is rewritten around CF-L (§7).

## 1. Setting and conventions

**The model 𝒢.** Strict 2-categories, strict 2-functors, lax natural transformations and modifications, as a category enriched over 2-Cat with the lax Gray tensor. It is the strict, 2-truncated shape of the kernel's ambient: cells between maps are lax, interchange of two cells across an object is a directed 3-cell. Every counterexample below lives in a locally posetal 2-category with antisymmetric homs (at most one 2-cell between two 1-cells, invertible 2-cells are identities), so all 2-cell equations hold and every axiom reduces to the existence of 2-cells.

**Orientation.** The kernel's interchanger is χ_{α,β} : (f◁β);(α▷g′) → (α▷g);(f′◁β) (spec §2.1). Read in 𝒢:
- a 1-cell of the lax cotensor [D¹, E] from ζ₁ to ζ₂ (arrows of E) is (u, ū) with a 2-cell Σ : ū ∘ ζ₁ ⇒ ζ₂ ∘ u (the interchanger of the 1-cell with the universal cell ev : s ⇒ t);
- the naturality cell of a lax transfor ε : F ⇒ G at a 1-cell V : x → y is G V ∘ ε_x ⇒ ε_y ∘ F V;
- a 1-cell of the comma a ↓ C from (c, f) to (c′, f′) is (g, θ : g ∘ f ⇒ f′): a ↓ C is the **lax slice**. Its fibre over c is the full Hom_C(a, c), as spec §9 requires.

Sanity check of the orientation: for any E, the identity-arrow map const : E → [D¹, E] is a left adjoint of s : [D¹, E] → E with identity unit, and the naturality cell of its counit at V = (u, ū, Σ) is Σ itself, which runs in the required direction (`Part1.const-adj`).

**Cocartesian fibrations (spec §9.2).** p : E → X with a left adjoint ℓ to r : [D¹, E] → p ↓ X with invertible unit. A 2-cell into E is *cocartesian* if it lies in the essential image of ℓ.

**Pseudo cells.** A 2-cell of p ↓ X (or of [D¹, E]) is *pseudo* if its square filler (the Θ or Σ above) is invertible. The pseudo cells are the 2-cells of the **marked** comma (p ↓ X)^♮ := E ×_X [D¹, X]^♮ and the marked cotensor [D¹, E]^♮, defined by their maps: W → [D¹, E]^♮ is W × D¹ → E (the marked residual of spec §8.2). Both have the same points as the lax ones and fewer 2-cells. *(Corrected 2026-12-22: these are not chapter 6's partially lax limits with the generating cell marked, which over a constant diagram give E itself; `reviews/spec-collapse-audit-2026-12-22.md` §2.)*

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

- *const satisfies CF-L* (its counit components are identity squares, checked as `Part1.const-repaired`; its naturality cell at V is Σ_V, invertible when V is pseudo, and ℓ(u) = (u, u, id) is pseudo: on paper). *spurious does not*: ε at 1_{[1]} has filler c, which is not invertible (`Part1.spurious-not-repaired`). No other counit works either. ℓ^♮([1]) ≅ λ, and the iso is pseudo, since invertible 1-cells of a lax cotensor have invertible fillers. A pseudo square λ → 1_{[1]} has source component k, because ū ∘ λ factors through [0]. The triangle identity would then need k ≅ 1_{[1]}, which is false. (Review, `notes/archive/reviews/dj-over-l-2026-12-16.md` §1.)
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

**Strongly cocartesian maps.** A map h : F → E over C between CF-L fibrations is *strongly cocartesian* if [D¹, h] ℓ_F ≅ ℓ_E (h ↓ C). Equivalently, ε_E, including its naturality cells, is invertible along h of every square between cocartesian cells, lax ones included, and not only along pseudo ones. Under P this is "cocartesian-preserving". Every cocartesian-preserving map *into a comma* a ↓ C is strongly cocartesian, because ε_π is strictly natural (§3.2). The stronger hypothesis is needed. In the review's counterexample (`notes/archive/reviews/dj-over-l-2026-12-16.md` §3, `scripts/s58/dj_uni_lax_counterexample.py`), h₀, h₁ : 0 ↓ D² → E preserve cocartesian cells in the sense of spec §9.2, also along pseudo squares. They differ only on the vertical cell (1, α) (A₀ ≤ A₁ ≤ α_! = A₁), and there is no lax h₀ ⇒ h₁ over D² extending 1_s. Only h₁ is strongly cocartesian.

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

*Agda.* `archive/agda/src/CaTTExp/Descent/DJSecStrong.agda` checks Theorem 5.1 for an arbitrary CF-L fibration between locally posetal antisymmetric 2-categories (`Theorem.strongly-cocartesian′`, for every lax square of a ↓ C between cocartesian 1-cells, and `component-inv`, invertibility of the counit's components at h of cocartesian 1-cells; no postulates). CF-L is encoded as the lax adjunction data (identity unit, lax natural counit, both triangle identities, ℓ a 2-functor) plus the marked clause with its own counit ε♮. That the lax counit equals ε♮ and has pseudo components is derived there (`ε≡ε♮`, `ε-ps`), which is the extra line the independent check asked for. No normalisation ℓ(x, 1) = 1_x is needed. The identity fibration is given as an instance, so the hypotheses are satisfiable.

*Finite checks.* `scripts/s58/rv_h_strong_cocart.py` computes all lax left adjoints with identity unit for small E over the base 0 ⇉ 1 → 2 (with f ≤ f′), keeps those satisfying CF-L, and tests strong cocartesianness of the Riehl–Verity h directly. It tries oplax Grothendieck constructions of random poset-valued 2-functors and every sub-2-category of each with fewer 2-cells (145 2-categories in the recorded run). The 45 CF-L instances are exactly the full Grothendieck constructions (none of the 2-cell-deleted variants is CF-L), and all 45 pass. This is weak evidence on its own; the proof above is what settles the posetal case. A hand-built E in which ℓ̄ on lax squares would be the greatest filler is not CF-L at all (no lax left adjoint exists), which is how the search first went wrong: ℓ is a 2-functor, so its value on a lax square is forced by composites, not by maximality.

*General 𝒢 (sketch).* Without local posetality the same four steps produce a cell n : h(k′) e₁ ⇒ e₂ ℓ̄(Z) (step 1) and a cell m : e₂ ℓ̄(Z) χ^σ ⇒ h(k′) e₁ χ^σ (step 3). The marked adjunction makes precomposition with χ^σ locally fully faithful on cells over identities: a cell b χ^σ ⇒ a χ^σ over 1 lifts uniquely to b ⇒ a, by applying the hom-wise adjunction to the lax square (1, b, m) and comparing with the pseudo square (1, a, 1). What is left is to check that n χ^σ and m are mutually inverse, which is a coherence computation (ℓ's 2-functoriality against the modification axioms of ε). Not written. The outbox prompt asks for the general theorem (DJ_L at every level), which includes this.

*General 𝒢, progress 2026-12-16 (sketch).* Four reductions narrow the obligation.
0. **Review of the second pass (2026-12-16, `notes/archive/reviews/dj-sec-general-and-fib-cells-2026-12-16.md`).** Reductions 2–3 and steps (a)–(d) below hold at sketch level. For (a), any iso V ∘ ε ≅ Φ(Z) suffices. For (b), the base components are identities, so the 2-dimensional cocartesian property lifts the iso. The gap is reduction 1's use of ε ≅ ε^♮. In general there is only the comparison c : ε^♮ ⇒ ε, the unit of r ⊣ Φ at ε^♮, and its invertibility is equivalent to the theorem itself. **Resolution:** CF-L in spec §9.2 now also requires that ε restricts to ε^♮ (true in Cat_ω; derived in the posetal case, `ε≡ε♮`). Whether the other clauses imply it is an open question, recorded under S58. With the clause, the general argument is complete at sketch level. One coherence fact is used in (a): ε's naturality cell θ_z := ε_{ε_z} at the square ε_z itself (from ℓ(r z) to z) is the identity. An earlier version of this item said it follows from the triangle identities and the modification axiom. That is wrong: the triangles only give r(θ_z) = 1. θ_z = 1 is the swallowtail, and it does not follow from the lax adjunction axioms (Agda counterexample, `Descent/LaxAdjSwallowtail`). It does follow under CF-L, because θ_z is always idempotent and the clause makes it invertible. See (a) below.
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
  *Invertible unit (sketch, 2026-12-16).* With η : 1 ≅ rℓ pseudo and invertible triangle cells τ : εℓ ∘ ℓη ≅ 1, ρ : rε ∘ ηr ≅ 1, put R(V′) := r V′ ∘ η_y and keep Φ. Then RΦ ≅ 1 through η's invertible naturality cell and ρ. The unit at V′ is (ε_{V′} ∘ ℓη_y) conjugated by τ_y. The second triangle again reduces to θ_z = ε_{ε_z}, now conjugated by τ and ρ, being the identity, together with the swallowtail coherence between τ and ρ. Under CF-L, θ_z is invertible (item 7). Then the swallowtail composite Ψ_z, made of θ_z and the triangle cells, is invertible, and correcting the unit (or ρ) by Ψ_z⁻¹ gives a hom-wise adjunction with invertible counit. This is the analogue of adjointifying a biadjunction (Gurski, *Biequivalences in tricategories*, TAC 26, 2012), but Gurski's setting has pseudo transformations, while here the interchanger in the swallowtail is θ_z itself. That is also why the counterexample of item 6 cannot be repaired: there θ = m is not invertible. Items 6–8 then hold up to these invertible cells. The idempotence of θ_z (item 5) uses the strict triangles; in this setting it holds up to the same conjugation. Independently checked at sketch level (`notes/archive/reviews/lax-adj-swallowtail-2026-12-16.md` §5).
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

**Answered 2026-12-22 (§11): CF-L⁻ ⇒ CF-L in strict 2-Cat_lax.** Item 3's claim that the marked clause gives (FF) only on invertible cells was wrong: ℓ^♮ acts on all 2-cells of the marked comma, which lifts every m (§11.1). Earlier status: open. CF-L (with the clause) is the definition in use. The question is Question 1 of `conjectures/answered/fibrations-with-lax-interchange-2026-12-22.md`.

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

- **Independent check** of §2.3, §3.2, §5, §6: done (`notes/archive/reviews/dj-over-l-2026-12-16.md`). It refuted DJ-uni_L as first stated, which §4.2 repairs.
- **DJ-sec_L for strongly cocartesian h** (§4.2): proved for a locally posetal ambient, general case sketched (§5.1). Independently checked (`notes/archive/reviews/dj-sec-strong-cocart-2026-12-16.md`). Agda for the posetal proof: `Descent/DJSecStrong.agda` (honesty review passed). Ledger S58.
- **Agda for the DJ-uni_L counterexample** (review §3; Python check `scripts/s58/dj_uni_lax_counterexample.py`). Ledger S58.
- **DESC read with CF-L** (S59(a)): DESC₀ must produce the (♮) components of the glued fibration, and the identification of Fib(S)'s lax cells with Gepner–Heine's morphisms (*Fibrations in oriented category theory*, arXiv:2607.18418, Cor. 1.8.4) is now to be made for CF-L. The spurious structures of §2 show the old Fib(X) was not the intended object.
- **Agda for the positive results**: the characterisation half of DJ-cocart_L is Agda-checked for every locally posetal C (`Descent/DJCocartLaxSlice.agda`, §3.2; see §9). DJ-sec_L (strongly cocartesian h, `Descent/DJSecStrong.agda`), DJ-uni_L and the full CF-L adjunction data for π_a (`Descent/DJUniL.agda`) are now Agda-checked in locally posetal antisymmetric 2-categories, for global elements (§9.5).
- **Spec**: §9.2's definition replaced by CF-L, §9.4's DJ by DJ_L, §9.0's rows updated (done in the same PR as this note).

## 9. Follow-up, 2026-12-16

### 9.1 DJ-cocart_L in Agda for every locally posetal C

`archive/agda/src/CaTTExp/Descent/DJCocartLaxSlice.agda` takes an arbitrary locally posetal 2-category C (proof-irrelevant, antisymmetric 2-cells, composition monotone) and a : C, builds the lax slice a ↓ C with the kernel's orientation, and proves on the underlying 1-categories, for the classical notion `CocartLemmas.Over.IsCocart`:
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
- *Cat_ω in general.* The proposed full cylinders face obstructions to both straightening and partially lax descent. See the [counterexamples](conjectures/answered/lax-straightening-all-functors-2026-12-22.md). See §9.6 (B), (C) below.

Every use in chapter 9 glues cocartesian maps: encode–decode's dec, G-nat, Prop. U. The partially lax comparison must also specify which coherence cells the descent data admit (§9.6).

### 9.5 DJ-uni_L and π_a's CF-L data in Agda (S58(iii))

`archive/agda/src/CaTTExp/Descent/DJUniL.agda`, locally posetal antisymmetric 2-categories, no postulates:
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

**(B) Orientation.** By `notes/conventions.md` §3, Gepner–Heine's Fun^{oplax}_S(X, Y) has n-morphisms Dⁿ ⊠ X → Y, the oplax row, while the kernel reads cells between maps as lax, E ⊗ D^{k−1} → E′ (spec §9.0, item 1). So Cor. 1.8.4 as stated matches Fib(S)'s cells only on 0- and 1-cells. Whether the oplax and lax readings differ affects only cells of dimension ≥ 2 whose components lie in the fibres, since by (A) the cells are pseudo along cocartesian arrows. **Resolved 2026-12-22.** The [direct proof](conjectures/answered/lax-straightening-all-functors-2026-12-22.md) uses RMor for left-enriched diagrams and the vertical part of the oplax parameter object. For E ⊗ K → E′ one tests every distinguished positive cell of E against every positive cell of K. Part (A) checks the condition on cocartesian 1-arrows. Extending this to the full conclusion requires the higher tests as well, as the example in §6 of that proof shows. Nothing in chapter 9 uses Fib(S) cells of dimension ≥ 2 with non-invertible fibre components. At μ = all the derivation from DESC-univ below works for either orientation, since both Gray orders are cocontinuous in each variable.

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

So DESC_{k+1} over all maps of fibrations, at μ = all, is a consequence of DESC-univ together with the universal properties of colimits and pullbacks at every level. It needs no straightening and holds for every kind of data, (∞,ω) included. **Partially lax μ (2026-12-22).** The [counterexamples](conjectures/answered/lax-straightening-all-functors-2026-12-22.md) separate two issues. Preserving the hom-level lifts can exclude a lax diagram transformation already over D². On a single unmarked edge, a lax comparison of fibre functors need not extend to a map of total categories, even allowing every such map. The latter obstruction applies whenever the comparison in the descent hom allows the directed square of §4. Applying it to a particular implementation of Desc requires checking the marks on that comparison. The mapping-object result in (B) alone gives no partially lax gluing theorem.


## 10. Restated over two-tier L (2026-12-16)

The kernel is now two-tier L (spec chapter 2; uniform L is archived in `notes/archive/uniform-l-alternative.md`). Uniform and two-tier L differ only in interchange of the cells *inside* an object, which two-tier L makes an equation (for every object, as uniform L did for `ord` objects). This note never uses that kind of interchange:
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
- **Which notion of cocartesian family (review F2).** After §11.3 there are two: (i) the *marked image*, families that factor through the marked cotensor with pointwise invertible filler, i.e. the families of cocartesian lifts produced by (CF-1); (ii) the *distinguished* families, those landing in the distinguished arrow object B_d that Cor. 4.3.15 straightens. At the strict height every 2-cell of a ↓ C is cartesian for the hom projection, so the restricted contraction in 0 ↓ D² is distinguished. Hence DJ-cocart_L reads in two forms, both true at the strict height. (DJ-cocart_L^♮) τ is in the marked image iff τ is pseudo and Θ_τ is pointwise invertible; this is the repair above, and the old clause is false for it. (DJ-cocart_L^d) τ is distinguished iff Θ_τ is pointwise invertible; this is the old clause, which is true for it. The spec states both, and "cocartesian" without qualification means (i), the notion the rules CF-1 and DESC use.
- **P1 (review).** (m, 1) lies in the marked comma because the marked cotensor is locally full in 2-Cat_lax. At higher height its mixed cell is an identity, so the (FF) step survives there too.

### 11.2 Refuted at full height: the hom-wise reading of CF-L

At height ≥ 3 the hom-wise adjunction forces every cell of dimension ≥ 3 to be distinguished. So CF-L excludes D³ → 1, and π_a for C = D⁴. Read at full height, then, the spec's CF-L defines the cocartesian fibrations with (∞,2)-categorical fibres, and DJ-cocart_L is false. Nothing proved in-house is affected: every in-house proof is at the strict height, where the two readings agree. *Precision (review P2):* D³ → 1 refutes the strong (hom-wise) reading. Under the weaker internal-adjunction reading D³ → 1 does satisfy CF-L, but that reading does not give the hom-wise property above height 2, which the DJ proofs use. Either way the switch of §11.3 is needed, and the spec's "hom-wise adjunction" sentence holds only at the strict height.

*The earlier CF-L, for reference* (spec §9.2 until 2026-12-22; the "clause ε restricts to ε^♮" of §5.1 is its last clause). A cocartesian fibration p : E → X (**CF-L**) is a map with a left adjoint ℓ to r : `[⟦D¹⟧, E] → p ↓ X` whose unit is invertible, such that ℓ restricts to the marked comma and cotensor: a map ℓ^♮ : (p ↓ X)^♮ → [⟦D¹⟧, E]^♮ with an invertible cell j ℓ^♮ ≅ ℓ j, left adjoint to the restriction r^♮ with the same unit and a counit ε^♮ marked `inv` (so its naturality cells are invertible) whose components are pseudo squares, and ε restricts to ε^♮ (an invertible cell j ε^♮ ≅ ε j over the comparison; so ε's components are pseudo squares). The last clause holds in Cat_ω. It also makes the counit's naturality cell at its own components the identity (the swallowtail: that cell is always idempotent, and the clause makes it invertible), so the lax adjunction is a hom-wise adjunction r ⊣ ε ∘ ℓ(–). Without the clause, the triangle identities do not give this (`Descent/LaxAdjSwallowtail`; `notes/dj-over-l.md` §5.1 (a)). In locally posetal antisymmetric 2-categories it follows from the others (`Descent/DJSecStrong`, `ε≡ε♮`). Whether it follows in general is open, and it is equivalent to the general case of DJ-sec_L's strong cocartesianness (`notes/dj-over-l.md` §5.1; ledger S58). Here (–)^♮ is the marked cotensor and comma of spec §9.2 (maps W × ⟦D¹⟧ → E), so its cells between maps are the pseudo squares. This is finite data over limits, not a new judgment.

### 11.3 Decision: the definition of cocartesian fibration

Adopt Gepner–Heine's cocartesian fibrations (2607.18418, Defs. 3.2.3–3.2.9, Thm 1.7.1, Cor. 4.3.15), stated in kernel form:
- **(CF-1)** the marked clause as now: ℓ^♮ ⊣ r^♮ with invertible unit, counit marked `inv` with pseudo-square components (1-cocartesian lifts);
- **(CF-hom)** for all x, y : E, the hom map E(x, y) → X(px, py) is a cartesian fibration in Gepner–Heine's sense (Def. 3.2.3), recursively in every hom, and whiskering induces maps of cartesian fibrations (Thm 1.7.1 (3), dualised). *Corrected 2026-12-22 after the independent review (`archive/reviews/lax-interchange-answer-verification-2026-12-22.md` F1): an earlier wording, "a cocartesian fibration of the co-dual", has the wrong variance above the strict height. GH-cartesian is the coop-dual of GH-cocartesian, while the co-dual of GH-cocartesian is the naive anticocartesian notion; for 1-categorical homs co does nothing.*

(CF-hom) is a tower, like the Inv scheme's (chapter 3). The kernel already admits towers of that shape for mark schemes. We considered "r restricted to the distinguished arrow object is an equivalence" (Cor. 4.3.15) as an alternative. It needs the distinguished cells first, so it is not simpler. The old lax ℓ ⊣ r with hom-wise adjunction becomes a theorem at the strict height (§11.1). Above it, it holds only for (∞,2) fibres, so it is dropped as an axiom. Reasons: this is the most general class for which straightening holds (standard 4), it is the class the semantics cites (Loubaton, Gepner–Heine), and it fixes DJ-cocart_L.

Consequences for DJ_L. DJ-cocart_L (π_a is cocartesian) is Gepner–Heine's Env(a) (2607.18418 §4.5). DJ-sec_L and DJ-uni_L at every height follow from their Thm 4.5.6, Fun^cocart_C(a ↓ C, E) ≃ E_a. Here "strongly cocartesian" becomes "preserves distinguished cells at every height", which agrees with the old notion at the strict height (response 1 §4). For the lax orientation of cells, being pseudo on the radial arrows already implies being strong (response 2 §6). The in-house Agda (`DJSecStrong`, `DJUniL`) proves the strict-height, locally posetal case of these statements and stays valid.

### 11.4 Refuted: DESC_{≥1} at lax markings with Gray comparison cells, and Theorem G as stated

In Cat_ω, the cocartesian fibration with fibres I and identity transport over D¹ is I × D¹. The kernel's lax colimit of that edge diagram is the Gray collage I ⊗ I (Gepner–Heine 2608.02592, Thm 4.3.7). Maps out of I × D¹ restrict to descent maps with *pseudo* comparison. Spec §9.2's Desc^μ instead reads the comparison along an unmarked arrow as a Gray (lax) 2-cell. So:
- **DESC₁ at the lax marking of D¹, for all maps of fibrations, is false in Cat_ω.** The universal Gray cocone (Z = I ⊗ I) is a 1-cell of Desc between glue(I, I, 1) and glue(Z, Z, 1) that is not the restriction of any map over D¹.
- **Theorem G** ("a diagram over ⟦Γ⟧ has a lax colimit, which is the total space of the glued cocartesian fibration") is false for the same diagram. So is G₁-tot ("the total space is the collage").
- **Both hold when every fibre is a groupoid**, since then A ⊗ D¹ ≃ A × D¹ (x ⊗ y is invertible when either factor is). This covers every downstream use in chapter 9 that has set or groupoid fibres: encode–decode for graphs, T-graph, T-loc, ℤ ≃ Hom(x, x), coequalisers of sets.
- **For cocartesian maps** (comparisons invertible along unmarked arrows), DESC₁ is sound at citation level on 1-cells: Gepner–Heine Cor. 1.8.4 together with the Gray mapping object of an oriented colimit. Higher cells (DESC_{≥2}) still wait on the orientation question (B′) (review P3). μ = all descent and the HHLN citation are unaffected.

Uses of G with general fibres (object-indexed colimits for a general index, §9.7; G⁺; G_k in `higher-inductive.md` §6) need one of two repairs: either "lax colimit" must be the cartesian-cylinder colimit (descent maps with pseudo comparison, the HHLN form), or the statement must be restricted to groupoid fibres. Choosing between these is §11.5's work item (b).

### 11.5 Work items (owner: this thread unless stated)

- (a) Spec §9.2 and §9.4: the CF-L definition per §11.3; DJ-cocart_L's family clause per §11.1; the status rows of §9.0. *Done 2026-12-22: spec §9.2 now states CF-1, CF-hom, CF-wh with the earlier rule kept as a strict-height theorem; DJ-cocart_L has its marked and distinguished forms.* Open: an in-house proof (not only the citation) of DJ-cocart_L^♮ and of DJ-sec_L/DJ-uni_L under the new definition above the strict height; the D³ hom computation stays on paper.
- (b) Spec §9.2 and §9.4: DESC_{≥1} at partially lax μ restricted to cocartesian maps (with Cor. 1.8.4 as the source), or with comparisons pseudo in the fibre direction. Theorem G restated, either for groupoid fibres or with the cartesian-cylinder colimit. Each use of G gets checked against the restated version. *Done 2026-12-22 for (b): restricted to cocartesian maps, G restated for groupoid fibres, uses audited in §11.6; F10g and F11c reopened and owned here.*
- (c) Agda (standard 9): the Gray-square defect (no functor I × D¹ → I ⊗ I over the pieces restricts to the universal Gray cocone; *done: `Descent/GraySquare`; families defect: `Descent/DJCocartFamilies`, honesty review passed, PR 1164*), and the families defect for DJ-cocart_L, stated explicitly for the marked image (review F3): the restricted contraction in 0 ↓ D² has identity filler but does not factor through the marked cotensor. The D³ hom computation needs 3-cells, which the 2-categorical Agda does not have, so it stays paper and script.
- (d) `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`: its descent question (Q1) is refuted as posed when Cocart^lax's cells are Gray (the Gray square is a counterexample on one edge). Its conventions for Fun^lax(S, Cat_ω) mix the cartesian and the Gray enrichment. It is withdrawn from "ready to send" and gets rewritten, around which enrichment makes straightening and descent hold together. *Done 2026-12-22: rewritten around the general question (Q1: which enrichment e ∈ {×, ⊠} and class of functors make straightening and descent both hold; Q2: total space as the e-colimit, which would restore G for general fibres; Q3: orientation (B′)). Ready to send.*


### 11.6 Audit of the affected uses (2026-12-22)

Every use, across the spec, the notes, the checker and the Agda, of DESC_{≥1} at a partially lax marking for all maps, or of G / G₁-tot with non-groupoid fibres. "Survives" means the use only needs groupoid (or set) fibres, gluing (DESC₀), invertible DESC₁ (uniqueness), or cocartesian maps.

| Use | Where | Verdict | Action |
|---|---|---|---|
| DESC_{k+1} at partially lax μ, all maps | spec/09 §9.2 schema | fails (Gray square) | restricted to cocartesian θ; HHLN-style relaxation is the rewritten outbox question |
| DESC semantics status ("(∞,1) data for all maps by lax straightening") | spec/09 status | fails as worded (HHLN's comparisons are pseudo, not Gray) | reworded |
| G-fibre, "lax colimit = total space" | spec/09 Theorem G, status rows | fails for non-groupoid fibres; holds for groupoid fibres | restated |
| G₁ existence, transport, uniqueness of gluing | spec/09, universe-free-principles §3.3 | survives (DESC₀, invertible DESC₁) | none |
| G₁-tot (homs of the collage from DESC-or and DJ) | universe-free-principles §3.3 steps 1–4 | fails at step 3 for non-groupoid homs | revision note; F10g reopened |
| Relative G₁, G⁺ total-space formula | spec/09 G⁺ row; §3.3 | survives for groupoid base pieces B_e; fails for a directed B_e even with point fibres (corrected 2026-12-22, §14) | row revised |
| Lists via G⁺ | spec/09 | survives (set-valued pieces) | none |
| §9.7 object-indexed colimits | spec/09 row 9.7 and §9.7 | "lax colimit as total space": groupoid fibres only. Pseudo colimit as localisation of the DESC₀ total space at cocartesian cells: survives for every index (checked 2026-12-22: maps out of E[cocart⁻¹] are cocartesian functors to Z × I, hence by straightening of cocartesian functors maps out of the pseudo colimit). Sequential colimits: survive. Left Kan extensions: survive for indices with groupoid homs; in general they depend on the Gray vs cartesian weighting (outbox Q2) | §9.7 revised |
| Prop G_k, Fib(⟦Γ⟧) ≃ lax diagrams | higher-inductive §6 | survives on objects and cocartesian maps; fails on all maps | revision note; F11c reopened |
| ℕ, ℤ, encode–decode, T-graph, T-loc, EX, coequalisers | notes passim | survive (set/groupoid fibres) | none |
| Checker vignette 16, `desc_datum` | checker | survives (DESC₀, discrete colimits, groupoid pieces); removed 2026-12-29 for descent as (lift) at ⋆ (S156) | none |
| EffectiveGroupoidQuotient | Agda | survives (groupoid data) | none |
| Map^{cc} in universe-classifiers | notes | survives (cocartesian maps) | none |
| Collage.agda | Agda | survives as the cartesian collage; its header's identification with the Gray pushout holds only for groupoid A | header corrected |
| RelCollage.agda, strict cylinder | Agda | survives | none |
| RelCollage.agda, "lax form over the Gray cylinder" remarks | Agda comments | the lax form is now suspect (it would make the collage the Gray pushout) | left as remarks; superseded by this table |

**What replaces the lost uses.** No use found needs the general (non-groupoid) total-space formula or DESC₁ for all maps: every concrete construction downstream uses set or groupoid fibres or cocartesian maps. The general statement that would restore them, which cylinder (cartesian, pseudo-in-the-fibre comparisons) makes straightening of all maps and descent hold together for all fibres, is the lead question of the rewritten `conjectures/answered/lax-straightening-all-functors-2026-12-22.md` (§11.5 (d)).

## 12. DJ_L above the strict height, under the new CF-L (in-house sketch, 2026-12-22)

Goal (ledger S58): prove DJ-cocart_L, DJ-sec_L and DJ-uni_L for every C and a : C with CF-L read as §11.3 (CF-1, CF-hom, CF-wh), without citing Gepner–Heine Thm 4.5.6. The strict-height proofs (§3.2, §5, §11.1) are the base case. The argument is an induction on the dimension of the cells involved. It uses one structural fact: **the hom objects of a lax slice are slices or coslices of hom objects, alternating with dimension.**

**Variance of CF-hom.** By Gepner–Heine 2607.18418 Thm 1.7.1 (3), stated for cartesian fibrations, a cartesian fibration has cartesian 1-lifts, and its hom maps are *cocartesian* fibrations, functorially in pre- and post-composition. Dually, a cocartesian fibration has cocartesian 1-lifts and cartesian hom maps, and those have cocartesian hom maps, and so on. So the variance alternates with each level: cocartesian at odd levels, cartesian at even levels. (This fixes the reading of §11.3's "variance Def. 3.2.3 assigns at each level".)

**Lemma A (homs of a lax slice).** For (c, φ), (c′, φ′) in a ↓ C, the comma's universal property (chapter 6) gives
  Hom_{a↓C}((c, φ), (c′, φ′)) ≃ Hom_C(c, c′) ×_{Hom_C(a, c′)} (Hom_C(a, c′) / φ′),
the pullback along φ^* = (– ∘ φ) of the projection from the *slice* over φ′ (cells θ : kφ ⇒ φ′ point *into* φ′). One level up, the hom of the slice X / b (X = Hom_C(a, c′), b = φ′) between (x, t) and (x′, t′) is the pullback of a *coslice* t ↓ Hom(x, b) → Hom(x, b) along (t′ ∘ –). The direction flips at each level by Steiner's sign rule for the Gray cylinder through which the lax comma is computed: ∂^α(x ⊗ e) = ∂^α x ⊗ e + x ⊗ ∂^{(−1)^{|x|} α} e. For an n-cell x of the base, the comparison cell x ⊗ e runs from the 0-end to the 1-end when n is even, and from the 1-end to the 0-end when n is odd. So at level n the hom of a ↓ C is (a pullback of) a slice for odd n and a coslice for even n.

**Lemma B (pullback).** (Co)cartesian fibrations in the CF-L sense are stable under pullback, at every level. Lifts pull back, and the hom maps of a pullback are pullbacks of hom maps, so this follows by induction on the level, from the 1-level statement (the marked comma and cotensor are limits and commute with pullback).

**Claim(n).** For every C and a : C, the projection a ↓ C → C satisfies the cocartesian conditions through level n, and the projection C / a → C satisfies the cartesian conditions through level n.

*Induction.* At level 1, the cocartesian lifts are the identity-filler cells (k, refl). Their universal property against pseudo squares is the strict-height computation of §3.2, which is representable and uses only the comma's universal property, so it holds at every height. Dually for C / a. For level n + 1: by Lemma A, the hom maps of a ↓ C are pullbacks of the projections X / b → X, with X a hom object. By Claim(n) applied to X, and Lemma B, they are cartesian through level n. That is exactly what CF-hom asks of a cocartesian fibration at level n + 1 (the variance alternates the same way: odd levels are cocartesian, even levels cartesian, as in Lemma A). Dually for C / a, whose hom maps are pullbacks of coslice projections b ↓ X → X. CF-wh: pre- and post-composition act on these hom maps by maps of slices over maps of bases. They preserve the identity-filler lifts, which by Claim(n) are the distinguished cells, so they are maps of (co)cartesian fibrations.

Since CF-L is a tower with one clause per level, Claim(n) for all n gives **DJ-cocart_L: π_a is a CF-L fibration** at every height. The characterisation of the distinguished cells, those whose filler at each level is invertible, comes out of the induction. It is DJ-cocart_L^d. DJ-cocart_L^♮ adds pseudo-ness, by the definition of the marked image.

**DJ-sec_L and DJ-uni_L.** Let p : E → C be CF-L and e : E over a.
- *Existence (DJ-sec_L).* As in §5, h : a ↓ C → E is defined by applying ℓ^♮ to the radial family (the contraction of a ↓ C onto (a, 1), which is pseudo, with identity fillers, hence in the marked image), and evaluating at the end. This construction does not depend on the height.
- *h is strongly cocartesian.* h must send distinguished cells of every level to distinguished cells. Level 1 is Theorem 5.1 in its general form (§11.1, "local ⟺ cartesian filler"). For level n + 1, the map h induces on homs is, by Lemma A, a map of fibrations from a pullback of a slice projection to p's hom map. It sends the identity-filler lifts to lifts, because h is built from ℓ^♮ and CF-wh makes whiskering preserve distinguished cells. So by Claim(n) it preserves the distinguished cells at level n + 1.
- *Uniqueness (DJ-uni_L).* Two strongly cocartesian h, h′ that agree at ι are compared along the radial cocartesian arrows by the (FF) lemma (§11.1, which survives above the strict height by review P1). At level n + 1 the comparison is unique because the hom-level fibrations are (co)cartesian with distinguished lifts preserved by both h and h′ (induction).

**What is not yet checked (owner: this thread).**
1. Lemma A at level ≥ 3: the identification of hom objects of the lax comma, computed through the Gray cylinder, with iterated slices. Steiner's sign rule gives the alternation of directions. That the hom object of the comma is *exactly* the pullback of the slice, rather than a Gray-twisted variant, needs the kernel's hom objects of commas (`limits-metatheory.md` §5.4) written out at level 3. This is the step most likely to hide a Gray-versus-cartesian issue like §11.4's.
2. That Gepner–Heine's level-n variance and Steiner's level-n sign agree at every n. Both alternate, and they agree at levels 1 and 2, so they agree everywhere *if* each alternates strictly. Gepner–Heine's alternation is from their Thm 1.7.1 (3), read from the paper's introduction; their Def. 3.2.3 itself was not available to check.
3. Lemma B in the kernel's terms (it is standard semantically).

Items 1 and 3 can be advanced with the checker's Steiner-complex tooling: compute the hom of 0 ↓ D³ and 0 ↓ D⁴ directly and compare with the iterated slice. Item 2 needs the text of 2607.18418 §3.2.

## 13. After the lax-straightening response (2026-12-22)

The response and its verification are in `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`. It answers the prompt as it stood before PR 1165. Summary of what it settles:
- **Refuted:** every class of maps from the cocartesian functors up to the lax morphisms (preserving distinguished cells of degree ≥ 2), by the 5-versus-4 count over D² with constant fibres. This also refutes the rewritten prompt's expected answer (cartesian, lax morphisms). Also refuted: Gray cells on the total side (over a point), and descent with Gray comparisons on one unmarked edge. The latter is the Gray square again.
- **Correction to earlier notes:** the D² example "all functors are too many" (§9.6 and the old prompt) is false at full height in the lax orientation. There h₀'s coherence at α is the non-invertible modification A₀ ≤ A₁, giving 2 = 2. In the oplax orientation it holds (1 versus 2) (independent review R1).
- **Answered (S59(a)(B), (B′)):** cells between cocartesian maps in the lax order are the right morphism objects of the left-enriched functor category, with the mixed test at *every* distinguished cell. That is not the 1-arrow test, which is too weak once fibres have dimension ≥ 3. The proof is direct, not by duality, which is consistent with (B′).
- **Surviving candidate:** cartesian cells and *all* functors, the direct generalisation of HHLN Thm E. It passes every example (5 = 5, and §§3–4 vanish), and it is true on one unmarked edge. It is now the lead question of the rewritten outbox prompt, together with the total-space question and partially lax descent for higher cocartesian cells.
- **Spec (done 2026-12-22):** (A) §9.2's component rule now applies at every level of the CF-hom tower, which yields the all-degree test (sketch). (C) Desc^μ's comparisons are Gray, so DESC₁ stays restricted to cocartesian θ at partially lax μ. The cartesian-comparison relaxation is the outbox question. DESC_{≥2} at partially lax μ has no source yet.
- **Agda (standard 9):** the §6 counterexample (the 1-arrow test admits two transformations with different images, the all-degree test one) is `Descent/MixedTestAllDegrees` (pending honesty review).

### 12.1 The three open steps of §12 (2026-12-22)

All three now have sources. What is left in house is one strict computation in kernel terms.

1. **Lemma A (homs of a lax slice).** a ↓ C is the pullback {a} ×_C [I, C] of the oriented arrow object. Its homs follow from the hom formula for oriented arrow objects (Gepner–Heine, *Fibrations*, Cor. 2.3.24). That formula is also formula (3) of the verified and independently checked Response 2 of `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`. For vertical arrows a, b, the hom is (M₀₀ ×_N M₁₁) ×_{M₀₁ ×_N M₀₁} V_I(M₀₁ → N), with the square d : va → bu. The connecting-arrow factor is again an arrow object of a hom. The direction of its square, va → bu with the source composite through the source arrow, is what flips the slice into a coslice at the next level. So Lemma A holds at every level, at citation level. *In house:* the kernel computes Hom_{[I,C]}(f, g) from the limit rules (A2, A3; `limits-metatheory.md` §5.4). A k-cell of that hom is a map Σ(Dᵏ) ⊠ I → C with fixed ends, and the needed fact is the identification of the hom of Σ(Dᵏ) ⊠ I from (0,0) to (1,1) as the Gray cylinder of Dᵏ in the flipped order. That is a Steiner computation. For k = 0 it is `Descent/GraySquare` (the hom is the walking arrow). *At the level of generators it holds for every A in place of Dᵏ (2026-12-22).* With Steiner's rule ∂^α(x ⊗ y) = ∂^α x ⊗ y + x ⊗ ∂^{(−1)^{|x|} α} y and the suspension basis σx (|σx| = |x| + 1, ∂^α σx = σ ∂^α x for |x| ≥ 1, endpoints 0, 1 for |x| = 0), the generators of Σ(A) ⊠ I between (0,0) and (1,1) are σx ⊗ 0, σx ⊗ 1 and σx ⊗ e. Their boundaries match those of x ⊗ 0, x ⊗ 1 and x ⊗ e in A ⊠ I, except that every e-boundary is reversed: the suspension raises |x| by one and so flips the sign (−1)^{|x|}. So the hom is A ⊠ I with its two ends exchanged. That exchange is the slice-to-coslice flip of Lemma A, at every level. For example, ∂^−(σx ⊗ e) contains σx ⊗ 0, while ∂^−(x ⊗ e) contains x ⊗ 1. *From generators to cells (short proof, 2026-12-22).* The proof rests on one cited fact: for a Steiner complex with loop-free basis, νK is the free ω-category (polygraph) on its atoms ⟨x⟩. A functor νK → C is the same as an assignment of a cell of C to each atom, compatible with the boundaries that Steiner's formulas give (Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), Thm 6.1, presentation on atoms; stated for *strongly* loop-free bases, which ν's monoidality needs, Ara–Maltsiniotis arXiv:1607.00668). Σ(A), I and Σ(A) ⊠ I are Steiner complexes with loop-free bases whenever A is one, since the class is closed under suspension and Gray tensor. Then:
(i) A k-cell of Hom_{[I,C]}(f, g) is a functor Σ(Dᵏ) ⊠ I → C whose restrictions to the vertices of Σ(Dᵏ) are f and g. By the suspension–hom adjunction, cells of Hom_X(x, y) are cells of X with fixed 0-boundary.
(ii) By freeness, such a functor is an assignment on the atoms. The atoms on Σ(Dᵏ) ⊗ {0} and Σ(Dᵏ) ⊗ {1} give k-cells u of Hom(a, a′) and v of Hom(b, b′). The atoms σx ⊗ e give, by the boundary computation above, an assignment on the atoms x ⊗ e of Dᵏ ⊠ I with its ends exchanged, into Hom_C(a, b′), with the end composites g ∘ u and v ∘ f.
(iii) By freeness of Dᵏ ⊠ I, that assignment is a functor Dᵏ ⊠ I → Hom_C(a, b′) with those ends. The correspondence is natural in maps of globular sums (not only globes, review), so by Yoneda over Θ it is an isomorphism of hom ω-categories Hom_{[I,C]}(f, g) ≅ Hom(a, a′) ×_{Hom(a, b′)} [I, Hom(a, b′)]^{rev} ×_{Hom(a, b′)} Hom(b, b′). Pulling back along {a} → C gives Lemma A, with the flip at each level.
This is the strict case (kernel ω-categories). In Cat_ω it is Gepner–Heine Cor. 2.3.24. *Status: short proof modulo the cited freeness theorem; independent check requested.*
2. **Variance match.** Gepner–Heine, *Fibrations*, Thm 1.7.1 (3): the hom maps of a cocartesian fibration are cartesian fibrations, functorially. Response 2 §1: "for a cocartesian fibration the variance alternates, starting cocartesian". Its proof of the vertical arrow lemma (§2) is exactly the alternation induction of §12, run through formula (3). The independent review checked degree one and followed the induction. So the parity of CF-hom and the parity of Lemma A agree at every level, at citation level.
3. **Pullback stability.** Response 1 §1 lifts the base cell upstairs and pairs it with the cell downstairs, and the hom pullback pasted with the change of base gives the universal property, repeated in homs. Gepner–Heine *Fibrations* Remark 3.2.7 gives the same (corrected 2026-12-22: §3.3 is "Locality principles", not limit closure; the lax-straightening Response 2 has the same miscitation). In kernel terms it is the statement that the marked comma and cotensor commute with pullback, which holds because both are limits.

**Status of DJ_L at full height:** proved at the level of a sketch with cited lemmas (§12 together with 1–3 above). The Steiner computation in 1 is now done for every k (short proof above, modulo Steiner's freeness theorem). The whole argument (§12, §12.1) is awaiting an independent check.

### 12.2 Independent review (2026-12-22, `archive/reviews/dj-full-height-2026-12-22.md`)

**Verdict.** DJ-cocart_L holds at full height at sketch level. **DJ-sec_L and DJ-uni_L do not yet.**
- *Lemma A (a), confirmed.* Every e-boundary flips, including the vertex case (σx ⊗ e runs vf ⇒ gu). The end exchange is bookkeeping: the hom is Hom(b, b′) × [I, Hom(a, b′)] × Hom(a, a′), and the alternation comes from which end is fixed, as on Gepner–Heine Cor. 2.3.24's oplax line. Citation fixed (Steiner Thm 6.1, strongly loop-free); naturality is over globular sums.
- *Induction (b), closes, with two additions.* Level 1 follows directly from Lemma A, and C/a is the total dual (C/a)° ≅ a ↓ C°. CF-wh: pre-whiskering a cartesian 2-cell gives as filler the interchange of κ and θ₀. That is an identity *only because interchange inside one object is strict* (two-tier L), so the induction hypothesis must include "distinguished ⟺ invertible filler". **F2b:** CF-hom's Hom_E(x, y) for T-points must be the *fibred* hom T ×_{E×E} [I, E], not the hom of Fun^lax(T, E), whose interchange is Gray and breaks CF-wh. *Spec to fix (owner: this thread).*
- *DJ-sec_L, DJ-uni_L (c), gap F1.* §12's h applies ℓ^♮ to the radial family, but that family is not pseudo (§11.1; `Descent/DJCocartFamilies`), and φ is not a point of the marked comma. h needs a lift of lax families into the distinguished arrow object B_d. Two routes: Gepner–Heine Cor. 4.3.15 (r restricted to B_d is an equivalence), or an in-house lemma "CF-1 + CF-hom ⇒ r|_{B_d} is an equivalence". After that, strongness and uniqueness are redone on B_d level by level (c_l(h(b) χ_x) = c_k, cancellation, reflection along χ_x, FF with prescribed image). *Open, owner: this thread.*
- *Citations (d).* Thm 1.7.1 (3) and Cor. 2.3.24 are fine. Def. 3.2.3 is in the paper (the coop dual), which closes item 2. §3.3 → Remark 3.2.7 (fixed above).

**Status:** DJ-cocart_L at full height: sketch, independently checked. DJ-sec_L and DJ-uni_L at full height: by citation (Gepner–Heine Cor. 4.3.15, Thm 4.5.6), with the in-house proof open at F1.

### 12.3 Toward F1: lifting lax families into B_d (in-house attempt, 2026-12-22)

*Claim.* If p : E → X satisfies CF-1 and CF-hom, then r restricted to the distinguished arrow object, r_d : B_d → p ↓ X, is an equivalence. This is Gepner–Heine Cor. 4.3.15 in kernel form. With it, §12's h is defined by applying r_d⁻¹ to the radial family (which is lax, so it lies in p ↓ X but not in the marked comma).

*Plan: induction on the dimension of cells of the parameter T.* Let (e, γ) : T → p ↓ X, with e : T → E and γ a lax family of arrows of X out of pe.
- Objects of T: CF-1 gives the cocartesian lift of γ_t at e_t, unique up to a contractible choice.
- A 1-cell τ : t → t′ of T: γ's naturality cell is a 2-cell γ_{t′} ∘ pe(τ) ⇒ x(τ) ∘ γ_t of X. It must be lifted to a 2-cell between the corresponding composites in E, with prescribed target. That is a cartesian lift in the hom fibration Hom_E(e_t, ℓ_{t′}) → Hom_X(pe_t, x_{t′}), which CF-hom provides. The lifted cell is distinguished by construction.
- An n-cell of T: the same at level n, using CF-hom's level-n lifts (alternating variance), with prescribed boundary from the (n−1)-step.
- Coherence (composition and whiskering of the lifted cells): uniqueness of distinguished lifts at each level, together with CF-wh. This is where review (b)'s addition is used: "distinguished ⟺ invertible filler", and strict interchange inside one object.

*Gaps.* (1) That the lifts at successive levels assemble into a functor T → B_d, and not just a family of cells. This needs the contractibility of the space of lifts at every level, which is the kernel's uniqueness clause for each level's adjunction. (2) Essential surjectivity and full faithfulness of r_d, which follow from the same uniqueness. Both are standard in Gepner–Heine's proof, but not yet written in kernel terms. *Status: superseded by §12.4.* DJ-sec_L and DJ-uni_L at full height stay by citation (Cor. 4.3.15, Thm 4.5.6) until this is written and checked.

### 12.4 F1 in house: r_d is an equivalence, by coinduction on homs (sketch, 2026-12-22)

*2026-12-23: this argument is not a kernel derivation, because it would need a cyclic certificate for `inv`. `dj-from-transport.md` derives DJ_L at every level from (tr-lift) instead [argued, unchecked].*

§12.3's plan lifts cells one dimension at a time and then has to assemble them (its gap (1)). The argument below avoids the assembly. It shows r_d is an equivalence using the coinductive definition of equivalence (chapter 7, the `uni` pattern): r_d is essentially surjective on objects, and on every hom object it is again an r_d, of a hom fibration, one level down.

**Setting.** p : E → X satisfies CF-1, CF-hom and CF-wh. B_d ⊂ [⟦D¹⟧, E] is the sub-object whose objects are the cocartesian arrows and whose (n+1)-cells are those with distinguished filler at every level. CF-wh makes B_d closed under composition and whiskering. r_d : B_d → p ↓ X sends γ̃ : e → ℓ to (e, pγ̃). p ↓ X is the lax comma: a morphism (e, γ) → (e′, γ′) is (u : e → e′, v : x → x′, σ : v γ ⇒ γ′ · pu), with σ in Hom_X(pe, x′).

**Lemma P (pointwise CF-1).** For a cocartesian γ̃ : e → ℓ over γ : pe → x, and any ℓ′ over x′, precomposition gives an equivalence of hom objects Hom_E(ℓ, ℓ′) ≃ Hom_E(e, ℓ′) ×_{Hom_X(pe, x′)} Hom_X(x, x′).
*Proof.* Apply the hom equivalence of ℓ^♮ ⊣ r^♮ at generalised elements T, with source (e, γ) and target r(1_{ℓ′}) = (ℓ′, 1_{x′}). A map (e, γ) → (ℓ′, 1) in (p ↓ X)^♮ is (k, v) together with an invertible cell pk ≅ vγ, i.e. a T-point of the right side. A map γ̃ → 1_{ℓ′} in [⟦D¹⟧, E]^♮ is (k, w) together with an invertible cell k ≅ wγ̃, i.e. a T-point of Hom_E(ℓ, ℓ′) (k is determined up to a contractible choice). Since T is arbitrary, Yoneda gives the equivalence of hom objects. ∎

**Lemma H (homs of B_d).** For γ̃ : e → ℓ and γ̃′ : e′ → ℓ′ in B_d, write q := p_{e, ℓ′} : Hom_E(e, ℓ′) → Hom_X(pe, x′). By CF-hom, q is a cartesian fibration satisfying CF-hom and CF-wh one level down, with the next variance. Then:
- Hom_{B_d}(γ̃, γ̃′) ≃ Σ_{u : e → e′, v : x → x′} {distinguished τ in Hom_E(e, ℓ′) with target γ̃′ u and source over v γ}.
- Hom_{p↓X}(rγ̃, rγ̃′) ≃ Σ_{u, v} {σ : v γ ⇒ γ′ · pu}.
- On homs, r_d is Σ_{u, v} of the fibre of r_d(q) : B_d(q) → X ↓ q over the fixed endpoint γ̃′ u.

*Proof.* A morphism of [⟦D¹⟧, E] is (u, w : ℓ → ℓ′, τ : w γ̃ ⇒ γ̃′ u). By Lemma P, w is the same as a pair (w γ̃, v) with p(w γ̃) = v γ. So the data is (u, v, an object of Hom_E(e, ℓ′) over v γ, and τ from it to γ̃′ u). B_d asks τ to be distinguished in q, which by CF-hom's definition of distinguished at the next level is the recursive clause. Its image under p is σ := pτ. ∎

**Theorem (F1).** r_d is an equivalence.
*Proof, coinductively.*
- *Objects.* Given (e, γ), CF-1 gives the cocartesian lift γ̃ = ℓ^♮(e, γ) with r γ̃ ≅ (e, γ) (invertible unit). So r_d is essentially surjective.
- *Homs.* By Lemma H, r_d on Hom(γ̃, γ̃′) is a Σ of fibres of r_d(q) over fixed endpoints. q satisfies the same hypotheses, with the variance flipped, and r_d(q) is an equivalence by the coinductive hypothesis. Fibres of an equivalence over a fixed endpoint, and Σ over a common base, are equivalences.
- By the coinductive definition of equivalence (chapter 7), r_d is an equivalence. ∎ (sketch)

*Where laxness goes.* A lax family's naturality cell σ is an *object* of the hom-level comma X ↓ q. So it is lifted by CF-1 of q, not by anything at the top level. This is why CF-1 for the marked comma alone suffices once CF-hom is imposed at every level. It also explains why the earlier rule (CF-1 at the top level only, with a lax ℓ) forced fibres of dimension ≤ 2 (§11.2).

*Role of the round-2 tests.* They are not needed for this argument. Response 2's arrow test identifies the cocartesian, as opposed to distinguished, families inside B_d: those whose filler is invertible on vertices and mixed cells. That is the step that turns DJ-cocart_L^d into DJ-cocart_L^♮ (§12).

*Checks still owed.*
- (i) Orientation: the lax comma's σ : vγ ⇒ γ′ · pu has its fixed end at the target. This matches q being cartesian. The opposite orientation (the oplax comma) has no lifts, consistent with R1's calibration. This should be checked against the spec's convention for p ↓ X.
- (ii) Lemma P uses the hom equivalence of ℓ^♮ ⊣ r^♮ at all generalised elements T. That is what an adjunction of ω-categories provides, but it is worth writing out once in kernel terms.
- (iii) Lemma H's last step identifies the recursive "distinguished" clause with B_d(q). That is CF-hom's definition, provided q's distinguished cells are taken in q's fibred homs (review F2b).

**Consequences.** DJ-sec_L and DJ-uni_L at full height now have in-house sketches. The section h of §12 is r_d⁻¹ applied to the radial family. Strongness and uniqueness follow from r_d being an equivalence over p ↓ X: maps into B_d over p ↓ X are unique up to contractible choice. The citations to Cor. 4.3.15 and Thm 4.5.6 become cross-checks. *Status: sketch, independent check pending. Owner: this thread (S58).*

### 12.5 After the independent check (`archive/reviews/dj-coinduction-collage-2026-12-22.md`)

All three owed checks pass. (i) τ has its target fixed, which matches q being cartesian, and the dual step fixes the source. (ii) Lemma P: the unit is invertible and ε^♮ is `inv`, so the hom-wise adjunction is an equivalence, which is what the proof uses. [⟦D¹⟧, E]^♮ is the cartesian Fun(⟦D¹⟧, E). (iii) holds with the fibred reading. Two corrections apply to the text above:
- **(A2)** Replace "a Σ of fibres over fixed endpoints" by a base change: Hom_{B_d}(γ̃, γ̃′) ≃ (Hom_X(x, x′) × Hom_E(e, e′)) ×_{Hom_X(pe, x′) × Hom_E(e, ℓ′)} B_d(q), and r_d on homs is the base change of r_d(q) along that map. A base change of an equivalence is an equivalence.
- **(A3)** The coinduction therefore runs over the class of *base changes of r_d's* of fibrations satisfying CF-1, CF-hom and CF-wh. That class is closed under taking homs, by Lemma H in base-change form. The coinductive definition of equivalence applies to the class.

Lemma P's converse (B4), that the hom formula implies CF-1, also belongs here. §15 step 4 uses it: an arrow γ̃ whose precomposition gives the equivalence of Lemma P is a value of ℓ^♮ (Yoneda on the hom equivalence). *Status: sketch, checked.*

## 14. After round 2 of the lax-straightening answer (2026-12-22)

The response, which answers the rewritten prompt, and its verification are in `conjectures/answered/lax-straightening-all-functors-2026-12-22.md` (round 2). Consequences:
- **G restored for all fibres, with the cartesian lax colimit.** The total space of the glued fibration over ⟦Γ⟧ is the cartesian-enriched lax colimit, built from collages (A × I) ⊔ B (Loubaton Ex. 4.2.3.12). The "groupoid fibres only" restriction of §11.4 and §11.6 applies to the Gray lax colimit only. The in-house G₁-tot sketch (`universe-free-principles.md` §3.3) still covers only groupoid fibres. An in-house proof for the cartesian collage is the open part of F10g (owner: this thread).
- **Varying oriented bases fail.** Relative G₁-tot and G⁺'s total-space formula need groupoid base pieces, even for point fibres (free directed triangle). §11.6's row "relative G₁, G⁺: survives for groupoid C_v" is corrected to "for groupoid B_e". Lists over a directed B lose their derivation (spec §9.4 note), and the conclusion is expected by another route (F10g).
- **DESC_{k+1} for cocartesian θ at partially lax μ holds at every k** (Q3), with whole comparisons invertible along every unmarked positive-dimensional variable. This was unsourced for k ≥ 1 and is now sourced.
- **No all-map DESC at partially lax μ:** Gray comparisons fail (Gray square), and so do cartesian ones (triangle, Q1(b)). *Corrected by the round-2 check (R2):* a mixed form holds for all maps, with comparisons being arrows of L(γ(x), U), i.e. maps (γ(x) ⊗ D¹) ×_{γ(x)} E_x → h*E′_y. It is a sketch combining Response 1 (1)–(2) at K = 1, the representing property, L(A, O(I, U)) ≃ O(I, L(A, U)) and Fib Cor. 2.3.24. The check also says the restriction clause must require cocartesian components, not just invertible comparisons (R1, now in the spec). Ledger S59.
- **F11c (G_k):** settled. It holds on cocartesian maps and their cells at every height, and it fails on all maps.
- **§9.7 Kan extensions:** the pointwise formula with the product marking holds for every index.
- **Straightening with all functors (Q1(a)):** holds with Loubaton's enhanced Gray product, and fails with the plain one (14 versus 10). The kernel has no enhanced product. Nothing in the spec states all-map straightening, so nothing breaks.
- **DJ lift F1 (§12.3).** Response 2's arrow test and product test (§2) are exactly the detection lemmas that §12.3's coherence step needs: invertibility of cells of L(A, Z) and factorisation through ×, both detected on vertices and mixed cells. The lift itself is again cited to Gepner–Heine Cor. 4.3.15 there, so the in-house F1 remains open. §12.3 can now use the two tests as lemmas (at citation level).
- **Agda (standard 9):** the triangle defect for cartesian descent comparisons (Q1(b)) is finite and locally posetal. It is encoded in `Descent/TriangleDescent` (honesty review passed, merged).

## 15. F10g in house: the cartesian collage, and lists over a directed base (sketch, 2026-12-22)

The old §3.3 sketch (`universe-free-principles.md`) computes the homs of the collage through left fibrations (step 3). That only works when the homs are groupoids. The argument below replaces left fibrations by cocartesian fibrations and DJ_L. It uses descent only where it is now sourced:
- (D-all) DESC at μ = all, for all maps (DESC-univ, §9.6);
- (D-cc) DESC_{k+1} for cocartesian maps at a lax marking, at every k (round 2 of the lax-straightening answer, Q3);
- DESC₀ (gluing) at any marking.

**Theorem (G₁-tot, cartesian).** For f : A → B, the glued fibration glue(A, B, f) → ⟦D¹⟧ has total space Coll(f) := (A × ⟦D¹⟧) ⊔_{A × {1}} B.

*Step 1 (a candidate for each representable).* Fix a : A. Build a cocartesian fibration P_a → Coll(f) by DESC₀ over the pushout (μ = all). Over B, take fa ↓ B. Over A × ⟦D¹⟧, take the fibration glued from E₀ = a ↓ A over A × {0} and E₁ = f^*(fa ↓ B) over A × {1}, with transport f_* : (a′, φ) ↦ (a′, f φ). f_* preserves the identity-filler lifts, so it is a cocartesian functor. That is what lets the glued fibration over A ⊠ ⟦D¹⟧ descend to A × ⟦D¹⟧, which is the localisation of A ⊠ ⟦D¹⟧ at its mixed cells (C1′, `no-go-reexamined.md` §1): the mixed cells' transports are exactly f_*'s action on cocartesian lifts. The two pieces agree over A × {1} by construction.

*Step 2 (P_a is free on id_a).* For a cocartesian Q → Coll(f), (D-all) says *cocartesian* maps P_a → Q over Coll(f) are compatible pairs (all-map DJ is false, already over the walking arrow: oriented-descent answer, analysis §1) of maps over the pieces. Over A × ⟦D¹⟧, (D-cc) splits a map into maps over the two ends with an invertible comparison. By DJ_L (Yoneda: cocartesian maps out of a ↓ A are Q_{(a,0)}), the end over 0 is a point of Q_{(a,0)}. The end over 1 and the B-piece are then forced: the comparison is invertible, and DJ_L over B gives cocartesian maps out of fa ↓ B as Q_{fa}. So Map_cocart(P_a, Q) ≃ Q_{(a,0)}, naturally, and P_a ≃ (a,0) ↓ Coll(f) by DJ_L's uniqueness.

*Step 3 (homs).* The fibres of P_a give Hom((a,0), (a′,0)) = A(a, a′) and Hom((a,0), (a′,1)) = Hom((a,0), fa′) = B(fa, fa′). Similarly Hom((a,0), b) = B(fa, b). For b : B, the same construction gives P_b, glued from b ↓ B and, over A × ⟦D¹⟧, the fibration (∅, f^*(b ↓ B)). So Hom(b, b′) = B(b, b′) and Hom(b, (a,0)) = ∅. These are the collage homs, with no groupoid hypothesis.

*Step 4 (conclusion).* With these homs, Coll(f) → ⟦D¹⟧ satisfies CF-1: the lift at (a,0) is (a,0) → fa, and its universal property is the hom formula. It satisfies CF-hom: the hom maps are the fibre projections of P_a, which are cocartesian fibrations, so their homs alternate by §12's Lemma A. Its fibres are A and B and its transport is f. Uniqueness of gluing (DESC₀ together with invertible DESC₁) gives Coll(f) ≃ glue(A, B, f). ∎ (sketch)

*Dependencies.* DJ_L at full height: DJ-cocart_L is sketched in house (§12). DJ-sec_L and DJ-uni_L have an in-house sketch via F1 (§12.4). The descent of P_a's A × ⟦D¹⟧-piece along the localisation A ⊠ ⟦D¹⟧ → A × ⟦D¹⟧ is a lemma to write out: a glued fibration over A ⊠ ⟦D¹⟧ descends iff its transport is cocartesian. Its "if" direction is the only one used.

**Lists over a directed B.** L_B is the one-vertex object with a B-labelled loop: x together with ΣB glued at both ends, where ΣB is the pushout of two points along B ⊠ ∂⟦D¹⟧ → B ⊠ ⟦D¹⟧. Put M := Hom(x, x).
- By DESC₀ over these pushouts, a cocartesian fibration over L_B with fibre N at x is the same as a fibration over B ⊠ ⟦D¹⟧ glued, at the lax marking, from B × N and B × N along a transport B × N → B × N over B, i.e. a functor B × N → N. Only objects are involved, so DESC₀ suffices. The product here is cartesian, since a map over B out of B × N is a functor B × N → N.
- x ↓ L_B is the free cocartesian fibration on a point of its fibre over x (DJ_L). By the step-2 argument with (D-all) and (D-cc), it corresponds to the *initial* (N, n₀ : ⊤ → N, act : B × N → N).
- So M is the initial algebra of X ↦ ⊤ ⊔ B × X, which is ∐ₙ Bⁿ with cartesian powers (R-A⁺ and INIT). This holds for every B, directed or not. It replaces the G⁺ route, which needed B to be a groupoid.

*Status:* sketch, with the same dependencies as above. Owner: this thread (F10g).

### 15.1 After the independent check (`archive/reviews/dj-coinduction-collage-2026-12-22.md`)

The sketch holds, with four corrections:
- **(B1)** (D-all) gives maps of the total spaces over Coll(f). That such a map is cocartesian iff its restrictions to the pieces are is a separate lemma. It follows from the description of cocartesian arrows of a pushout fibration: every arrow of Coll(f) factors through a piece. Step 2 needs only maps into a cocartesian Q, so the lemma is used only to identify the free object among cocartesian fibrations.
- **(B2)** Apply (D-cc) after pulling back along π : A ⊠ ⟦D¹⟧ → A × ⟦D¹⟧. π* is fully faithful on fibrations by Lemma L below.
- **(B3)** Step 4: over ⟦D¹⟧, CF-hom is trivial, since the base homs are discrete. Lemma A is not needed.
- **(B4)** "Hom formula ⇒ CF-1" is the converse of Lemma P (§12.5).

### 15.2 Lemma L: descent along A ⊠ ⟦D¹⟧ → A × ⟦D¹⟧ (sketch, 2026-12-22)

**Lemma L.** Let E → A ⊠ ⟦D¹⟧ be glued (DESC₀ at the lax marking) from E₀, E₁ over A with transport t : E₀ → E₁ over A. If t is a cocartesian functor, then E ≃ π*F for some F → A × ⟦D¹⟧. Moreover π* is fully faithful on cocartesian fibrations.

*Proof.*
1. (Presentation.) Write W := [⟦D¹⟧, A] for the arrows of A, and m : W ⊠ D² → A ⊠ ⟦D¹⟧ for the family of mixed cells (u ⊗ 0→1). By C1′ (`no-go-reexamined.md` §1), maps A × ⟦D¹⟧ → X are the maps A ⊠ ⟦D¹⟧ → X that invert m. So A × ⟦D¹⟧ is the pseudo pushout (μ = all) of A ⊠ ⟦D¹⟧ ← W ⊠ D² → W ⊠ D²_inv, where D²_inv := colim^{μ′} of the point over D², with μ′ marking the 2-cell. The two sides represent the same functor, so this is Yoneda.
2. (The cell piece.) E|_{W ⊠ D²} has transport along the 2-cell equal to the mixed cell's transport. That is the comparison t ∘ E₀(u) ⇒ E₁(u) ∘ t, and it is invertible exactly because t preserves cocartesian lifts. So DESC₀ at μ′ glues a fibration G over W ⊠ D²_inv whose restriction to W ⊠ D² is E|_{W ⊠ D²} (R_{μ′}(glue) ≅ e).
3. (Gluing.) DESC₀ at μ = all, over the pushout of step 1, glues E and G to F → A × ⟦D¹⟧. Its restriction to A ⊠ ⟦D¹⟧ is π*F ≃ E.
4. (Fully faithful.) Maps π*F → π*F′ over A ⊠ ⟦D¹⟧ are, by DESC₁ at μ = all over the same pushout, compatible maps over the pieces. On the cell piece W ⊠ D²_inv, such a map is determined by its restriction to W ⊠ D², by DESC₁ at μ′. That case is cocartesian when the map is, and invertible comparisons are automatic along a marked cell. So maps over A × ⟦D¹⟧ and maps over A ⊠ ⟦D¹⟧ agree. ∎ (sketch)

*Uses:* DESC₀ and DESC₁ at μ = all and at the marking μ′ of the 2-cell (both sourced), and C1′ (proved for the inductive Cat_ω, ch. 8). This closes the descent lemma owed in §15's dependencies. *Status: sketch; independent check pending.*

### 15.3 After the check of Lemma L (`archive/reviews/dj-lemma-L-2026-12-22.md`)

Lemma L holds at sketch level for cocartesian maps, which is all §15 uses. Corrections:
- **(L1)** A mixed cell is the 2-cell of a Gray square, so the family to localise is W ⊠ (I ⊠ I) at the square's cell (or W ⊠ D², with D² as the collapse). C1′ inverts mixed cells of every dimension. The W-family covers them: an n-cell α of A gives an (n−1)-cell of W by the collapse D^{n−1} ⊠ D¹ → Dⁿ, and its mixed cell with the D¹ coordinate maps to α ⊗ e. Inverting only at arrows would not be enough. Writing out "the two sides represent the same functor" is still owed.
- **(L2)** The transport along the W-family is invertible iff t preserves distinguished cells at *every* level, not only cocartesian 1-arrows. DESC₀ at μ′ needs the whole comparison invertible, including its mixed cells with the directed piece W. So the hypothesis is "t is a cocartesian functor with the all-degree test" (§9.2), which holds in §15 (f_* preserves everything strictly).
- **(L3)** Step 4 uses DESC₁ at μ′ with unmarked edges, so it covers only cocartesian maps. The lemma now reads: **π\* is fully faithful on cocartesian maps.** For all maps it is false. Take A = I, F = F′ = (I × D¹) × D², and the map (s, x) ↦ (s, φ(s)), where φ : I ⊠ I → D² sends the two paths to f and g and the cell to α. It is a map over I ⊠ D¹ that is not pulled back from I × D¹. This is the Gray square again. §15 step 2 maps only into a cocartesian Q, but along arbitrary maps, so (B2) must apply (D-cc) to the cocartesian *free* map only. The free map is cocartesian by (B1).

*Status:* sketch, checked, with L1's Yoneda step owed. Agda (standard 9): the L3 counterexample is a finite instance of `Descent/GraySquare`'s shape, and checking it there is a next step.

## 16. S59 in house: all-map descent in mixed form, derived from DESC-univ (sketch, 2026-12-22)

**Theorem (DESC-mix).** Let μ be any marking of a finite Γ, γ a diagram, S = colim^μ_Γ γ, and E, E′ → S cocartesian fibrations. Maps E → E′ over S, at every level of cells, correspond to the following data:
- for each vertex x, a map θ_x : E_x → E′_x over γ(x);
- for each unmarked positive-dimensional variable h : x → y of dimension k, a map θ_h : E|_{C_h} → E′ over S that restricts to the θ's on the boundary. Here C_h := γ(x) ⊗ ⟦Dᵏ⟧ → S is h's Gray cylinder, and E|_{C_h} := C_h ×_S E;
- for each marked variable, the same with the pseudo cylinder, γ(x) × ⟦Dᵏ⟧ localised at the marked cell.
For an edge, E|_{C_h} → C_h is the cocartesian fibration glued from E_x and E_y, so θ_h is the checker's "arrow of L(γ(x), U)": a map (γ(x) ⊗ D¹) ×_{γ(x)} E_x → h*E′_y, read through the collage.

*Proof.*
1. (Cylinder presentation.) S is the pseudo colimit (μ = all) of the vertices γ(x) and the cylinders C_h, glued along their boundary inclusions. This is how Desc^μ is computed (from the Gray cylinder Γ ⊗ D¹, §9.2). Its pieces are exactly these cylinders.
2. (DESC-univ.) Base change along the cocartesian E → S preserves that pseudo colimit. So E ≃ colim(E_x, E|_{C_h}), glued along the restrictions to the boundaries.
3. (Universal property.) Maps E → E′ over S out of this pseudo colimit are compatible families of maps out of the pieces, over S: the θ_x and the θ_h. The same holds for higher cells, since cells out of a pseudo colimit are compatible families of cells (the colimit's representing property at every level). ∎ (sketch)

*Consistency with the counterexamples.*
- The Gray square (1_I over D¹): θ_h is a map out of E|_{C_h} = I ⊗ I-shaped data. The universal Gray cocone is *not* such a map, because it is a map of descent data whose comparison is a cell, not a map out of the cylinder pullback. So it is excluded, as the checker says.
- The triangle (Q1(b)): the checker counts 8 = 8 maps on both sides.
- When θ is cocartesian, θ_h is determined by θ_x and θ_y together with an invertible comparison (DJ_L over the cylinder, as in §15 step 2). That recovers DESC_{k+1} for cocartesian θ, so this is the general form (standard 4) and the restriction clause is a special case.

*Owed.* (i) Step 1 for Γ with cells of dimension ≥ 2: the cylinders are γ(x) ⊗ ⟦Dᵏ⟧ glued along γ(x) ⊗ ∂⟦Dᵏ⟧, by induction on the skeleton. (ii) A finite check that the kernel's representing property of colim^μ γ is the pseudo pushout of step 1, rather than only equivalent to it in models. (iii) Agda (standard 9): the triangle with mixed comparisons (8 = 8) is a finite, locally posetal instance that could be encoded next to `Descent/TriangleDescent`. *Status: sketch; owner this thread (S59).*

### 16.1 After the independent check (`archive/reviews/dj-mixed-descent-2026-12-22.md`): restated

**(M1)** Steps 2–3 prove less than the theorem claims. They show that maps over S are compatible families of maps over the cylinder pieces, i.e. θ_h : E|_{C_h} → E′ over S. Identifying θ_h with a map (γ(x) ⊗ D¹) ×_{γ(x)} E_x → h*E′_y needs two more things:
- (a) a mixed relative G₁-tot, E|_{C_h} ≃ ((γ(x) ⊗ D¹) ×_{γ(x)} E_x) ⊔_{E_x} h*E_y;
- (b) a freeness step.

Together these are the one-edge problem itself. Round 2 obtained it from straightening (Response 1 (1)–(2)). So the theorem is restated:
- **DESC-mix (derived, sketch):** maps over S correspond to the vertex maps θ_x together with, for each unmarked h, a map θ_h over S out of the restriction E|_{C_h}, compatible on boundaries.
- **Pullback-cylinder form (cited):** θ_h is the same as a map (γ(x) ⊗ D¹) ×_{γ(x)} E_x → h*E′_y with the given ends (round-2 check R2, at citation level). An in-house proof of (a) and (b) is open. It is the "mixed" analogue of §15 with Gray A ⊠ ⟦D¹⟧ in place of A × ⟦D¹⟧, and §15's argument is the template.

**(M2)** For k ≥ 2 the pieces are not γ(x) ⊗ ⟦Dᵏ⟧. They are γ(x) ⊗ (1 ⋆ D^{k−1}), glued along γ(x) ⊗ D^{k−1} via γ(h) (Loubaton Ex. 4.2.3.12). γ(x) ⊗ ⟦Dᵏ⟧ is right only when γ(h) is an identity. Step 1 is corrected accordingly.

**(M3)** The Gray square is excluded by the fibre direction. With a point piece, the pullback cylinder is D¹ × E_x, the cartesian cylinder, and not the Gray E_x ⊠ D¹.

**(M4)** "Recovers DESC_{k+1} for cocartesian θ" uses (D-cc), so it is circular until (a) and (b) are proved. Withdrawn as a derivation. It remains true as a consistency check, since both are sourced.

*Status:* DESC-mix in the cylinder-piece form is a sketch. The pullback-cylinder form is cited. (a) and (b) are open (owner: this thread, S59). Agda: the triangle instance is `Descent/TriangleMixed` (PR 1215, honesty review passed, merged).

### 16.2 Toward (a) and (b): G₁-tot over the Gray cylinder (in-house sketch, 2026-12-22)

Fix an unmarked edge h : x → y, with B := γ(x), t : E_x → γ(h)*E_y the transport over B, and C_h = (B ⊗ ⟦D¹⟧) ⊔_{B × {1}} γ(y).

**Claim (a′).** E|_{C_h} ≃ T := ((B ⊗ ⟦D¹⟧) ×_B E_x) ⊔_{E_x × {1}} E_y, glued along t, with E_y over γ(y).

**(b) follows from (a′).** A map T → E′ over S is, by the pushout's universal property, a map (B ⊗ ⟦D¹⟧) ×_B E_x → E′ together with a map E_y → E′ that agree along t on E_x × {1}. That is exactly the pullback-cylinder comparison θ_h with the given ends. The same holds for higher cells, at every level of the representing property. So the in-house content is (a′) alone.

**Proof plan for (a′), following §15.**
- *Step 1 (representables).* For e : E_x over b, glue P_e → C_h by DESC₀ at μ = all over C_h's pushout. Over B ⊗ ⟦D¹⟧ use the pullback (B ⊗ ⟦D¹⟧) ×_B (e ↓ E_x), whose 0-end and 1-end are both e ↓ E_x. Over γ(y) use t(e) ↓ E_y, glued along t. Unlike §15, nothing has to descend along A ⊠ ⟦D¹⟧ → A × ⟦D¹⟧: the piece is already the Gray cylinder, so Lemma L is not used.
- *Step 2 (freeness).* As in §15 step 2, with (B1)–(B2): cocartesian maps P_e → Q into a cocartesian Q are a point of Q over (b, 0). This uses (D-all) over C_h and (D-cc) over B ⊗ ⟦D¹⟧, applied to the free map only (L3).
- *Step 3 (homs).* Read off from the fibres of P_e:
  - Hom_T((e, 0), (e′, s)) = Hom_{B⊗D¹}((b, 0), (b′, s)) ×_{B(b, b′)} E_x(e, e′) for s = 0, 1, the hom of the pullback cylinder;
  - Hom_T((e, 0), z) = E_y(t e, z) ×_{γ(y)(γ(h)b, pz)} Hom_{C_h}((b, 0), pz) for z : E_y.

  These are the homs of T, computed by the pushout along E_x × {1}. This is the step where the Gray base enters. *It is owed:* the second formula needs the hom of a pushout of total spaces over the base pushout C_h, i.e. DESC-univ applied to C_h together with a fibrewise computation.
- *Step 4.* As in §15 step 4, with B3: T → C_h is cocartesian with fibres E_x and E_y and transport t. Uniqueness of gluing (DESC₀ and invertible DESC₁ at the lax marking, which is sourced, since an equivalence is cocartesian) gives E|_{C_h} ≃ T.

*Consistency:* with E_x = B (point fibres), T = B ⊗ ⟦D¹⟧ ⊔ γ(y) = C_h, which is right. With B a point, T = (E_x × ⟦D¹⟧) ⊔ E_y, the cartesian collage of §15, which is right too (M3: the Gray square is excluded).

*Status:* plan with steps 1, 2 and 4 at sketch level and step 3's pushout hom owed. Owner: this thread (S59).

**Correction and reduction (same day).**
- *Step 1 as written is inconsistent.* The 1-end of the B ⊗ ⟦D¹⟧ piece must be γ(h)*(t e ↓ E_y), not e ↓ E_x. The correct piece is glued by DESC₀ at the lax marking from e ↓ E_x and γ(h)*(t e ↓ E_y) along t_*. That is valid, but then P_e's homs are not "read off" in closed form, so step 3 does not follow.
- *Reduction.* DESC-univ at μ = all over C_h = (B ⊗ ⟦D¹⟧) ⊔_{B × {1}} γ(y) gives E|_{C_h} ≃ E|_{B⊗D¹} ⊔_{γ(h)*E_y} E_y. So (a′) is equivalent to the **relative G₁-tot over the Gray cylinder:** for t : E₀ → E₁ a cocartesian functor between cocartesian fibrations over B, the fibration glued over B ⊗ ⟦D¹⟧ has total space ((B ⊗ ⟦D¹⟧) ×_B E₀) ⊔_{E₀ × {1}} E₁. This is the corrected form of the relative G₁-tot that round 2 refuted with the *cartesian* base B × ⟦D¹⟧. Checks: point fibres (E₀ = E₁ = B) give B ⊗ ⟦D¹⟧; B a point gives §15's collage.
- *What remains.* An in-house proof of the relative Gray G₁-tot. The difficulty is the homs of a pushout along t, which need not be fully faithful. Two routes: (i) §15's representables with the lax-glued piece, plus a hom computation for the pushout; (ii) base change along E₁ → B, reducing to t = id with E₀ replaced by the graph of t. The published route is straightening (Gepner–Heine Col Thm 3.4.6, relative form; round-2 R2), so this is a redo of a published result (standard 7). *Status:* reduced; in-house proof open. Owner: this thread (S59).

**After the check (`reviews/dj-relative-gray-collage-2026-12-22.md`).**
- *Direction.* The relative Gray G₁-tot implies (a′), by DESC-univ over C_h and pasting pushouts. The converse is not automatic, because B ⊗ ⟦D¹⟧ → C_h is not mono. Only this direction is used, so read "equivalent" above as "(a′) follows from".
- *Truth (S1).* The relative Gray G₁-tot holds at citation level for *any* functor t over B, so the cocartesian hypothesis is dropped. The reviewer's Yoneda proof: by R2, maps E → Z are triples (κ₀, κ₁, an arrow κ₀ → κ₁ t in L(B, U)); by Response 1 (2), these are exactly the maps out of Z_cyl := (B ⊗ ⟦D¹⟧) ×_B E₀. It passes all the tests: point fibres, B = 1, t = id on I × X (the L3 setting) and the 0-section I → I × ⟦D¹⟧.
- *Gap in (b) (S2).* (a′) gives maps Z_cyl → E′|_{B⊗D¹} over B ⊗ ⟦D¹⟧, but R2's comparison is a map Z_cyl → h*E′_y over B. Identifying the two needs:
  - **Lemma (c).** Maps pr*E_x → F over B ⊗ ⟦D¹⟧ with 0-end r correspond to maps pr*E_x → pr*F₁ over B with 0-end v r.

  (c) is true by R2, and for B = 1 it is §15's collage property. It does not follow from (a′), which is about maps out, not maps in. *Proposed in-house route:* the D¹-direction family of a map pr*E_x → F is a lax family of arrows of F out of the 0-end. §12.4's equivalence r_d lifts it into B_d, and B_d's arrows factor through the cocartesian lifts to the 1-end, which gives the map into pr*F₁. Until (c) is written, DESC-mix is stated in cylinder-piece form, as in §16.1.
- *Routes (S3).*
  - (i) is viable. E₀ × {1} ↪ Z_cyl is a full cosieve, since nothing leaves the fibre over 1. So the pushout's homs are Hom_T(z, e₁) ≃ ∫^{e} Z_cyl(z, (e, 1)) × E₁(t e, e₁), a cartesian coend, which reduces to step 3's formula. **Owed: the cosieve-pushout hom lemma.** For a pushout T = Z ⊔_X Y along a full cosieve X ↪ Z: T(z, z′) = Z(z, z′), T(y, y′) = Y(y, y′), T(y, z) = ∅ and T(z, y) = ∫^{x} Z(z, x) × Y(fx, y). In house this needs Z → ⟦D¹⟧ read as a correspondence, i.e. gluing over ⟦D¹⟧ for *arbitrary* (not only cocartesian) maps to ⟦D¹⟧. That is beyond the current rules, so it is the crux of route (i).
  - (ii) is withdrawn: E₁ ⊗ ⟦D¹⟧ → B ⊗ ⟦D¹⟧ is not known to be a fibration.
  - A third route, via Lemma L, the cartesian collage over B × ⟦D¹⟧ and π*, would need π to be exponentiable, which is unlikely for a localisation.

*Status:* in-house open items for S59 are the cosieve-pushout hom lemma (route (i)) and Lemma (c), via §12.4. Both are published via straightening (round 2). Owner: this thread.

### 16.3 Lemma (c) in house (sketch, 2026-12-22)

Setting: F → B ⊗ ⟦D¹⟧ is cocartesian, with ends F₀ and F₁ over B and transport v : F₀ → F₁. Write pr*X := (B ⊗ ⟦D¹⟧) ×_B X.

**Step 1 (the transport functor τ : F → pr*F₁ over B ⊗ ⟦D¹⟧).**
- *On objects:* f over (b, s) goes to (b, s, τf), where τf is the cocartesian transport of f along u_b : (b, s) → (b, 1).
- *On arrows:* take k : f → f′ over β : (b, s) → (b′, s′). Compose it with f′ → τf′ to get an arrow over γ := u_{b′} ∘ β : (b, s) → (b′, 1). By Lemma P, an arrow τf → τf′ over δ : b → b′ is the same as an arrow f → τf′ over δ ∘ u_b. So γ must be moved to a path of the form δ ∘ u_b.
  - When γ is the upper path (u first), this is immediate.
  - When γ is the lower path (fibre direction first), the Gray square's cell c relates the two paths. If c points from the upper to the lower path, CF-hom's *cartesian* hom fibration Hom_F(f, τf′) → Hom((b, s), (b′, 1)) pulls k back along c, to an arrow over the upper path. That arrow then factors through f → τf by Lemma P.
  - If c points the other way, no such lift exists. So τ is defined exactly when the orientation of B ⊗ ⟦D¹⟧'s cell matches CF-hom's variance. That is the same matching that §12.4 (i) checked for the lax comma. *Owed:* confirm this for the Gray cylinder's cell.
- *Functoriality:* by uniqueness of cartesian lifts and of Lemma P factorisations, the same pattern as §12.4. CF-wh gives compatibility with whiskering.

**Step 2 (the correspondence).** φ ↦ τ ∘ φ sends maps pr*E_x → F over B ⊗ ⟦D¹⟧ with 0-end r to maps pr*E_x → pr*F₁ with 0-end v r. Inverse: by §12.4, a map into F over B ⊗ ⟦D¹⟧ is determined, up to a contractible choice, by its value at the 0-end together with the lax family of arrows to the 1-end. r_d : B_d → p ↓ X is an equivalence, so such a family is the same as its image under r, which is the data of τ ∘ φ.

*Checks owed:* (i) the orientation in step 1; (ii) that step 2's inverse lands over B ⊗ ⟦D¹⟧, not only over its 1-skeleton (the all-degree mixed test of §9.2 should give this). With (c), DESC-mix's pullback-cylinder form follows from (a′), and (a′) still needs the cosieve-pushout hom lemma (§16.2, route (i)). *Status:* sketch, checked (`archive/reviews/dj-lemma-c-2026-12-22.md`). Owner: this thread (S59).

**After the check.**
- **(i) Orientation is confirmed.** By the Leibniz rule (conventions §3), ∂⁻(β ⊗ i) = u_b ; (β ⊗ 1), the upper path, and ∂⁺ = (β ⊗ 0) ; u_{b′}. So c runs from the upper path to the lower one. The composite (f′ → τf′) ∘ k sits at c's target, and the cartesian hom fibration lifts with the target fixed, so the lift exists. **(C1)** At higher levels, ∂^±(α ⊗ i) contains α ⊗ ∂^{(−1)^n ±} i, so the side carrying the 0-end data flips with n, as CF-hom's variance does. This is the parity of Lemma A (§12.1: every e-boundary flips). So τ is defined on mixed cells of every dimension. Under the oplax cylinder it would not exist.
- **(ii) The inverse covers all of B ⊗ ⟦D¹⟧, given C2.** §12.4's lift gives a map out of E_x ⊗ ⟦D¹⟧, not out of pr*E_x. **Lemma (C2):** E_x ⊗ ⟦D¹⟧ → pr*E_x is the localisation at the mixed cells w ⊗ i with w vertical (over an identity of B). This is the product test (round 2, Response 2 §2) applied fibrewise. The lifted map sends those cells to distinguished cells over degenerate base cells, which are invertible, so it factors uniquely, since a localisation is an epimorphism. The localisation is surjective on objects, so the 1-end objects are covered too. The round trips follow from r_d's uniqueness. *Owed:* an in-house proof of C2, which reduces to C1′ (ch. 8) applied in each fibre, together with DESC-univ.

With (c), DESC-mix's pullback-cylinder form follows from (a′). The one remaining in-house item for S59 is the hom lemma for pushouts along a cosieve (§16.2 route (i)), plus C2.

### 16.4 Outbox (2026-12-22)

The two remaining lemmas stalled in house. The cosieve-pushout hom lemma seems to need gluing over ⟦D¹⟧ for arbitrary maps, which no current rule gives. Under standards 11–12 the whole question went out as one general prompt: `archive/conjectures/answered/oriented-descent-without-straightening-2026-12-22/prompt.md`. It asks whether all-map oriented descent is derivable from DESC, DJ and C1′ without straightening, or whether some model shows it is not. Its sub-steps are the cosieve-pushout lemma and C2. If an extra axiom is needed, a candidate is "every functor to ⟦D¹⟧ is exponentiable" (Ayala–Francis prove this for (∞,1)). The in-house attempt continues (owner: this thread).

### 16.5 C2 in house: reduction to globes (2026-12-22, while the prompt is out)

**C2.** For a cocartesian p : X → B, the comparison κ : X ⊗ ⟦D¹⟧ → pr*X = (B ⊗ ⟦D¹⟧) ×_B X is the localisation at the vertical mixed cells w ⊗ i, i.e. those with w over an identity of B.

*Why X ⊗ ⟦D¹⟧ itself is not the answer.* X ⊗ ⟦D¹⟧ → B ⊗ ⟦D¹⟧ has the right fibres (X_b at both ends), but it fails CF-1. For vertical w : x → x′, the cell w ⊗ i is a non-invertible 2-cell between the two arrows (x, 0) → (x′, 1) over u_b. Lemma P would make Hom((x, 0), (x′, 1)) over u_b equivalent to X_b(x, x′), and there those two arrows are equal. So u_x is not cocartesian. Inverting exactly these cells is what C2 asserts. pr*X is the glued fibration of (X, X, 1_X) over B ⊗ ⟦D¹⟧, so by uniqueness of gluing C2 is equivalent to:
- **(C2′)** the localisation X ⊗ ⟦D¹⟧[vertical⁻¹] is cocartesian over B ⊗ ⟦D¹⟧, with ends X and identity transport.

*Reduction to globes, for finite B.*
1. B is a finite pseudo colimit (μ = all) of its globes Dᵏ → B. Pullback of the cocartesian p along this presentation gives X ≃ colim X_σ, where X_σ := σ*X, by DESC-univ.
2. ⊗ ⟦D¹⟧ preserves pseudo colimits in the first variable, since it is a left adjoint (to the lax cotensor). So X ⊗ ⟦D¹⟧ ≃ colim (X_σ ⊗ ⟦D¹⟧). Likewise pr*X ≃ colim pr_σ* X_σ, by DESC-univ along pr*X → B ⊗ ⟦D¹⟧ applied to the presentation B ⊗ ⟦D¹⟧ ≃ colim (Dᵏ ⊗ ⟦D¹⟧).
3. Localisation commutes with these colimits, because a localisation is a pushout and pushouts commute with colimits. The vertical mixed cells of X are the images of those of the X_σ.
4. So C2 for B reduces to C2 for B = Dᵏ, for all k. For k = 0 it is C1′ (X × ⟦D¹⟧ is X ⊗ ⟦D¹⟧ at all mixed cells, all of which are vertical).

*Next case, k = 1.* By §15, X over ⟦D¹⟧ is the cartesian collage (X₀ × ⟦D¹⟧) ⊔ X₁ of t. Then X ⊗ ⟦D¹⟧ is ((X₀ × ⟦D¹⟧) ⊗ ⟦D¹⟧) ⊔ (X₁ ⊗ ⟦D¹⟧), and pr*X is ((X₀ × ⟦D¹⟧) ×_{D¹} (D¹ ⊗ D¹)) ⊔ (X₁ × ⟦D¹⟧). The claim becomes:
- (X₀ × ⟦D¹⟧) ⊗ ⟦D¹⟧ localised at the mixed cells of X₀ with the second ⟦D¹⟧ is X₀ × (⟦D¹⟧ ⊗ ⟦D¹⟧).

That is C1′ applied to (X₀ × ⟦D¹⟧) ⊗ ⟦D¹⟧. It needs the associativity of ⊗ against × (X₀ × D¹) ⊗ D¹ versus X₀ × (D¹ ⊗ D¹) after localisation, which is again of C1′ type. This looks provable; general k needs the same with Dᵏ in place of ⟦D¹⟧, by induction.

*Status:* C2 is reduced to globes (finite B) and proved for k = 0. The k ≥ 1 cases reduce to a "C1′ with a cartesian factor" statement, (A × K) ⊗ W localised at A-mixed cells ≃ A × (K ⊗ W). That is the next in-house target. Infinite B would need a large DESC-univ, which the kernel does not have. Owner: this thread (S59).

**After the check of §16.5 (`archive/reviews/dj-c2-globes-2026-12-22.md`).** The reduction holds, with three fixes.
- *Step 2 is correct.* pr*X → B ⊗ ⟦D¹⟧ is cocartesian (Gepner–Heine Rem. 3.2.7), and B ⊗ ⟦D¹⟧ ≃ colim (Dᵏ ⊗ ⟦D¹⟧). "Finite B" means a finite cellular colimit of globes.
- **(G1) Step 3 is corrected.** The vertical mixed cells of X are *not* only the images of those of the X_σ. A generator D² → B whose boundary goes to identities, or a relation, can make non-vertical cells vertical. The conclusion survives anyway. The colimit inverts the subset S ⊂ V of images and gives X ⊗ ⟦D¹⟧[S⁻¹] ≃ pr*X. Every cell of V is already invertible in pr*X, since it lies over a degenerate base cell of a pullback, so [V⁻¹] = [S⁻¹]. No freeness of B is needed.
- **(G2) The k = 1 lemma is published.** Loubaton arXiv:2406.05425 Prop. 3.1.3.2 gives (D♯ × C) ⊗ K♯ ≃ D♯ × (C ⊗ K♯) for every K. Take D = A, C = K♭ and K = [1]: the marked cells of A♯ × K♭ are exactly the (a, id). Round 2's Response 2 §2 uses the same fact. *In-house target:* derive it from C1′, since both sides are localisations of A ⊗ K ⊗ W at subsets of the mixed cells.
- **(G3) General k.** Over Dᵏ with k ≥ 2, the total space is the *cone* collage (X₀ × (1 ⋆ D^{k−1})) ⊔_{X₀ × D^{k−1}} X₁ (Loubaton Ex. 4.2.3.12), not (X₀ × Dᵏ) ⊔ X₁. With G2 for an arbitrary K, every k follows at once from K = 1 ⋆ D^{k−1}, with no induction. *Dependency:* the cartesian G-tot over Dᵏ, i.e. the cone collage, in house. §15 does only k = 1, and the higher case should go the same way, with representables glued over the cone.

*Status of C2:* reduced to (i) the cone-collage G-tot over Dᵏ and (ii) Loubaton Prop. 3.1.3.2. (ii) is published, and an in-house derivation from C1′ is the target. Owner: this thread (S59).

### 16.6 Loubaton Prop. 3.1.3.2 from C1′ (in-house sketch, 2026-12-22)

**Claim (P-cart).** For all A, K and W: (A × K) ⊗ W, localised at the A–W mixed cells (α ⊗ k) ⊗ ω, with α and ω of positive dimension and k an object of K, is A × (K ⊗ W).

*Proof.*
1. (Associativity.) A ⊗ K ⊗ W is associative up to equivalence (Gray).
2. (⊗ W preserves localisations.) X[S⁻¹] is a pushout of X along S ⊗ (D^n → D^n_inv), and ⊗ W preserves pushouts because it is a left adjoint. So X[S⁻¹] ⊗ W = (X ⊗ W)[(S ⊗ W)⁻¹], where S ⊗ W means the cells s ⊗ ω for s ∈ S and *every* cell ω of W. That these cells are inverted, and not just the s ⊗ w with w an object, is the statement that D^n_inv ⊗ W is a localisation of D^n ⊗ W. This is needed as a lemma (L-inv) and is again of C1′ type.
3. Apply step 2 with X = A ⊗ K and S = the A–K mixed cells. By C1′, (A × K) ⊗ W = (A ⊗ K ⊗ W)[I₁⁻¹], where I₁ = {(α ⊗ κ) ⊗ ω : α, κ of positive dimension, ω any cell}.
4. Then localise at I₂ = {(α ⊗ k) ⊗ ω : α, ω of positive dimension, k an object}. The cells I₁ ∪ I₂ are exactly the α ⊗ ζ with α of positive dimension and ζ = κ ⊗ ω a positive-dimensional generator of K ⊗ W. These are the generating mixed cells of A ⊗ (K ⊗ W).
5. By C1′ once more, (A ⊗ (K ⊗ W))[mixed⁻¹] = A × (K ⊗ W). C1′ states this for the generating mixed cells, which also gives the composites. ∎ (sketch)

*Owed:* (L-inv), the claim that D^n_inv ⊗ W is the localisation of D^n ⊗ W at the cells (the generator) ⊗ ω. It holds in Cat_ω (Loubaton's marked Gray tensor is defined so that it does), and an in-house route is C1′ applied to D^n_inv. The second remaining dependency of C2 is the cone-collage G-tot over Dᵏ (§16.5, G3).

### 16.7 Cone-collage G-tot over Dᵏ (plan)

Over Dᵏ = colim^lax_{D^{k−1}}(point → point) seen as a cone 1 ⋆ D^{k−1}: a cocartesian X → Dᵏ, with ends X₀ over the source and X₁ over the target, should have total space (X₀ × (1 ⋆ D^{k−1})) ⊔_{X₀ × D^{k−1}} X₁. *Route:* §15 with ⟦D¹⟧ replaced by the cone.
- Representables: for e : X₀, P_e is glued from e ↓ X₀ over the cone and t(e) ↓ X₁.
- Freeness: by DJ_L and (D-all), (D-cc).
- Homs: read off. The cone's homs from the apex are D^{k−1}, which gives Hom((e, apex), x₁) = D^{k−1} × X₁(te, x₁) on the cell part.

Lemma L's analogue, descent along the Gray cone to the cartesian cone, uses (P-cart) with K = 1 ⋆ D^{k−1}. *Status:* plan. Owner: this thread (S59).

**After the check of §16.6–16.7 (`archive/reviews/dj-pcart-cone-2026-12-22.md`).**
- **(H1) Step 4 holds once everything is reduced to globes.** Both sides of (P-cart) are separately cocontinuous: × by cartesian closedness, ⊗ as a left adjoint, and localisation as a pushout. So it suffices to take A, K and W to be globes, as Loubaton does. On Steiner atoms, the positive atoms of K ⊗ W are κ ⊗ ω with either κ positive (giving I₁) or κ an object and ω positive (giving I₂). So I₁ ∪ I₂ is exactly the mixed generators. The two localisations compose, since a pushout of pushouts is a pushout.
- **(H2) (L-inv) is true, and the in-house route is different from the one I proposed.** Transpose through the lax cotensor. (L-inv) then says: an n-cell of [W, Z] is invertible iff its values at the objects of W and all its mixed cells with positive cells of W are invertible. That is round 2's arrow test. The in-house proof goes by induction on n via Lemma A and the hom pullback (Gepner–Heine Fib Cor. 2.3.24). Equivalences are detected on the factors, and the connecting factor carries the mixed cell. "C1′ applied to D^n_inv" is withdrawn, since that is a different comparison. Sanity check: n = 1 gives D¹ ⊗ W[e ⊗ ω⁻¹] ≃ W.
- **(H3) §16.7's hom formula is corrected.** Hom((e, apex), x₁) is a comma, not a product: over δ its objects are arrows t(e, δ) → x₁, so it is D^{k−1} ×_{X₁} X₁/x₁ along δ ↦ t(e, δ). It is a product only when t(e, –) is constant. Example at k = 2: X₀ = 1, X₁ = {0 → 1}, t_f = 0, t_g = 1. The shape (X₀ × (1 ⋆ D^{k−1})) ⊔ X₁ is right, with the orientation of the join taken from Loubaton's 1 ⋆^co b.
- **(H4)** The Lemma L analogue, A ⊗ cone → A × cone, is C1′ with W the cone (C1′ holds for every W) plus §15.2's gluing. P-cart is not needed there. It is used only in C2's pr*X over Dᵏ (§16.5, G3).

*Status of C2:* in house, modulo (L-inv), whose route is now the arrow-test induction, and the cone-collage G-tot (§16.7, with H3's hom formula). Owner: this thread (S59).

### 16.8 (L-inv) in house: the arrow test by induction (sketch, 2026-12-22)

**Claim (arrow test).** An n-cell c : F ⇒ G of the lax functor object [W, Z] is invertible iff (i) each component c_w (w an object of W) is invertible in Z, and (ii) each mixed cell c ⊗ ω (ω a positive-dimensional generator of W) is invertible in Z. Transposed through ⊗ ⊣ [–, –], this is (L-inv) (§16.6, H2).

*Proof, by induction on n.*
1. (Hom pullback.) Hom_{[W, Z]}(F, G) is a limit of (a) the components Π_w Z(Fw, Gw) and (b) for each positive generator ω, a connecting factor whose objects are the lax naturality cells along ω, glued along boundaries. This is the hom formula for lax functor objects (Gepner–Heine Fib Cor. 2.3.24). In house it is the transpose of Lemma A (§12.1), since cells of [W, Z] are maps out of W ⊗ Dⁿ, and W ⊗ Dⁿ is built from W ⊗ D^{n−1} by the Steiner sign rule.
2. (Invertibility in a limit.) A cell of a limit of ω-categories is invertible iff its images in the factors are. Invertibility is coinductive, and a limit of coinductive witnesses is a witness.
3. c is invertible iff it is invertible as an (n−1)-cell of Hom_{[W, Z]}(F, G). By steps 1–2 that holds iff its images in (a) and (b) are invertible. The image in (a) is (c_w)_w. The image in the factor for ω is a cell of a hom of the same form, one dimension down, whose own components are the mixed cells c ⊗ ω. So the induction hypothesis applies. ∎ (sketch)

*Uses:* Lemma A (in house), and limits detecting invertibility (standard). *Owed:* writing out step 1's identification of the connecting factor in kernel terms. With this, (P-cart) and C2 are in house modulo the cone-collage G-tot (§16.7, H3). *Status:* sketch. Owner: this thread (S59).

**After the check of §16.8 (`archive/reviews/dj-arrow-test-2026-12-22.md`).** Correct at sketch level, with four fixes.
- **(J1)** The n-cells of [W, Z] are maps Dⁿ ⊗ W → Z, parameter first, since [W, –] is right adjoint to – ⊗ W. That is the transpose (L-inv) uses. Step 1's "W ⊗ Dⁿ" was the other cotensor.
- **(J2)** Step 1 is Lemma A itself, not its transpose. First reduce W to globes: [W, Z] ≃ lim [Dʲ, Z], homs of a limit are limits, and step 2 detects invertibility. Then Hom_{[Dʲ, Z]}(F, G) is the boundary data pulled back along the connecting factor [Dʲ, Hom_Z(Fs, Gt)]. For j = 1 this is Lemma A (Gepner–Heine Cor. 2.3.24's oplax line). For j ≥ 2, Lemma A's proof goes through unchanged, since ∂^α(σx ⊗ ω) ∋ σx ⊗ ∂^{(−1)^{|x|+1}α} ω flips the ω-boundaries for atoms of any dimension.
- **(J3)** Step 3 also needs this: the image c̃ in the ω-factor has top mixed cell c ⊗ ω, but the induction hypothesis also asks for its vertex components and its mixed cells with the generators of ∂ω to be invertible. These are whiskerings of c's components and of the c ⊗ ω′, so (i) and (ii) make them invertible.
- **(J4)** "c invertible iff invertible as an (n−1)-cell of Hom(F, G)" needs n ≥ 2, since a 1-cell is an object of the hom. The base case n = 1 is the square argument. With invertible sides, reduce to a filler with identity sides; the inverse equations are then those for the filler. It is computed directly on Lemma A's pullback.

*Status:* (L-inv) is in house modulo Lemma A for Dʲ, which has the same proof. C2 is in house modulo the cone-collage G-tot (§16.7, H3). Owner: this thread (S59).

### 16.9 Cone-collage G-tot over Dᵏ (in-house sketch, 2026-12-22)

Write Dᵏ ≃ (1 ⋆ D^{k−1}) ⊔_{D^{k−1}} 1, with the join oriented as Loubaton's 1 ⋆^co b. A cocartesian X → Dᵏ is given by X₀ over the source, X₁ over the target, and a family t : X₀ × D^{k−1} → X₁: the transports along the (k−1)-cells δ of the boundary, with the cells between them.

**Claim.** The total space of X is Cone(t) := (X₀ × (1 ⋆ D^{k−1})) ⊔_{X₀ × D^{k−1}} X₁, glued along t.

*Proof (as in §15, with the cone in place of ⟦D¹⟧).*
1. *Representables.* For e : X₀, glue P_e over Dᵏ by DESC₀ at μ = all over the pushout. Over 1 ⋆ D^{k−1} take (e ↓ X₀) × (1 ⋆ D^{k−1}). Over the target take the comma D^{k−1} ×_{X₁} X₁ ↓ –, along δ ↦ t(e, δ) (H3). Glue along t.
2. *Descent along the Gray cone.* The cartesian piece X₀ × (1 ⋆ D^{k−1}) is the localisation of X₀ ⊗ (1 ⋆ D^{k−1}) at mixed cells, by C1′ with W the cone (H4). Lemma L's argument (§15.2) then descends the piece, using the all-degree cocartesian hypothesis on t (L2).
3. *Freeness.* Maps P_e → Q into a cocartesian Q are points of Q over the apex. This uses DJ_L, (D-all) and (D-cc), with (D-cc) applied to the free map only (B1, L3).
4. *Homs.* Read off from P_e's fibres:
   - Hom((e, a), (e′, a′)) = X₀(e, e′) × (1 ⋆ D^{k−1})(a, a′);
   - Hom((e, apex), x₁) = D^{k−1} ×_{X₁} X₁/x₁, along δ ↦ t(e, δ) (H3);
   - Hom(x₁, (e, a)) = ∅.

   These are Cone(t)'s homs, computed by the pushout along the full cosieve X₀ × D^{k−1} ↪ X₀ × (1 ⋆ D^{k−1}).
5. *Conclusion.* As in §15 step 4 (with B3 and B4): Cone(t) → Dᵏ satisfies CF-1, and CF-hom holds by Lemma A over the cone's homs. Uniqueness of gluing gives X ≃ Cone(t). ∎ (sketch)

*Note.* Step 4's last sentence is the cosieve-pushout hom lemma (§16.2, route (i)), in the special case where the cosieve is a product X₀ × D^{k−1} and the pushout is along t. Here step 1 *defines* P_e by gluing, and step 3 makes it free, so the homs of Cone(t) are those of the free fibration. The identification "pushout = glued" goes through uniqueness of gluing, applied to the fibration whose homs step 4 lists, and not through a general hom formula for pushouts. The remaining question is whether the pushout Cone(t) *is* that fibration, which is DESC-univ at μ = all over the base pushout Dᵏ = (1 ⋆ D^{k−1}) ⊔ 1. DESC-univ gives the total space of the glued fibration as the pushout of its restrictions, and those restrictions are X₀ × (1 ⋆ D^{k−1}) (step 2) and X₁. So the cosieve lemma is **not needed** here. The same argument should give the cosieve lemma whenever Z → ⟦D¹⟧ is cocartesian, which suggests the general cosieve lemma is needed only for non-cocartesian Z.

*Self-check (same day): the note is probably circular.* The restriction of X to the piece 1 ⋆ D^{k−1} is *not* X₀ × (1 ⋆ D^{k−1}). Its fibre over the base D^{k−1} is X₁, not X₀, so it is itself a collage over the cone. DESC-univ then only moves the problem to that collage. It does not remove it. The same thing happened over B ⊗ ⟦D¹⟧ in §16.2. So step 4 still rests on the cosieve-pushout hom lemma, or on a separate G-tot over the cone (fibre X₀ at the apex, X₁ over the base, transport t). Treat the note as unproved.

*Status:* sketch, with step 4 depending on the cosieve lemma. Check requested. Owner: this thread (S59).

**After the check of §16.9 (`archive/reviews/dj-cone-collage-2026-12-22.md`).**
- *The self-check is confirmed.* By DESC-univ, X ≃ X|_{cone} ⊔_{D^{k−1} × X₁} X₁, and X|_{cone} is again a collage. The "cosieve lemma only for non-cocartesian Z" remark is withdrawn too: here Z = (B ⊗ ⟦D¹⟧) ×_B X₀, and B ⊗ ⟦D¹⟧ → ⟦D¹⟧ is not cocartesian. Lemma P fails at (b, 0) → (b, 1), since that hom contains both paths and the Gray cell.
- **(K1) Steps 1 and 4 are corrected.** P_e lives over Cone(t), with pieces X₀ × cone and X₁, not over Dᵏ. Its cone piece is not (e ↓ X₀) × cone: over (e′, a′) with a′ in the base, the fibre is H3's comma Hom((e, apex), t(e′, a′)). So glue the piece over X₀ ⊗ cone from e ↓ X₀ and the pulled-back comma along t_*, then descend by step 2. This is the same slip as §16.2's first step 1. Step 4's first bullet holds only off the base. The comma bullet and step 3 stand.
- **(K2) The cone G-tot is a special case of §16.2.** By the join formula 1 ⋆ b ≃ (b ⊗ ⟦D¹⟧) ⊔_{b × {0}} 1 (oriented as Loubaton's 1 ⋆^co b) and DESC-univ, it reduces to the relative Gray G₁-tot over B = D^{k−1}, with E₀ = B × X₀, E₁ = B × X₁ and transport (δ, e) ↦ (δ, t(e, δ)). That transport is not cocartesian, but S1 covers any t, so it holds at citation level.
- **(K3) One lemma closes everything.** With trivial ends, co-Yoneda collapses X₀, and the cosieve hom is the finite coend ∫^{δ′} (B ⊗ ⟦D¹⟧)((δ₀, 0), (δ′, 1)) × B(δ′, δ) × X₁(t(e₀, δ′), x₁) over a globe (Steiner). That makes a k = 2 script or Agda check possible, but it is still the cosieve lemma.

**Consolidated status of S59 (in house).** Everything now reduces to one statement, the **cosieve-pushout hom lemma for Z = (B ⊗ ⟦D¹⟧) ×_B E₀**, which gives both §16.2 (mixed descent) and §16.9 (the cone collage, hence C2 for k ≥ 2). That is sub-step 1 of the sent prompt. Everything else in the chain is checked at sketch level, modulo Lemma A for Dʲ (same proof). Owner: this thread.

### 16.10 After the oriented-descent answer (2026-12-22)

The answer and its verification are in `conjectures/answered/oriented-descent-without-straightening-2026-12-22/`.
- **DJ is for cocartesian maps only.** The prompt's all-map DJ is false over the walking arrow: there are 3 sections of I × I → I but only 2 objects in the fibre, and the all-map form even forces 1 ≃ I. The spec's DJ_L and the Agda (`CFMor.cocart`) already have the cocartesian form. §15 step 2 is corrected to cocartesian maps. The same reading applies in §16.2 step 2 and in the lists derivation, whose algebra maps are strong.
- **The cosieve-pushout hom lemma holds in the model**, for arbitrary f and arbitrary Z → ⟦D¹⟧, and so does exponentiability of maps to ⟦D¹⟧ (two-sided bar, no straightening). This is our §16.2 route (i) lemma.
- **The relative collage, maps into it, and C2 hold over B = ⟦D¹⟧** (collage for (∞,1)-fibres, C2 with no bound), with our orientation.
- **Decision.** All-map mixed descent is true in Cat_ω (by straightening, plus these straightening-free cases). No kernel rule or derived theorem uses it, so S59's mixed-descent part is closed with no follow-up prompt. §16 stays as partial in-house work.

**After the check of the verification (`archive/reviews/oriented-descent-response-2026-12-22.md`).** V1–V3 hold. Corrections:
- The two all-map phrasings in §15 step 2 and §16.2 step 2 now say *cocartesian* maps. The all-map wording of `universe-free-principles.md` G₁-tot step 2 is harmless, since it concerns left fibrations.
- **V4 (a) is softened.** "All-map mixed descent is true in Cat_ω" rests on the round-2 check R2, which is a sketch at citation level via straightening. It is *proved* (straightening-free) only over B = ⟦D¹⟧.
- **V4 (b), a missed consequence: G⁺ and relative G₁-tot widen to all B_e.** Round 2 refuted the *cartesian* relative formula (the triangle), and P2 refuted the Gray-in-fibre form. The *mixed* form ((B_e ⊗ ⟦D¹⟧) ×_{B_e} E₀) ⊔_{E₀} E₁ passes the triangle, is proved over B_e = ⟦D¹⟧ (walking-arrow file, (∞,1)-fibres), and holds for every B_e and every t at sketch/citation level (S1 of `reviews/dj-relative-gray-collage-2026-12-22.md`). So "relative G₁ and G⁺ need groupoid B_e" is replaced by "hold for all B_e in the mixed form". Spec §9 rows are updated, and so is `universe-free-principles.md`'s G⁺ paragraph.
- The cosieve lemma covers any full cosieve and any Z → I, so it supplies route (i)'s geometric half for every B (in the model). Exponentiability's currying step is the closedness of external bimodule products, and is read as a sketch.
- *Optional (standard 4):* the walking-arrow §§1–3 look valid for higher fibres too, with paths becoming arrows and §3's homotopy becoming a directed 2-cell. Recorded here, not pursued, since nothing uses it.
