# Fib(X) without ρ and without the connection: α as a left adjoint of η

*2026-12-23, "Settle the kernel mark judgment", answering the Rocq port of D1 ("Move the formalization to Rocq"): ρ : 1 ⇒ η ∘ α in the sheet §7 uses the connection min : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧), and no term for min is known from the present rules once the shape-pair row is not derived. Argument level. **Corrected twice on 2026-12-23.** The first telescope (a, t, τ₁, τ₂) was not a property (reading by "Move the formalization to Rocq"). The second (u, i₁, i₂) was not one either, and its §3 failed (`reviews/fib-as-adjunction-check-2026-12-23.md`, F1–F3). **Third correction (03:05Z):** the repair "u pseudo" of PR 3224 was wrong. It excludes 1_X, whose unit has the directed filler φ as its naturality cell (the coordinator's counterexample). The review's form is right once j is read as what it says: Inv of a map of *objects*, so a bijection on W-points for every W, lax W-families included. My counterexample over ⊤ checked j only at W = ⊤. §0 gives the form, §1 the three tests, §2 the property, §3 redundancy. Older versions are in git history (PRs 3204, 3224).*

## 0. The form

```
Fib(X) :=  E : ⋆,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
           u : 1_{TE} ⇒ η ∘ α                  (a lax cell, a map T E ⊗ ⟦D¹⟧ → T E),
           v : u lies over X,
           j₀ : Inv(the comma component of u),
           j  : Inv(P_u)                       (Inv of a map of objects over T E × E)
```
- **The hom objects.** H := (α ∘ pr₁) ↓ pr₂, the lax comma over T E × E, whose W-points are (t : W → T E, e″ : W → E, a cell α t ⇒ e″ between maps W → E). H′ := (pr_E ∘ pr₁) ↓ pr₂ ×^≡_{(p pr_E pr₁) ↓ (p pr₂)} (cod pr₁) ↓ (p pr₂), with the pseudo pullback. Both are limits, like Fib(F, F′) of the sheet §7.
- **P_u : H → H′** over T E × E is v ↦ (v ∘ ℓ, p v, c), where ℓ := pr_E ▹ u is the E-component of u, a cell pr_E ⇒ α between maps T E → E, and c is built from the comma component of u. This is a term of (coh) and the comma structure. j₀ makes the comma component invertible, which P_u needs in order to land in the *pseudo* pullback.
- **j is one statement for every level.** At a W-point t : W → T E, P_u composes with the whiskered cell ℓ ▹ t. For W = ⟦D¹⟧ and t an arrow w of T E, that cell contains the naturality cell σ_w of u at w. So Inv(P_u) at W-points says that ℓ is cocartesian in W-families. That is what pins σ_w, and in every dimension, as the coordinator asked. No condition per level is added.
- **Derived** (review, "Repair"): the counit a, t, (tr-lift) (which is j), (tr-comp); for maps, Inv(c_h) with c_h := α′ · Th · u.
- **Open under every form:** a square term from its boundary (min, the fold), to exhibit u for T Y and the comma projections (review F3). For 1_X it is not needed: see §1.

## 1. The three tests

**(a) p = 1_X, with directed 2-cells in X.** T E = [⟦D¹⟧, X], α = cod, u at f : x₀ → x has E-component f, and at w = (a, b, φ) : f → f′ its naturality cell is φ.
- At W = ⊤, P_u(v) = (v ∘ f, v, c). The pullback over Hom_X(x₀, e″) identifies the first component with the composite of the second with f. So P_u is invertible.
- At W = ⟦D¹⟧, over w and an arrow g of X, a point of H is a square v from b to g. P_u(v) = (v ∘ (ℓ ▹ w), v, c), with ℓ ▹ w the square (f, f′, φ). The pullback again makes the first component the composite of the second with that square, so P_u is a bijection there too.
- Higher W go the same way. So 1_X satisfies the entries with u lax and its directed φ.
- This is the case that "u pseudo" wrongly excluded.

**(b) The γ over ⊤** (E := ΣM, p : E → ⊤, α := 1, u with component 1 and naturality cells γ_m).
- At W = ⊤, P_u is the identity. That was my mistake: I stopped there.
- At W = ⟦D¹⟧, over w = x and an arrow g, a point of H is a square (a, b, ψ : g ⊗ a ⇒ b ⊗ x), and P_u sends ψ to ψ ∘ (b ⊗ γ_x) = ψ ∘ z.
- At g = x and a = b = 1, both ψ = id and ψ = z are sent to z. So P_u is not injective on ⟦D¹⟧-points, and j fails.
- **Excluded**, as it must be. The canonical u (γ = id) gives P_u = 1.

**(c) F1's z over ΣM** (p = 1_X, u^γ with filler γ_f). Its comma component at x is γ_x = z, which is not invertible. So j₀ fails at W = ⊤. **Excluded.**

## 2. A property in every dimension

Fix (E, p). By j at W-points for each W, the pair (α ▹ t, ℓ ▹ t) represents, in W-families, the functor e″ ↦ H′ at (t, e″). So it is unique up to a contractible choice, for each W, naturally in W, because the hom objects are limits and their W-points are maps out of W. W ranges over the cells of T E: points (W = ⊤), arrows (W = ⟦D¹⟧) and their naturality cells σ, and so on (W = ⟦Dᵏ⟧). So (α, u) is determined on every cell of T E up to a contractible choice, and then on T E itself, which is the colimit of its cells. o and v are ≡-entries, and j₀ and j are Inv, so they are properties. ∎ (argument level, unread)

*Why a section L : T E → [⟦D¹⟧, E] with a left adjoint property does not do it.* In the lax cotensor the arrows between two arrows of E are lax squares. Over ⊤, the identity arrow 1_t does not represent Hom(t, ev₀ –): the fibre over a is a coslice of Hom(t, g₁), not ⊤. The lari form is an (∞,1) statement, and at ω its homs must be read through P_u's pseudo pullback, which is j.

## 3. Is anything redundant?

- **u**: P_u is built from ℓ = pr_E ▹ u and from u's comma component, so j cannot be stated without u. u is determined once it exists (§2), not given by the other entries.
- **j₀**: needed to type P_u into the pseudo pullback. Without it, F1's u^γ satisfies the rest.
- **v**: pins the X-component of u to ≡ 1.
- **u is lax, not pseudo**, by test (a).
- **a, t, i, i₁, i₂** are not entries: they are derived, or implied by j.
- **ℓ and c suffice; u is derived** (revised 03:08Z). The candidate of "Decide whether the kernel needs marks" is ℓ : pr → α lax, c : (ℓ ▹ p);|o| ≡ uni, and Inv(P) with W on the left. It passes the three tests of §1, and it is the form to keep. With the repaired (lift) for cells between structures (`cells-of-structures.md` §5, unread), u comes back in one step.
  - u is a cell 1 ⇒ η ∘ α between maps into the limit T E = E ×_X [⟦D¹⟧, X]. By (lift) at cells, it is given by a cell of structures, which has three parts.
  - *E-component:* ℓ : pr_E ⇒ α.
  - *[⟦D¹⟧, X]-component:* a cell from t ↦ f_t to t ↦ 1_{cod t}. For Φ = (a, b, r : a → b) a cell of structures is k_a, k_b and k_r : c_r · k_b → k_a · c′_r. Here k_a := ℓ ▹ p, moved by |o|; k_b := 1_cod, which is v; and k_r : f ; 1 → p ℓ ; 1 is the cell given by c, of type ≡, so invertible, which is j₀.
  - *The pullback condition:* the E-component over p agrees with the dom-component, by c again.
  
  This uses only the case of `cells-of-structures.md` §5 whose entries are operations and 1-cells, which needs no choice of boundaries. So nothing is lost by leaving u out once that repair is in. Putting u in the definition would make (DESC) return a connection only because the definition asks for one, which the coordinator rightly calls smuggling: 1_X could not be shown to be a fibration without a connection. If the repair is not adopted, u is not derivable from ℓ and c (a square cannot be built from its boundary), and the question reopens.

## 4. Open

| Item | Owner |
|---|---|
| A reading of §§1–2 | requested from the coordinator |
| The sheet §7 | "Make the kernel uniform in CaTT style", after that reading, with j stated explicitly as Inv of the map of objects H → H′ |
| Square terms from boundaries, for T Y and the comma projections | the owner of the shape-pair row |
| Soundness in Cat_ω | "Prove the whole kernel sound" |
