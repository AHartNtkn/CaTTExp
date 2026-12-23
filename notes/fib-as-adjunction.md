# Fib(X) without ρ and without the connection: α as a left adjoint of η

*2026-12-23, "Settle the kernel mark judgment", answering the Rocq port of D1 ("Move the formalization to Rocq"): ρ : 1 ⇒ η ∘ α in the sheet §7 uses the connection min : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧), and no term for min is known from the present rules once the shape-pair row is not derived. Argument level. **Corrected twice on 2026-12-23.** The first telescope (a, t, τ₁, τ₂) was not a property (reading by "Move the formalization to Rocq"). The second (u, i₁, i₂) was not one either, and its §3 failed (`reviews/fib-as-adjunction-check-2026-12-23.md`, F1–F3). §0 now gives the form of that review with one more repair (u pseudo), §1 checks that it is a property, and §2 checks that no entry is redundant. The old §§0–3 are in git history (PR 3204).*

## 0. The form

```
Fib(X) :=  E : ⋆,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
           u : T E × ⟦D¹⟧ → T E,  u₀ : u|₀ ≡ 1,  u₁ : u|₁ ≡ η ∘ α,     -- u a pseudo cell 1 ⇒ η ∘ α
           v : u lies over X,
           j₀ : Inv(the comma component of u),
           j  : Inv(P_u)
```
- **u is pseudo.** It is a map out of T E × ⟦D¹⟧, not T E ⊗ ⟦D¹⟧, so its naturality cells at the cells of T E are invertible ((C1′) relates the two forms). This is the repair added here (§1).
- **j₀.** u at t = (e, f : pe → x) is an arrow of T E to η α t, with components ℓ_t := pr_E u_t : e → α t, an X-arrow, which v makes ≡ 1, and a filler φ_t : f ⇒ p ℓ_t. j₀ makes φ_t invertible, so ℓ_t lies over f.
- **j** (N3 as an entry). P_u : Hom_E(α t, e″) → Hom_E(e, e″) ×^≡_{Hom_X(pe, pe″)} Hom_X(x, pe″), v ↦ (v ℓ_t, p v, c), with c built from φ_t. This is a map of hom objects over T E × E, and these are limits, as in Fib(F, F′) of the sheet §7. So ℓ_t is cocartesian over the pseudo pullback, at every level.
- **Derived** (review, "Repair"): the counit a, the inverse of ℓ at f = 1; t; (tr-lift), which is j; (tr-comp), by pasting. A map of fibrations has Inv(c_h) with c_h := α′ · Th · u.
- **No connection in the definition.** Exhibiting u for the examples (1_X, the free fibration T Y, the comma projections) still needs a square built from its boundary and filler (min, the fold I ⊗ I → [2]). That is the shape-pair row's question (review F3), and it is open under every form.

## 1. A property in every dimension: only with u pseudo

**With u lax (the review's form), it is not a property, already over X = ⊤.** Let M be the monoidal category of the review's F1: objects 1 and x with x ⊗ x = x, Hom(x, x) = {id, z} with z idempotent and z ⊗ – = z. Let γ be its monoidal endo-transformation of id_M, with γ_1 = id and γ_x = z. Take E := ΣM and p : E → ⊤. Then T E = E, η = 1, and the entries ask for α : E → E and u : 1 ⇒ α with ℓ invertible.
- *First element:* α := 1, u := the identity cell.
- *Second element:* α := 1, u with component 1 at the object and naturality cell γ_m : m ⇒ m at each 1-cell m of E. This is a lax transformation, since γ is natural and monoidal.
- *Both satisfy the entries.* v and j₀ are trivial over ⊤, and P_u is precomposition with the component 1, so it is the identity.
- *They are not joined.* An invertible modification between them needs an invertible θ ∈ Hom(1, 1) = {id} with θ ⊗ m ∘ γ_m = m ⊗ θ, which forces γ_x = id. But E → ⊤ is a fibration in exactly one way. So the entries with a lax u do not define a property.

*Where the review's argument stops.* Representability by j fixes (α t, ℓ_t) at each object t up to a contractible choice. It does not fix α on the arrows of T E. At w : t → t′, naturality of u is a cell σ_w : ℓ_{t′} ∘ w ⇒ α(w) ∘ ℓ_t, and by j the pairs (α(w), σ_w) form the coslice of Hom(e, α t′) under ℓ_{t′} w. That coslice is not contractible: it has an initial object (σ = 1), but also the other cells.

**With u pseudo it is a property.** σ_w is then invertible, and the pairs (α(w), σ_w) form {m′, an invertible cell ℓ_{t′} w ≅ m′}, which is contractible. At a k-cell of T E the data of α and u are again one cell of E and one invertible (k + 1)-cell. By j at that level (P_u is invertible as a map of hom objects, so in every dimension) the space of choices is again a singleton. By induction on dimension, the pair (α, u) is unique up to a contractible choice. o, u₀, u₁ and v are ≡-entries, and j₀ and j are Inv, so they are properties given the rest. ∎ (argument level)

*The true u is pseudo.* For a cocartesian fibration, α(w) is the map that cocartesianness induces, and α(w) ∘ ℓ_t ≅ ℓ_{t′} ∘ w is invertible. So the repair loses no fibration.

## 2. Is anything redundant?

- **u is needed even with P_u, and is not determined by j alone.** P_u is defined from ℓ_t = pr_E u_t and from φ_t, so j cannot be stated without u. What j gives is that u is determined once it exists (§1). The E-component ℓ and the filler φ are what P_u reads. The X-component is pinned by v. So u carries exactly what P_u needs, and nothing less would do: one could write ℓ and φ as separate entries, but together with v that is u.
- **j₀ is needed to type P_u.** The cell c in P_u's target is built from φ_t, and it lands in the *pseudo* pullback only if φ_t is invertible. Without j₀, F1's u^γ (`reviews/fib-as-adjunction-check-2026-12-23.md`) is a counterexample.
- **v** pins the X-component of u_t to ≡ 1. Without it, α t could lie over x only up to a non-identity endo-arrow.
- **u pseudo** is needed, by §1.
- **a, t, i, i₁, i₂** are not entries. They are derived, or implied by j.

## 3. Open

| Item | Owner |
|---|---|
| A reading of §§1–2, in particular the counterexample over ⊤ and the induction | requested from the coordinator |
| Put the form of §0, with u pseudo, on the sheet §7 | "Make the kernel uniform in CaTT style" (doing it, per the coordinator) |
| Square terms from boundaries (min, the fold), needed to exhibit u for 1_X and T Y | the owner of the shape-pair row |
| Soundness: in Cat_ω, cocartesian arrows over every t and their pseudo-functorial choice give exactly these data | "Prove the whole kernel sound" |
