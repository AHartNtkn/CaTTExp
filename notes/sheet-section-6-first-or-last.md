# Draft: section 6 of the kernel sheet with one rule, the first or the last structure

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet", from `rules-from-wanted-results.md` §§6–6.4 and `ad-hoc-primitives.md` §2.3. It would replace the binder ∀Δ.Φ. It goes into the spec after "Review the conservativity reduction proof" and "Prove SUB's binder laws" have read the design. **Unchecked.** Signatures, cones, sources over the apex, the core and the full image are on the sheet already (`spec/kernel-summary.md` §6), and the draft takes them from there. An earlier version, with two separate rules and no naturality clause, is in the history of this file. Below the line is the text, and after it what has to be checked.*

---

## 6. Objects with a universal property

### Signatures and structures

A **signature** Σ over Γ is a context that extends Γ by carriers X : ⋆ and entries
```
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel terms over the earlier entries, between multimaps as above
```
It is given with a direction, *first* or *last*. The Sᵢ and T are expressions in the carriers, and the direction says which are allowed:

| Direction | Sources | Targets |
|---|---|---|
| first | `lim` expressions | `lim` expressions |
| last | sources over the carrier: linear, or with inversions | objects over Γ |

- **`lim` expressions** are as on the sheet now: objects over Γ, carriers, ⊤, limits of `lim` expressions, and cotensors A\F, F/A, A\ᵐF by an object A over Γ.
- **Sources over the carrier** are as on the sheet now, "Cones": S(X) = μ(Y; Δ′), with every entry linear or an inversion. An entry into a groupoid K may come first, and then X ×_K A is a source.
- A signature with the direction *first* has a base model t, as on the sheet now. Carriers may lie over an object of Γ.
- There is no entry S ≡ T between objects.

A **structure** σ of Σ on A is a substitution σ : Σ[A/X]. A **morphism** h : σ → τ has a map h_X for each carrier, a cell
```
σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d
```
for each operation, and for each cell r a cell of type ≡ between σ_r and τ_r, moved along the earlier ones. T(h) and S(h) are the actions of the expressions on h. A cell of type ≡ between morphisms is a cell for each carrier, and one level up for each entry.

*Examples.* For z : ⊤ → X, s : X → X this says that h preserves z and s. For a : X → A, b : X → B it says σ_a ≡ h ; τ_a and σ_b ≡ h ; τ_b, a map of cones.

### The rule

```
(form)     Σ a signature with a direction             ⟹   U_Σ : ⋆ for each carrier,   υ : Σ[U_Σ]
(lift)     σ : Σ[A]                                   ⟹   [σ] : υ → σ   (first)        [σ] : σ → υ   (last),      a morphism
(unit)                                                ⟹   [υ] ≡ 1,  as morphisms
(nat)      Γ, Σ ⊢ c : (S₁, …, Sₙ ▸ T), or a cell between such terms,   h : σ → τ a morphism
                                                      ⟹   c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ],   and one level up for a cell
```
In (nat), S and T are expressions on which a morphism acts, and c is any term. It may contain opaque definitions, or pass through objects on which h does not act.

*Derived.*
- **Uniqueness.** Any two morphisms h, h′ : υ → σ (first), or σ → υ (last), are ≡. *Proof:* [–] is a term over the variable structure. For the direction *first*, (nat) gives [υ] ; h ≡ [σ], and [υ] ≡ 1. For *last*, h ; [υ] ≡ [σ].
- **Change of structure.** [σ] ; h ≡ [τ] for h : σ → τ (first), and h ; [τ] ≡ [σ] (last).
- **Terms over a variable structure.** For c : W → T over Γ, Σ with W over Γ and the direction *first*, Λc := c[υ] : W → T(U) satisfies Λc ; T([σ]) ≡ c[σ], and it is the only one. So U_Σ is the limit of the carriers of all structures.

**Notation.** For the direction *first*: μΣ := U_Σ is the initial model, η := υ, rec_σ := [σ]. For *last*: ∀Φ := U_Φ is the limit of the cone Φ, π := υ, and Λc := [c], with π ∘ Λc ≡ c.

### Instances
```
last                                                      first
A × B      ∀(a : W → A, b : W → B)                        U ⊗ V      μ(X, m : (U, V ▸ X))
f ×_C g    ∀(a, b, r : a ; f ≡ b ; g)                     A ⊔ B      μ(X, a : A → X, b : B → X)
f ↓ g      ∀(a, b, r : a ; f → b ; g)                     A ⊔_C B    μ(X, a, b, r : f ; a ≡ g ; b)
A\C, C/A   ∀(e : (A, W ▸ C)),  ∀(e : (W, A ▸ C))          ⟦Θ⟧        μ(X, Θ placed in the maps ⊤ → X)
A\ᵐC       ∀(e : A × W → C)                               ℕ          μ(X, z : ⊤ → X, s : X → X)
Core(Y)    ∀(e : |W| → Y)                                 |W|        μ(X, η : W → X, the grpd_1 datum of X)
```

### Cells

The rule speaks about maps. For directed cells between maps into a limit, and out of an initial model, either the present rule (higher) stays, or
```
(shape)    ϑ a Θ-diagram in the multimaps (A, –, B ▸ T)     ⟹  rec ϑ : (A, ⟦Θ⟧, B ▸ T),   (rec ϑ)|_Θ ≡ ϑ
           f : (A, ⟦Θ⟧, B ▸ T)                              ⟹  rec(f|_Θ) ≡ f
```
is added and (higher) is derived. `brep-without-higher-cells.md` §2 decides.

---

## Against the sheet as it is now

| | Binder ∀Δ.Φ | First or last structure |
|---|---|---|
| Object | a cone Φ inside a variable model of Δ | one signature with a direction |
| Clauses | form, leg, cone, intro, β, uniqueness | form, lift, unit, nat |
| Premises over a variable structure | intro, β, uniqueness | nat |
| ∀Δ.Φ with both parts | an instance | derived: T(μΔ) for T the limit of Φ (`signatures-reduced.md` §1) |
| Coinductive objects | no | if targets of a *last* signature may contain the carrier |

**Changes in other sections if it is adopted.** §1: the formers ∀, π, Λ, β, cone_h, u become U_Σ, υ, [σ], and the cells of (unit) and (nat). §10: the program that types a morphism serves both directions. Chapter 6 is the direction *last* and chapter 9 §9.3 the direction *first*. The derived cells (C1)–(C4) of chapter 9 are to be derived again from (unit) and (nat).

## To be checked

1. **(nat) for the direction *last*.** `theorem-r-proof.md` is written for *first*. If it fails, (nat) stays for *first*, uniqueness becomes a clause for *last*, and the rest is unchanged.
2. **The type of a morphism uses naturality.** At a limit in T, and at the boundary of a cell r, the ends are moved by the naturality along h of the terms in them.
   - No circle: these terms are over the entries before r. So (nat) is used for the part Σ′ of the signature before r, and the recursion is on the length of Σ. Hence no condition on these terms is needed. This differs from `rules-from-wanted-results.md` §6.4, which asks that they pass only through `lim` expressions.
   - *But* T(f) ; T(h) ≡ T(f ; h) needs that the cells of (nat) at f ; h are the composites of those at f and at h, in every dimension. (nat) does not say so. For *first* there is a second construction of these cells, from Λ and β at an adjoined entry s : W → S, for which it is proved (`brep-without-higher-cells.md` §6, `reviews/lemma-n-check-2026-12-23.md`). Is that construction joined to the cell of (nat)? If not, either (nat) needs a clause for composites, or the type of a morphism should use the constructed cells. For *last* the dual construction adjoins an entry T(X) → W′, which is allowed only when T(X) is linear.
   - With the condition of §6.4 the cells are given by recursion on the term, and the question does not come up. So that condition is the safe version.
3. **Coherence of uniqueness.** That the space of morphisms υ → σ is contractible, and not only connected: a loop of morphisms is a morphism to the structure of loops on [⟦Sⁿ⟧, A] (first), or from the structure on W ⊗ ⟦Sⁿ⟧ (last).
4. That [–] as an open term is a *morphism* over the variable structure, so that uniqueness gives a cell of morphisms: (nat) for the cells that make up [–].
5. Natural maps S(W) → S′(W) on the side of the apex, in the formula for morphisms of cones.
6. Whether targets of a *last* signature may contain the carrier: `wanted-results.md` should say whether coinductive objects are wanted.
