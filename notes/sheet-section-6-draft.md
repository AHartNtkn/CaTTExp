# Draft: section 6 of the kernel sheet after the redesign

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". This is the text that will replace §6 of `spec/kernel-summary.md`. It goes in after the fibration types have left and the coherence rule over contexts with invertible cells is in (`ad-hoc-primitives.md` §4), and after the check of `brep-without-higher-cells.md`. Until then the spec is unchanged. t ≡ u, coh and Inv(t) are those of `invertible-cells-by-coherence.md` §2. Below the line is the draft, and after it a list of what it leaves out.*

---

## 6. Objects with a universal property

### Signatures

A **signature** Δ over Γ is a context that extends Γ by entries of these forms:
```
X : ⋆                                          a sort
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel terms over the earlier entries, between multimaps (S₁, …, Sₙ ▸ T)
```
where each Sᵢ and T is a **`lim` expression**: an object over Γ, a sort, ⊤, a limit ∀().Φ of `lim` expressions, or a cotensor A\F, F/A, A\ᵐF of a `lim` expression F by an object A over Γ. The arrows in a limit are terms over Δ. No sort occurs in any other way in Sᵢ or T, so every sort occurs covariantly.

A **model** of Δ on carriers A is a substitution σ : Δ[A/X]. A **model morphism** σ → τ has a map h_X for each sort, a cell σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d for each operation, and for each cell r a cell of type ≡ between σ_r and τ_r, moved along the earlier ones. Here T(h) is the action of the expression T on h.

*Abbreviations.*
- d invertible, for one input: the further entries s, s′ : T → S, l : s ; d ≡ 1, r : d ; s′ ≡ 1.
- A sort over B, with a base model t on B: p : X → B, and for each operation d a cell d ; T(p) ≡ S(p) ; t_d.
- Every k-cell of X is invertible: for the universal k-cell f : x → y over [⟦Dᵏ⟧, X], the entries c : x ≡ y and r : |c| ≡ f. For `trunc n` add the filler of §9.

### Cones

A **cone** Φ over Γ, Δ with apex W, a variable object, is a context with entries of these forms:
```
e : (A, W, B ▸ T)        e : A × W → T          T a `lim` expression over Δ,  A and B over Γ
r : u → v,   r : u ≡ v                          u and v parallel, built from the earlier entries by composition with terms over Γ, Δ on the
                                                side of the target, and by coherences
```
After an entry k : W → K, for K over Γ with its `grpd_1` datum and X → K over Γ, there may also be an entry e : X ×_K W → T. The case K = ⊤ is e : X × W → T.
The apex occurs nowhere else. Φ(W) is Φ at the apex W, which may be an object or a list of objects. For f : V → W and c : Φ(W), the cone c ∘ f : Φ(V) is c with f substituted.

### The rules

```
(form)     ∀Δ.Φ : ⋆
(leg)      σ : Δ[A]                                        ⟹  π_σ : Φ[A, σ](∀Δ.Φ)
(cone)     h : σ → τ a model morphism,  Φ = X_i            ⟹  h ∘ π_σ ≡ π_τ,  a cell of model morphisms
(intro)    Γ, Δ ⊢ c : Φ(W),  W over Γ                      ⟹  Λc : W → ∀Δ.Φ
(β)        σ : Δ[A]                                        ⟹  π_σ ∘ Λc ≡ c[σ]
(uniq)     f, g : W → ∀Δ.Φ,  Γ, Δ ⊢ θ : π ∘ f ≡ π ∘ g      ⟹  u(θ) : f ≡ g,   π ∘ u(θ) ≡ θ
```
π without an index is the leg at the variable model. A cell of type ≡ between two cones is a list of such cells, one for each entry, each moved along the earlier ones by a coherence.

**Free objects as inputs.** For a finite context Θ of points, arrows and cells of type ≡, ⟦Θ⟧ := μ(X, Θ placed in the maps ⊤ → X). A Θ-diagram in the multimaps (A, –, B ▸ T) has a multimap (A, B ▸ T) for each point of Θ and a cell for each cell of Θ.
```
(shape)    ϑ a Θ-diagram in the multimaps (A, –, B ▸ T)    ⟹  rec ϑ : (A, ⟦Θ⟧, B ▸ T),   (rec ϑ)|_Θ ≡ ϑ
(shape-η)  f : (A, ⟦Θ⟧, B ▸ T)                             ⟹  rec(f|_Θ) ≡ f
```

**Instances.** With Δ empty, ∀().Φ is a limit. With Φ = X, μΔ := ∀Δ.X is the initial model. Its operations are Λ of the operations of Δ, and rec_σ := π_σ.
```
A × B      ∀().(a : W → A, b : W → B)                     Hom_C(x, y)   ∀().(r : ! ; x → ! ; y)
f ×_C g    ∀().(a, b, r : a ; f ≡ b ; g)                  f ↓ g         ∀().(a, b, r : a ; f → b ; g)
A\C        ∀().(e : (A, W ▸ C))                           C/A           ∀().(e : (W, A ▸ C))
A\ᵐC       ∀().(e : A × W → C)                            U ⊗ V         μ(X, m : (U, V ▸ X))
A ⊔ B      μ(X, a : A → X, b : B → X)                     A ⊔_C B       μ(X, a, b, r : f ; a ≡ g ; b)
```

**Cells of every dimension (derived).** For parallel (k−1)-cells u, u′ of maps W → ∀Δ.Φ and a cell of cones θ : π ∘ u → π ∘ u′, or one of type ≡, there is v from u to u′ of the same kind with π ∘ v ≡ θ, unique up to ≡.

### FULL: the full sub-object on the points with given data

Γ ⊢ L : ⋆, and Π(x) is a finite list of telescopes Inv(c(x)) over Γ, x : ⊤ → L.
```
(FULL-form)   Full(L; x. Π) : ⋆,   ι : Full(L; x. Π) → L
(FULL-pr)     q : ⊤ → Full(L; x. Π)                        ⟹  pr(q) : Π(q ; ι)
(FULL-uni)    h : W → L,   Γ, w : ⊤ → W ⊢ π : Π(w ; h)     ⟹  ⟨h; π⟩ : W → Full(L; x. Π),   ε_h : ⟨h; π⟩ ; ι ≡ h
(FULL-lift)   u, u′ parallel k-cells of maps W → Full(L; x. Π),  k ≥ 0,  α : u ; ι → u′ ; ι,  or of type ≡
                                                           ⟹  ᾱ from u to u′ of the same kind,   ᾱ ; ι ≡ α
```

---

## What the draft leaves out, against the present §6

| Left out | Where it went |
|---|---|
| labels, their table, "only if its base part does" | types of entries |
| base parts d♭, d°, β♭, r°, and the base model as part of a signature | the abbreviation for a sort over B |
| the class `acc`, (PAR) | sources are `lim` or lists of them. No use was found for the rest |
| V_d(F), `linv_p` on sorts, `grpd_k` on operations | removed, no wanted result found (`why-primitive.md` §0) |
| the schema (LIFT) and its table | each former states its own rules. Only FULL keeps a lifting rule |
| (higher), the witnesses `lift` and `cmp` | derived, or in the type ≡ |
| filler tables and (FIL) | not used by limits. For descent data they move to §7 |
| (G-abs) | "Check the strict inner interchange proof": one operation, or nothing |

## Open before it goes in

1. The check of `brep-without-higher-cells.md` §§1–2, 4, 5.
2. "Moved along the earlier ones by a coherence": the exact term, and that a type-checker can compute it from the entry. It depends on the coherence rule in its final form.
3. The action T(h) of a `lim` expression on a map: at a limit whose arrows are terms over Δ it needs the cells of h, so T(h) is Λ of a cone built from them. The case of a limit with entries r : u → v is not written out.
4. Which derived rules quote the parts left out. A first count by name is in the spec's chapters 6 and 9, and it is done when the change is made.
5. One form for the sources of entries: e : S(W) → T with S(W) an initial model that is linear in W, and boundaries that may use maps S(W) → S′(W) natural in W (`brep-without-higher-cells.md` §1, `core-and-points-operations.md` §2C). It replaces the separate forms of e above when it is checked, and gives the core.
   The entry e : X ×_K W → T: which instances are wanted, and the action of the pullback on the apex, as terms. With "Extend classifiers and fibration colimits".
6. `full-by-image.md` proposes to replace FULL by the image of a map, with cones of the last form for properties of families. If it holds, the part on FULL goes.
7. (FULL-lift) at type ≡: whether it follows from the directed case.
