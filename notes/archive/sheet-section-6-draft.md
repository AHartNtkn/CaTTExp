# Draft: section 6 of the kernel sheet after the redesign

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". This is the text that will replace §6 of `spec/kernel-summary.md`. It goes in after the fibration types have left and the coherence rule over contexts with invertible cells is in (`ad-hoc-primitives.md` §4), and after the check of `brep-without-higher-cells.md`. **In the spec since 2026-12-23:** signatures and cones as contexts, sources over the apex, the core, no labels and no filler tables. **Not in:** the rules (shape) and (shape-η), and leaving out (higher), which wait for the check of `brep-without-higher-cells.md` §2, and any change to the binder, which waits for the choice between the designs in `ad-hoc-primitives.md` §2.3. t ≡ u, coh and Inv(t) are those of `invertible-cells-by-coherence.md` §2. Below the line is the draft, and after it a list of what it leaves out.*

---

## 6. Objects with a universal property

### Signatures

A **signature** Δ over Γ is a context that extends Γ by entries, given together with a **base model** t of Δ over Γ:
```
X : ⋆,   p : X → B                             a sort over an object B of Γ;  t_X := B.  Unbased if B = ⊤
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel terms over the earlier entries, between multimaps (S₁, …, Sₙ ▸ T)
```
where each Sᵢ and T is a **`lim` expression**: an object over Γ, a sort, ⊤, a limit ∀().Φ of `lim` expressions, or a cotensor A\F, F/A, A\ᵐF of a `lim` expression F by an object A over Γ. The arrows in a limit are terms over Δ. No sort occurs in any other way in Sᵢ or T, so every sort occurs covariantly.

Each operation and each cell comes with its value in t, a term t_d or t_r over Γ of the same type with t substituted, and with a cell that compares the two: d° : d ; T(!) ≡ S(!) ; t_d, and r° the same one level up. ! is the map from the variable model to t. When T[t] is ⊤, both are left out, so a signature with unbased sorts and no object over Γ in a target has none.

A **model** of Δ on carriers A is a substitution σ : Δ[A/X]. A **model morphism** σ → τ has a map h_X for each sort, a cell σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d for each operation, and for each cell r a cell of type ≡ between σ_r and τ_r, moved along the earlier ones. Here T(h) is the action of the expression T on h: h_X at a sort, 1 at an object over Γ, and at a limit Λ of the cone with the legs e_i ; T_i(h) and the cells r ▹ K(h), whose ends are moved by the naturality of the terms over Δ along h (derived).

*Abbreviations.*
- d invertible, for one input: the further entries s, s′ : T → S, l : s ; d ≡ 1, r : d ; s′ ≡ 1.
- Every k-cell of X is invertible: for the universal k-cell f : x → y over [⟦Dᵏ⟧, X], the entries c : x ≡ y and r : |c| ≡ f. For `trunc n` add the filler of §9.

### Cones

A **cone** Φ over Γ, Δ with apex W, a variable object, is a context with entries of these forms:
```
k : W → K                                       K over Γ
e : S(W) → T                                    T a `lim` expression over Δ,  S(W) a source over the apex
r : u → v,   r : u ≡ v                          u and v parallel, built from the earlier entries by composition with terms over Γ, Δ on the side of
                                                the target, with the natural maps below on the side of the apex, and by coherences
```
A **source over the apex** is S(W) = μ(X; Δ′) where every entry of Δ′ has the target X and is *linear* or an *inversion*.
- *Linear:* its source is built from exactly one occurrence of W or X by A ⊗ –, – ⊗ A, A × –, and A ×_K – over a groupoid K, with A and K over Γ. For A ×_K – the map W → K is an earlier entry of the cone, not of Δ′, and when the factor is X, X is a sort over K.
- *Inversion:* for a globular pasting context Θ and a cell t : u → v of ⟦Θ⟧-diagrams in X, the pair c : u ≡ v, |c| ≡ t.

When Δ′ has only the operation that makes S(W) one of W, (A, W, B), A × W, A ×_K W, the source is written in that way. The **natural maps** S(W) → S′(W) are: S applied to a map of parameters, the projections of ×, and the operations of Δ′.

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

**Groupoids and the core.** G is a groupoid if, for the universal arrow f : x → y over [⟦D¹⟧, G], there are c : x ≡ y and |c| ≡ f. The free groupoid on W is |W| := μ(X; η : W → X; c; |c| ≡ f). Then
```
Core(Y) := ∀().(e : |W| → Y),        ι := e ∘ η : Core(Y) → Y
```
*Derived:* Core(Y) is a groupoid, ι is monic (from: Y → [⟦D¹⟧, Y] is monic, the corollary of Lemma E⁺ in `invertible-cells-by-coherence.md` §4, by (eqv)), and every map from a groupoid to Y factors through ι, uniquely up to ≡. With k-cells in place of arrows this is the k-core.

**Cells of every dimension (derived).** For parallel (k−1)-cells u, u′ of maps W → ∀Δ.Φ and a cell of cones θ : π ∘ u → π ∘ u′, or one of type ≡, there is v from u to u′ of the same kind with π ∘ v ≡ θ, unique up to ≡.

### The full image

As on the sheet now (`spec/kernel-summary.md` §6, "The full image"), unchanged.

---

## What the draft leaves out, against the present §6

| Left out | Where it went |
|---|---|
| labels, their table, "only if its base part does" | types of entries |
| the free choice of the term s in d° | S(!) ; t_d |
| the class `acc`, (PAR) | sources are `lim` or lists of them. No use was found for the rest |
| V_d(F), `linv_p` on sorts, `grpd_k` on operations | removed, no wanted result found (`why-primitive.md` §0) |
| the schema (LIFT) and its table | each former states its own rules |
| (higher), the witnesses `lift` and `cmp` | derived, or in the type ≡ |
| filler tables and (FIL) | not used by limits, and descent, their other use, has left |

## Open before it goes in

1. The check of `brep-without-higher-cells.md` §§1–2, 4, 5.
2. *Settled (2026-12-23):* "moved along" is the generic coherence mv of chapter 9 §9.3, "Moving a cell", substituted at the cells named in the entry. The checker reads it off the entry.
3. The action T(h) of a `lim` expression on a map, at limits with arrows: `brep-without-higher-cells.md` §6. It needs no new rule. Checked in `reviews/lemma-n-check-2026-12-23.md`.
4. Which derived rules quote the parts left out. A first count by name is in the spec's chapters 6 and 9, and it is done when the change is made.
5. Sources over the apex and the core are checked by two readers (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`, `reviews/wanted-results-and-core-2c-check-2026-12-23.md`). The core uses (eqv), and its universal property for a general W uses (gen). Soundness is for presentable models. The boundary of a cell uses only the natural maps listed. Whether that list is enough is known for the instances above and for `full-by-image.md` §4.
