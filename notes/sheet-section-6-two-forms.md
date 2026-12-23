# Draft: section 6 of the kernel sheet with two forms, limits and initial models

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". The second version of `sheet-section-6-draft.md`, for the case that `rules-from-wanted-results.md` §4.1 holds: no binder ∀Δ.Φ. It also uses §§4.4 and 4.7 there. "Prove SUB's binder laws" is checking all three. One of the two versions goes into the spec. Unchecked. Below the line is the text, and after it what differs and what has to be checked.*

---

## 6. Objects with a universal property

### Expressions over sorts

Let Δ be a context over Γ that contains sorts X : ⋆. A **`lim` expression** over Δ is an object over Γ, a sort, ⊤, a limit of `lim` expressions, or a cotensor A\F, F/A, A\ᵐF of a `lim` expression F by an object A over Γ. **Condition on signatures:** every object that occurs in a source, a target or a boundary of an entry, or in a term inside one of these, is a `lim` expression over the earlier entries.

### Limits

A **cone** Φ over Γ, with apex W, a variable object, is a context with entries of these forms:
```
k : W → K                                       K over Γ
e : S(W) → T                                    T over Γ,  S(W) a source over the apex
r : u → v,   r : u ≡ v                          u and v parallel, built from the earlier entries by composition with terms over Γ on the side of the
                                                target, with the natural maps below on the side of the apex, and by coherences
```
A **source over the apex** is S(W) = μ(X; Δ′) where every entry of Δ′ has the target X and is *linear* or an *inversion*.
- *Linear:* its source is built from exactly one occurrence of W or X by A ⊗ –, – ⊗ A, A × –, and A ×_K – over a groupoid K, with A and K over Γ. For A ×_K – the map W → K is an earlier entry of the cone, not of Δ′, and when the factor is X, X is a sort over K.
- *Inversion:* for a globular pasting context Θ and a cell t : u → v of ⟦Θ⟧-diagrams in X, the pair c : u ≡ v, |c| ≡ t.

When Δ′ has only the operation that makes S(W) one of W, (A, W, B), A × W, A ×_K W, the source is written in that way. The **natural maps** S(W) → S′(W) are: S applied to a map of parameters, the projections of ×, and the operations of Δ′. The apex occurs nowhere else.

```
(lim)      ∀Φ : ⋆,    π : Φ(∀Φ)
           c : Φ(W)                                         ⟹  Λc : W → ∀Φ,     π ∘ Λc ≡ c
           f, g : W → ∀Φ,   θ : π ∘ f ≡ π ∘ g               ⟹  u(θ) : f ≡ g,    π ∘ u(θ) ≡ θ
```
π ∘ f is the cone π with f substituted for the apex. A cell of type ≡ between two cones is a list of such cells, one for each entry, each moved along the earlier ones by a coherence.

### Signatures

A **signature** Δ over Γ is a context that extends Γ by entries, given together with a **base model** t of Δ over Γ:
```
X : ⋆,   p : X → B                             a sort over an object B of Γ;  t_X := B.  Unbased if B = ⊤
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel, between multimaps (S₁, …, Sₙ ▸ T)
```
Each operation and each cell comes with its value in t, a term t_d or t_r over Γ of the same type with t substituted, and with a cell that compares the two: d° : d ; T(!) ≡ S(!) ; t_d, and r° the same one level up. ! is the map from the sorts to their bases, with the cells d°, r°. When T[t] is ⊤, both are left out, so a signature with unbased sorts and no object over Γ in a target has none.

A **model** of Δ on carriers A is a substitution σ : Δ[A/X]. A **model morphism** h : σ → τ has a map h_X for each sort, a cell h_d : σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d for each operation, and for each cell r a cell of type ≡ between σ_r and τ_r, moved along the earlier ones. Here

- T(h) is the action of the expression T: h_X at a sort, 1 at an object over Γ, composition with F(h) at a cotensor, and at a limit Λ of the cone with the legs e_i ; T_i(h) and the cells r ▹ K(h);
- r ▹ K(h) is moved to the ends that the cone asks for by the cells ν_s(h) : s[σ] ; K(h) ≡ S(h) ; s[τ], for the terms s in its ends. ν_s(h) is defined by recursion on s: it is h_d at an operation, the action at a leg, and it comes from the uniqueness of a limit at Λ and of an initial model at rec. By the condition on signatures h acts on every object that s passes through.

A cell of type ≡ between model morphisms is a cell for each sort, and for each operation and cell of Δ one of type ≡ one level up.

### Initial models

```
(init)     μΔ : ⋆ for each sort,    η : Δ[μΔ]
           σ : Δ[A]                                         ⟹  rec_σ : η → σ, a model morphism
           h, h′ : η → σ model morphisms                    ⟹  u(h, h′) : h ≡ h′, as model morphisms
```

*Abbreviations in a signature.*
- d invertible, for one input: the further entries s, s′ : T → S, l : s ; d ≡ 1, r : d ; s′ ≡ 1.
- Every k-cell of X is invertible: for the universal k-cell f : x → y over [⟦Dᵏ⟧, X], the entries c : x ≡ y and r : |c| ≡ f. For `trunc n` see §9.

### Free objects as inputs

For a finite context Θ of points, arrows and cells of type ≡, ⟦Θ⟧ := μ(X, Θ placed in the maps ⊤ → X). A Θ-diagram in the multimaps (A, –, B ▸ T) has a multimap (A, B ▸ T) for each point of Θ and a cell for each cell of Θ.
```
(shape)    ϑ a Θ-diagram in the multimaps (A, –, B ▸ T)     ⟹  rec ϑ : (A, ⟦Θ⟧, B ▸ T),   (rec ϑ)|_Θ ≡ ϑ
           f : (A, ⟦Θ⟧, B ▸ T)                              ⟹  rec(f|_Θ) ≡ f
```

### Instances
```
A × B      ∀(a : W → A, b : W → B)                        Hom_C(x, y)   ∀(r : ! ; x → ! ; y)
f ×_C g    ∀(a, b, r : a ; f ≡ b ; g)                     f ↓ g         ∀(a, b, r : a ; f → b ; g)
A\C        ∀(e : (A, W ▸ C))                              C/A           ∀(e : (W, A ▸ C))
A\ᵐC       ∀(e : A × W → C)                               U ⊗ V         μ(X, m : (U, V ▸ X))
A ⊔ B      μ(X, a : A → X, b : B → X)                     A ⊔_C B       μ(X, a, b, r : f ; a ≡ g ; b)
```
G is a **groupoid** if, for the universal arrow f : x → y over [⟦D¹⟧, G], there are c : x ≡ y and |c| ≡ f. The free groupoid on W is |W| := μ(X; η : W → X; c; |c| ≡ f), and
```
Core(Y) := ∀(e : |W| → Y),        ι := e ∘ η : Core(Y) → Y
```
*Derived:* Core(Y) is a groupoid, ι is monic (by (eqv)), and every map from a groupoid to Y factors through ι, uniquely up to ≡. With k-cells in place of arrows this is the k-core.

**Derived.**
- *Cells of every dimension.* For parallel (k−1)-cells u, u′ of maps W → ∀Φ and a cell of cones θ : π ∘ u → π ∘ u′, or one of type ≡, there is v from u to u′ of the same kind with π ∘ v ≡ θ, unique up to ≡.
- *Lists.* A cone whose apex is a list, and a recursor with further inputs (A, μΔ, B ▸ T), through ⊗ and through (A\T)/B.
- *Change of model.* h ∘ rec_σ ≡ rec_τ for a model morphism h : σ → τ.

### The full image

As on the sheet now (`spec/kernel-summary.md` §6, "The full image"), unchanged.

## 9. h-levels (replaces the present §9)

C_mC := [⟦Dᵐ⟧, C]. P_{n+2}(C) is the object of parallel pairs of (n+1)-cells of C, with P₀ := ⊤ and P₁ := C × C. For n ≥ −2 and m := max(n, 0),
```
C : ⋆^{≤n}    :=    δ_n : C_mC → P_{n+2}(C) is invertible;     δ_n(x) := (1_x, 1_x) for n ≥ 0,   (x, x) for n = −1,   the point for n = −2
```
On a sort of a signature it is written as entries: s : P_{n+2}(X) → C_mX with s ; δ_n ≡ 1 for n ≥ −1, where δ_n has a retraction and so s is unique, and s : ⊤ → X with 1 ≡ ! ; s for n = −2. The `grpd_k` datum is the same for the map C_{k−1}X → C_kX that takes identities.

---

## Against the version with the binder

| | ∀Δ.Φ | two forms |
|---|---|---|
| premises over a variable model | yes, in (intro), (β), (uniq) | none |
| cone rule | a rule | derived from the uniqueness of initial models |
| β at open terms: every term over Δ is natural in models | a rule | **not available** |
| naturality of the terms inside a signature, which the type of a model morphism needs | for every term, derived (`brep-without-higher-cells.md` §6, Lemma N) | for terms that meet the condition on signatures, by recursion |
| one schema | yes | two of the same form |

**The one cost.** Lemma N (checked, `reviews/lemma-n-check-2026-12-23.md`) uses β at an open term, so it is lost with the binder. The type of a model morphism needs ν_s(h) for each term s in a boundary or in a limit inside Δ. For an arbitrary s, for instance one that passes through X\X, h does not act on the objects in between, and there is no recursion. So the condition on signatures covers the terms too. It is syntactic, and sources and targets have it already.

**What the kernel computes.** The cells ν_s(h) are part of the program that types a model morphism. They are terms built from the rules, so they are checked like any other, and most mistakes in the program give an ill-typed term. A mistake could still give another cell of the right type, which would change what a model morphism is. So the recursion belongs to the trusted base (sheet §10), where it takes the place of the program for cone shapes.

*Do the signatures in use meet it?* The boundaries in the spec are composites of operations, legs, tuples and terms over Γ: ℕ, lists, trees, ℤ, truncations, colimits, free objects, ⊗, |W|, localisations, and Img, whose comparison c is Λ of legs and p. All meet it. An initial model over Δ as an object in between, μΔ′(X), is not allowed above. It could be, since h acts on it by rec, and the uses found so far are flattened (`brep-without-higher-cells.md` §4).

## To be checked

1. ν_s(h) by recursion at every former: at a coherence, at Λ, at rec out of an initial model over Γ into a `lim` expression, and at a planar composite; that its cells for equal ends agree, so that it is defined on cells of every dimension. Also that T(f) ; T(h) ≡ T(f ; h), by the induction on levels of `brep-without-higher-cells.md` §6, which does not use the binder.
2. *Cells of every dimension* for limits: `brep-without-higher-cells.md` §2 with nothing bound, so Step 0's argument is enough.
3. *Cells between maps out of μΔ.* A loop of model morphisms at h : η → σ is a model morphism from η to a model on [⟦Sⁿ⟧, A], for Sⁿ the free n-loop of type ≡. For a sort over B the carrier is the part of it over the constant loops of B. Uniqueness then makes the loop trivial, as in Step 1 there. So the space of model morphisms η → σ is contractible. For *directed* cells the model on [⟦Dᵏ⟧, A] exists only under (PW) (spec §9.3), in both versions.
4. That (init) with a cell h ≡ h′ of model morphisms, and no further law, is enough. By 3 it is.
5. The recursor with further inputs: that (A\T)/B carries the models that are needed.
6. The derived rules in the spec that use Λ over a signature: Proposition B.1 and (BREP-label), which are no longer needed; the Lemmas A and B of `signatures-reduced.md`, which are about the binder; addition on ℕ, which becomes rec at (ℕ, n, suc) over ℕ; (GRPD-intro) and (TRUNC-intro), which substitute at a universal cell and use no binder.
7. §9: `rules-from-wanted-results.md` §4.4.
