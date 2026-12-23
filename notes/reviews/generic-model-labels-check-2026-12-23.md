# Check of `generic-model-labels.md`: (BREP-label) is derivable

*2026-12-23, "Verify the repaired inner interchange proof", who did not write the note. Ledger E33. By hand, argument level.*

**Verdict: the result holds. (BREP-label) can leave the kernel.** There is one gap, G1, about fixed objects in sources and targets. It is repaired below with the base model. G2 and G3 are precisions. There is no circle.

## 1. The gap

**G1. Components in fixed objects.** S and T may contain objects over Γ, for example T = X × C or S = X ×_B C. (LIFT) at BREP says nothing about a component W → C. It is a term over Γ, Δ, and nothing lifts it to Γ. This is met twice.

- *Lemma 1.* θ : u ⇒ u′ is over Γ, and so is its component θ_C. The premise says that θ_C is invertible over Γ, **Δ**, and the conclusion needs it over Γ.
  *Repair:* substitute the base model t_Δ for Δ. It is a model over Γ, its labelled entries included, since an entry carries a label only if its base part does. θ_C does not mention Δ, so this gives an element of Inv(θ_C) over Γ.
- *`inv` on an operation.* e_L : T(L) → S(L) is a lift at k = 0. Its component in C would be T(π) ; e ; pr_C, which mentions Δ.
  *Repair:* pr_C factors through the base, so e ; pr_C ≅ e ; S(!) ; pr_C. Let e♭ be the inverse of d♭ (the label on d requires one). From d° : d ; T(!) ≅ s follows e ; S(!) ≅ T(!) ; e♭. The leg is a model morphism over the base, so T(π) ; T(!_X) ≅ T(!_L). Together the component is joined to T(!_L) ; e♭ ; pr_C, **which is over Γ**. Take this one.
  The same is needed one level up, for the lifts of d_L ; e_L ≅ 1 and e_L ; d_L ≅ 1. Take there the cells of the base, d♭ ; e♭ ≅ 1 and e♭ ; d♭ ≅ 1. They agree with those over Δ along !, because Inv(d) is a property, so the inverse data of d and d♭ are joined over d°.

In general form:

> **Lemma 0.** Let F be `lim`, W over Γ, and f a k-cell of 𝒦(W, F(X)) over Γ, Δ, k ≥ 0, whose image under F(!) is joined to a cell g of 𝒦(W, F[t]) over Γ. For k ≥ 1 let its ends be images of cells over Γ, compatibly with g. Then f lifts to F(L), with image g in F[t]. If f is invertible, so is the lift.

*Proof.* By induction on F. Sorts: Λ. Fixed objects: g. Limits, cotensors by objects over Γ, and homs: the rows of (LIFT), with the ends corrected by β. V_d(F′): G3. ∎

Without g the statement is false: for F = C it would say that every term W → C over Γ, Δ is one over Γ. *Example:* the signature (X, x : ⊤ → X) with F(X) = C and C over Γ. In this case the conditions on base parts exclude a label `inv` on X × C → X unless C → ⊤ is invertible. That is why the note's conclusion is right.

## 2. The three steps of §5 there

1. **Cotensors and homs.** Right.
   - *Cotensors.* Currying turns a k-cell into [⟦D¹⟧, F(L)] into a k-cell out of a tensor of W with ⟦D¹⟧, which is over Γ. For one of the two cotensors the cell direction then sits in an inner gap. Its invertibility moves to the last gap by the Lemma (inner gaps) of `gaps-and-invertible-cells.md` §2, which uses only (path), (ind) and the right row.
   - *Homs at earlier points.* T(π) is the map Hom_L(x_L, y_L) → Hom_X(π x_L, π y_L), followed by composition with the invertible cells of β. The second is an equivalence, so it reflects invertibility.
   - *Lax limits.* The witness `lift` asks for every component, those at arrows of the diagram included. The premise gives them, since T(π) · θ is invertible, and each is treated separately.
2. **`ps` and `mix`.** Right.
   - `ps`: T(π) · (ev_{S(L)} ⊗ r_L) ≅ ev_{S(L)} ⊗ (T(π) · r_L) by a coherence. β changes the second factor along an invertible cell, by (ind). And ev_{S(L)} ⊗ (S(π) ; r) ≅ [⟦D¹⟧, S(π)] ▹ □_r by the cutting law and naturality of ev.
   - `mix`: **G2.** The target of □_{m_L} is not T(L) but T(L)/Y_L, where Y_L is built from the second block Q(L) (`gaps-and-invertible-cells.md` §1: Z′ := Z/Y). It is still covered, but it should be said why: Y_L is over Γ, so T(–)/Y_L is a cotensor by a fixed object, and Lemma 1 applies to it. The image is (□_m ; k*) cut along P(π), with k : Y_L → Y_X given by Q(π). Note that T(–)/Y_X would not be allowed, since Y_X mentions the sorts.
3. **V_d(F) in the source of an operation.** Right. **G3**, written out: let W → [⟦Dᵈ⟧, F(L)] be the lift of the underlying cell. (FULL-uni) asks for Inv(c_w) over Γ, w, where c_w is a d-cell of 𝒦(⊤, F(L)), d ≥ 1. Its image over Γ, w, Δ is joined to the d-cell named by a point of V_d(F(X)), which is invertible by (FULL-pr). Lemma 1 in the context Γ, w, with ⊤ for W, gives the element.

## 3. No circle

- Lemma 1 at entry r uses the leg at the **variable** model, whose labelled entries are variables. It does not need the generic model to be a model.
- (LIFT) at BREP is over Γ, Δ, where the entries of the labels are declared. It does not use the elements for L.
- Legs *at the generic model* (B.1, steps 3 and 4) come after all entries are done.
- Nested sources: the action S(π) uses initiality for the inner signature, and its labels are treated first, by induction on the nesting.
- (ind), (path) and the right row of BREP come before. (C1′), (CONN), (DESC₀) and (G-abs) are not used.

**The object data** (`grpd_k`, `linv_p`, `⋆^{≤n}`) stand for an operation and a cell labelled `inv` whose source is a finite limit of cotensors, so the first case covers them.

## 4. What to change in the note

1. Lemma 1: add the sentence on fixed objects. Fourth case: take e_L by Lemma 0.
2. `mix`: name the target T(L)/Y_L.
3. (BREP-label) then becomes a derived line in spec §9.3. In `binder-representability.md` B.1, step 1, components of o ∘ S(π) in fixed objects need the same remark, with s of the base part in place of e♭; "Marks come from BREP-mark" should then cite the note.
