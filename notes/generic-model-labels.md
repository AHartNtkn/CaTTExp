# The generic model has the invertible cells that the labels ask for

*2026-12-23, ledger E33. By "Rewrite the kernel summary sheet". Argument level. Checked in `reviews/generic-model-labels-check-2026-12-23.md`, whose repairs G1 to G3 are applied. Lemma 0 comes from that check, and was read by the author of this note. Rule names are those of spec chapters 3 and 9.*

## 0. Result

Let r be a labelled entry of a positive context Δ. The generic model of L := ∀Δ.X has an element of Inv(r_L), or of Inv(□_{r_L}) at the labels `ps` and `mix`. **No rule is needed for this.** The operations of the generic model are defined by Λ (`binder-representability.md` Proposition B.1, step 1), and the elements come from the witnesses `lift` and `data`. This is **(BREP-label)**, a derived rule.

What the kernel has is a definition: Γ, Δ, and every model of Δ, contain the entries that a label adds. A label in a cone target Φ needs no rule either. There the entries are part of the context Φ(–), and (BREP-leg) gives a term of it.

## 1. The lemmas used

Notation. T(π) : T(L) → T(X) is the action of the leg at the variable model, t is the base model of Δ, and ! is the map to it, from the generic model or from the variable model. L is over its base by the leg at t. An object expression F over Δ may contain **fixed objects**, that is, objects over Γ.

> **Lemma 0.** Let F be `lim` over Δ and W over Γ. Let f be a k-cell of 𝒦(W, F(X)) over Γ, Δ, k ≥ 0, whose image under F(!) is joined to a cell g of 𝒦(W, F[t]) over Γ. For k ≥ 1 let its ends be images of cells over Γ, compatibly with g. Then f lifts to a cell of 𝒦(W, F(L)) over Γ, with image g in F[t]. If f is invertible, so is the lift.

*Proof.* By induction on F.
- *Sorts:* Λ. Its image in the base is f[t] by β at t, and f[t] is joined to g by substituting t in the hypothesis.
- *Fixed objects:* take g. If f is invertible, so is g over Γ, Δ. Substitute t for Δ. Since g does not mention Δ, this gives an element of Inv(g) over Γ. The model t has the entries that the labels add, because an entry carries a label only if its base part does.
- *Limits, cotensors by objects over Γ, homs at points:* the rows of (LIFT), with the ends corrected by β. The witness `lift` asks for an element at every component, those at the arrows of a diagram included, and the hypothesis gives them.
- *V_d(F′):* lift the underlying cell W → [⟦Dᵈ⟧, F′(L)]. (FULL-uni) asks for Inv(c_w) over Γ, w, for a d-cell c_w of 𝒦(⊤, F′(L)). Its image over Γ, w, Δ is invertible by (FULL-pr). Lemma 1 for F′, in the context Γ, w, gives the element. ∎

*The hypothesis on g* is used at fixed objects F = C, where Λ says nothing. By the proof, g is always joined to f[t], so the hypothesis says that F(!) f does not depend on Δ up to an invertible cell. Once the generic model is constructed, this holds for every f (`signatures-reduced.md` Lemma B, unchecked). It cannot be used here, because its proof needs the generic model.

> **Lemma 1.** Let F be `lim`, and let θ : u ⇒ u′ be a k-cell of 𝒦(W, F(L)) over Γ, k ≥ 1. If F(π) · θ is invertible over Γ, Δ, then θ is invertible over Γ.

*Proof.* F(π) · θ satisfies the hypothesis of Lemma 0, with g the image of θ in F[t]. So it has an invertible lift with ends u and u′. θ is a lift of the same cell with the same g. Lemma 0 one level up, at the identity of that cell, joins the two, and θ is invertible by (S-conj). ∎

## 2. The four labels

Let S(π) : S(L) → S(X) be the action on sources. By β there is an invertible cell T(π) · r_L ≅ r ∘ S(π) over Γ, Δ.

- **`inv` on a cell.** r is invertible over Γ, Δ, so r ∘ S(π) is, by whiskering. By (S-conj) and Lemma 1, r_L is invertible.
- **`ps` on a cell.** □_{r_L} = ev_{S(L)} ⊗ r_L. Its image under T(π) is ev_{S(L)} ⊗ (r ∘ S(π)), up to a coherence and β. That is □_r restricted along [⟦D¹⟧, S(π)], so it is invertible. Lemma 1 at □_{r_L} finishes.
- **`mix` on a multimap m.** The target of □_{m_L} is T(L)/Y_L, where Y_L is built from the second block of inputs, at L (`gaps-and-invertible-cells.md` §1). Y_L is over Γ, so F := T(–)/Y_L is a cotensor by a fixed object, and Lemma 1 applies to it. By cutting (Lemma 1 there), the image of □_{m_L} is □_m restricted along the maps that π induces on the two blocks. So it is invertible.
- **`inv` on a unary operation d : S → T, with S `lim`.** Let e be an inverse of d over Γ, Δ, and e♭ an inverse of the base part d♭, which the label requires. From d° : d ; T(!) ≅ s and s ≅ S(!) ; d♭ follows e ; S(!) ≅ T(!) ; e♭. So T(π) ; e : T(L) → S(X) has the image T(!) ; e♭ in S[t], which is over Γ, and Lemma 0 gives e_L : T(L) → S(L). Then d_L ; e_L ; S(π) ≅ d_L ; T(π) ; e ≅ S(π) ; d ; e ≅ S(π). In the base this cell is joined to the cancellation d♭ ; e♭ ≅ 1, since inverse data are a property. By Lemma 0 it lifts to an invertible cell d_L ; e_L ≅ 1. In the same way e_L ; d_L ≅ 1. So d_L is invertible by the witness `data`.

Object data on sorts stand for an operation and a cell labelled `inv`, so the first case covers them.

*Which element is chosen does not matter.* Inv(t) is a property, so the element built here is joined to any other.

## 3. No circle

- Used: Λ, β and the leg of BREP at the variable model and at t; (LIFT) with the witness `lift`; the rows of limits and FULL; (ind) through (S-conj) and whiskering; the witness `data`. (C1′), (CONN), DESC and (G-abs) are not used.
- The entries that labels add at the variable model are variables. So Lemmas 0 and 1 do not need the generic model to be a model.
- The construction goes entry by entry along Δ, with steps 1 and 2 of Proposition B.1. Steps 3 and 4 there use the generic model as a model, and come after it.
- For nested sources, S(π) uses initiality for the inner signature, whose labels are treated first.
