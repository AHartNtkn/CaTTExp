# The generic model has the invertible cells that the labels ask for

*2026-12-23, ledger E33. By "Rewrite the kernel summary sheet". Argument level, unchecked. Rule names are those of spec chapters 3 and 9.*

## 0. Result

Spec §9.3 has a rule (BREP-label): for each labelled entry r of a positive context Δ, the generic model of L := ∀Δ.X has an element of Inv(r_L), or of Inv(□_{r_L}). **The rule is not needed.** The operations of the generic model are defined by Λ (`binder-representability.md` Proposition B.1, step 1), and the elements come from the witnesses `lift` and `data`.

What stays is a definition: Γ, Δ, and every model of Δ, contain the entries that a label adds. A label in a cone target Φ needs no rule either. There the entries are part of the context Φ(–), and (BREP-leg) gives a term of it.

## 1. The lemma used

Let T be `lim` over Δ, W over Γ alone, and let T(π) : T(L) → T(X) be the action of the leg at the variable model.

> **Lemma 1.** Let θ : u ⇒ u′ be a k-cell between maps W → T(L), k ≥ 1. If T(π) · θ is invertible over Γ, Δ, then θ is invertible over Γ.

*Argument.* For T = X, let θ′ be the lift of π · θ at the row BREP of (LIFT), with ends u and u′. It is invertible by the witness `lift`. Both θ and θ′ are lifts of π · θ. So the lift of the invertible cell between their images, one level up, joins them, and it is invertible. By (S-conj), θ is invertible. For the other T, use the rows of the limits that build T: a cell into a limit is a lift of its components, and it is invertible by `lift` if they are. For V_d(F) use the row FULL. ∎

This is the argument that the spec already uses for the object datum of μΔ (§9.3, "The carrier datum").

## 2. The four labels

Let r_L be the operation at r, and S(π) : S(L) → S(X) the action on sources. By β there is an invertible cell T(π) · r_L ≅ r ∘ S(π) over Γ, Δ. Boundary corrections are composites with invertible cells and change nothing below.

- **`inv` on a cell.** r is invertible over Γ, Δ, so r ∘ S(π) is, by whiskering. By (S-conj) and Lemma 1, r_L is invertible.
- **`ps` on a cell.** □_{r_L} = ev_{S(L)} ⊗ r_L. Its image under T(π) is ev_{S(L)} ⊗ (r ∘ S(π)), up to a coherence and β. That is □_r restricted along the map of arrow objects that S(π) induces, so it is invertible. Lemma 1 at □_{r_L} finishes.
- **`mix` on a multimap.** The same with □_{m_L}, which is a cell into T(L) out of an object over Γ. By cutting (`gaps-and-invertible-cells.md` Lemma 1), its image is □_m restricted along the maps that S(π) induces on the two outer inputs.
- **`inv` on a unary operation d : S → T, with S `lim`.** Let e be an inverse of d over Γ, Δ, with d ; e ≡ 1 and e ; d ≡ 1 (chapter 3, §3.3). Since S is `lim` and T(L) is over Γ, the map T(π) ; e : T(L) → S(X) lifts to e_L : T(L) → S(L), with e_L ; S(π) ≅ T(π) ; e. Then d_L ; e_L ; S(π) ≅ d_L ; T(π) ; e ≅ S(π) ; d ; e ≅ S(π). The lift of this cell to d_L ; e_L ⇒ 1 is invertible, by `lift`. In the same way e_L ; d_L ≅ 1, from e_L ; d_L ; T(π) ≅ T(π) ; e ; d ≅ T(π). So d_L is invertible by the witness `data`.

Object data on sorts are entries like any other, so they need nothing more.

*Which element is chosen does not matter.* Inv(t) is a property, so the element built here is joined to any other.

*Where S(π) comes from.* S may be `acc`. Only its action on the map π is used in the first three cases, as in Proposition B.1.

## 3. No circle

Used: Λ and β of BREP, (LIFT) with the witness `lift`, the rows of limits and FULL, (ind) through (S-conj) and whiskering, and the witness `data`. The construction goes entry by entry along Δ, with Proposition B.1 steps 1 and 2. The entry at r uses the operations before it, and never the element for r itself. None of the later rules, (C1′), (CONN), DESC or (G-abs), occurs.

(C1′) concerns the object μ(X, m : (A, W ▸ X) mix(A|W)), and its proof of soundness is not affected.

## 4. What changes if this holds

- Spec §9.3: (BREP-label) becomes a derived line, with a reference here.
- Kernel sheet §6: "the legs supply them" is said of Φ only. For Δ, the models supply the entries, and the generic model's are derived.
- The rule list has one primitive clause less. The labels stay, since they say what a model is.

## 5. What to check

1. Lemma 1 for T built from cotensors and from Hom at earlier points, where the ends of the lift are corrected.
2. `ps` and `mix`: that □ commutes with postcomposition by T(π), up to an invertible cell, over a `lim` target.
3. `inv` on an operation: that e_L exists when S contains V_d(F), where the row FULL needs its premise at points. The premise is an element of Inv for the d-cell at a generic point, and it comes from S(X) by Lemma 1.
