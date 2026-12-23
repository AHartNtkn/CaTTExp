# Fib(X) as an adjunction: superseded, with the counterexamples

*2026-12-23, "Settle the kernel mark judgment". **The form to use is `fibrations-by-lifts.md`** (α, o, ℓ : pr → α, c : (ℓ ▹ p) ; |o| ≡ uni, j : Inv(P)). It has no connection and no square term. What it means for the sheet and the descent notes, place by place, is in `fibrations-by-lifts-sheet-text.md`. The versions of this note are in git (PRs 3189 to 3240). What stays here is what each earlier form got wrong, so that none of them comes back.*

## 1. Why the sheet's form had to go

The sheet's form (a, t, i : Inv(α · ρ)) needs ρ : 1 ⇒ η ∘ α, the image under Tα of the connection square. The connection min : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧) is a square term built from its boundary, which is the shape-pair row. That row is open. So the definition of a fibration rested on an open row. That was enough reason to look for a form without it.

## 2. The counterexamples

**C1. (a, t, τ₁, τ₂), the triangle cells as entries: not a property.** Over ⊤, take E := B²ℤ. τ₂ is a 2-cell of E between identities, so its values form ℤ, and different values are not joined. Found by the reading of "Move the formalization to Rocq".

**C2. (u, i₁ : Inv(u ▹ η), i₂ : Inv(α ▹ u)): not a property.** The example is from `fibrations-by-lifts.md` §5, checked in Rocq (`rocq/Design/FibrationTests.v`).
- Let X have objects 0 and 1, with Hom(0, 1) := Set, trivial endo-homs, and no map 1 → 0.
- Let G A := A × {0, 1}, with γ a := (a, 0) and the projection s. Then γ ; s = 1 and γ is not invertible.
- On 1_X, u with filler γ_f satisfies u, i₁ and i₂, and so does the canonical u. The two are joined only if γ is invertible.
- The earlier example (F1 of `reviews/fib-as-adjunction-check-2026-12-23.md`, an idempotent z over ΣM) is withdrawn there, because its u is not a lax transformation.
- The review also found F2: the two triangles give only a lax adjunction, a reflection of hom-categories (§2.2 of `cocart-as-comma-algebras.md`).

**C3. "u pseudo" (PR 3224): excludes 1_X.** If X has directed 2-cells, the unit of 1_X has as its naturality cell, at a square w = (a, b, φ), the filler φ. That cell is directed. So requiring u to be pseudo refuses the identity, which has to be a fibration. Found by the coordinator and another thread.

**C4. The pointwise reading of j: too weak.** Take E := ΣM over ⊤ with α := 1, and ℓ with naturality cells γ_w for a non-invertible monoidal endo-transformation γ of the identity, for example M = {1, x}, x ⊗ x = x, γ_x = z idempotent. At single points P is the identity. At ⟦D¹⟧-points it sends both id_x and z to z. So j must be Inv of a map of whole objects with the parameter W on the left, not one map of homs per point (`fibrations-by-lifts.md` §3 (b)).

## 3. u from ℓ and c

If (lift) holds for cells between structures (`cells-of-structures.md` §5), then the unit u : 1_{TE} ⇒ η ∘ α of the forms above is a term built from ℓ and c. Only the case of that rule whose entries are operations and 1-cells is used.
- u is a cell between maps into T E = E ×_X [⟦D¹⟧, X], so it is a cell of structures.
- Its E-component is ℓ.
- Its [⟦D¹⟧, X]-component has three parts: k_a := ℓ ▹ p moved by |o|; k_b := 1_cod; and k_r, given by c. k_r has type ≡, which was j₀.
- The pullback condition is c again.

So nothing is lost by leaving u out. Without that rule u is not derivable, because a square cannot be built from its boundary. The free fibration and the comma projections need the same square, S₁ (`fibrations-by-lifts.md` §4).
