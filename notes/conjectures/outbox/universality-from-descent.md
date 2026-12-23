# The Gray cylinder of a cocartesian fibration, from descent axioms

## Setting

𝒜 is an (∞,1)-category with finite limits and finite colimits and a terminal object ⊤. It comes with:
- **A Gray tensor** ⊗: a monoidal structure with unit ⊤ that preserves colimits in each variable.
- **Globes.** A coglobular object D⁰ ⇉ D¹ ⇉ D² ⇉ ⋯ with degeneracies. D⁰ = ⊤, and I := D¹ is the walking arrow, with ends 0, 1 : ⊤ → I, and i is its identity 1-cell I → I. As part of the structure, maps Dⁿ⁺¹ → Dⁿ ⊗ I pick the top cell. A *k-cell* of an object X is a map Dᵏ → X. The globes generate 𝒜 under colimits.
- **Invertibility.** As part of the structure, there are epimorphisms Dᵏ → Dᵏ_inv for k ≥ 1. In the model, Dᵏ_inv is the walking invertible k-cell, which is not Dᵏ⁻¹ since the model is not univalent. A k-cell of X is *invertible* if it factors through Dᵏ → Dᵏ_inv.
- **Localisation.** For a set S of cells of X, a *localisation of X at S* is a map X → X[S⁻¹] that inverts S, such that composition with it identifies maps X[S⁻¹] → Z with the maps X → Z that invert S. Its existence is part of each statement below that uses one.
- **Mixed cells.** For a cell w : Dᵏ → E with k ≥ 1, the *mixed cell* w ⊗ i is the (k+1)-cell Dᵏ⁺¹ → Dᵏ ⊗ I → E ⊗ I. Orientation: ∂(w ⊗ i) = ∂w ⊗ i + (−1)ᵏ (w ⊗ 1 − w ⊗ 0). For k = 1 and w : x → y, w ⊗ i runs from the path x⊗0 → x⊗1 → y⊗1 to the path x⊗0 → y⊗0 → y⊗1.

𝒜 also carries:
- a class of maps called **cocartesian fibrations**;
- for each base B, a class of maps between cocartesian fibrations over B called **cocartesian maps**. They contain the equivalences and are closed under composition and base change.

Fib(B) is the (∞,1)-category of cocartesian fibrations over B with *all* maps over B. Fib_cc(B) is its subcategory with the cocartesian maps.

The model to keep in mind is 𝒜 = Cat_(∞,ω) with Gepner–Heine's Gray tensor and their cocartesian fibrations and cocartesian functors (arXiv:2607.18418, Def. 3.2.9).

**The statement.** Let p : E → B be a cocartesian fibration. Put P := (B ⊗ I) ×_B E, along the projection B ⊗ I → B ⊗ ⊤ = B, and let κ : E ⊗ I → P be the comparison map. A *vertical mixed cell* is a mixed cell w ⊗ i with w a positive-dimensional cell of a fibre E_b := {b} ×_B E. Write

> **(C)** κ is a localisation of E ⊗ I at its vertical mixed cells.

## Axioms

1. **Closure.** Cocartesian fibrations contain the equivalences and the product projections X × Y → Y, and they are closed under composition and base change.
2. **Pseudo descent.** For every finite diagram γ in 𝒜 with colimit S, base change gives equivalences

       Fib(S) → lim_x Fib(γ(x))     and     Fib_cc(S) → lim_x Fib_cc(γ(x)).

3. **Lax descent at the cylinder.** This is natural in B. Fib_cc(B ⊗ I) is equivalent to the (∞,1)-category of triples (E₀, E₁, t). Here E₀ and E₁ are in Fib(B), equal to the restrictions to B ⊗ {0} and B ⊗ {1}, and t : E₀ → E₁ is any map over B. A morphism (E₀, E₁, t) → (E′₀, E′₁, t′) is a pair of cocartesian maps fᵢ : Eᵢ → E′ᵢ with an equivalence f₁ t ≃ t′ f₀. The pullback of E ∈ Fib(B) along B ⊗ I → B corresponds to (E, E, 1_E).
4. **Gray versus product.** For every X, the map X ⊗ I → X × I is a localisation at all mixed cells w ⊗ i.

**Consequence (standard).** Axiom 2, applied to maps E → Z × S over S, gives that base change along a cocartesian fibration preserves finite colimits. Nothing gives this for infinite colimits.

## Known

- **In Cat_(∞,ω), (C) holds for every p.** No single source states it. The reduction is as follows:
  1. Every cocartesian fibration is exponentiable (Gepner–Heine, arXiv:2608.02592, Thm 4.7.3), so base change preserves all colimits. Hence the bases B for which (C) holds for every p are closed under colimits. Globes generate (they are not dense: arXiv:2607.18418 §1.4), so it is enough to take B = Dᵏ. For k = 0, (C) is Axiom 4.
  2. For k ≥ 1, write ⊤ ⋆^co C := (⊤ ⋆ C^co)^co. Over Dᵏ the total space is the cone collage (X₀ × (⊤ ⋆^co Dᵏ⁻¹)) ⊔_{X₀ × Dᵏ⁻¹} X₁, glued along the transport (Loubaton, arXiv:2406.05425, Ex. 4.2.3.12).
  3. Loubaton Prop. 3.1.3.2 with K = [1], in marked terms: (A♯ × C) ⊗ [1]♯ ≃ A♯ × (C ⊗ [1]♯), where A♯ marks every cell of A. On the left, the cells made invertible are the mixed cells (α, c) ⊗ i with c an identity, that is, those whose first component is a cell of A.
  4. Steps 2 and 3 (with C = ⊤ ⋆^co Dᵏ⁻¹ and C = ⊤) and Axiom 4 for X₁ combine to (C) over Dᵏ.
- **What (C) is not:**
  - κ is not the localisation at *all* mixed cells. For p = 1_I : I → I, κ is the identity of I ⊗ I, and the generating 2-cell is a mixed cell that is not invertible in P.
  - κ is not an equivalence in general. For B = ⊤ and E = I it is I ⊗ I → I × I. In that case (C) is Axiom 4.

## Questions

1. **(Main.)** Do Axioms 1–4 imply (C) for every cocartesian fibration p over every base B? If not, give a structure (𝒜, ⊗, globes, fibrations, cocartesian maps) satisfying Axioms 1–4 in which (C) fails.
2. If the answer to 1 is no: does (C) follow from Axioms 1–4 together with the following?
   - 𝒜 is presentable and generated under colimits by the globes.
   - Cocartesian fibrations are exponentiable, so base change preserves all colimits.
   
   If it does not, say which further property of the fibrations over the globes Dᵏ is missing. For instance: is the total space over Dᵏ forced to be the cone collage?
3. *(Fallback.)* Question 1 for bases obtained from globes by iterated finite colimits. By the consequence of Axiom 2, this reduces to the bases B = Dᵏ.
