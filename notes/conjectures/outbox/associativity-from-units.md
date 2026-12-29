# Do unit laws and closed structure force all higher coherence?

"∞-category" means (∞,1)-category, and "equal" means joined by a path. Paths are the only notion of invertible cell in the axioms below.

## Setting

Let 𝒱 be a presentable ∞-category with the following structure.

1. **Two products.** 𝒱 is cartesian closed. It also has a monoidal structure ⊗, colimit-preserving in each variable (not symmetric), whose unit is the terminal object ⊤. So there is a natural map X ⊗ Y → X × Y.
2. **Cells.** There is an object I with two points 0, 1 : ⊤ → I. Put D⁰ := ⊤, D¹ := I, and let Dⁿ⁺¹ be the quotient of I ⊗ Dⁿ that collapses {0} ⊗ Dⁿ and {1} ⊗ Dⁿ to points. An *n-cell* of X is a map Dⁿ → X, a 1-cell is also called an *arrow*, and maps S ⊗ I → X are arrows between maps S → X. Each Dⁿ⁺¹ has two inclusions of Dⁿ, its source and target, and a collapse Dⁿ⁺¹ → Dⁿ, which gives identity cells. (For n ≥ 1 these are induced from the ones of D¹ by the construction.) An n-cell of X is *invertible* if it factors through the collapse Dⁿ → Dⁿ⁻¹, that is, if it comes from a path between its two ends. With parameters: S ⊗ Dⁿ ⊗ T → X is invertible if it factors through S ⊗ Dⁿ⁻¹ ⊗ T.
3. **Composition with units.** For a globular pasting diagram P let [P] be the colimit of its cells Dᵏ. For each P of dimension n ≥ 1 there is a map c_P : Dⁿ → [P], the composite of P, whose source and target are the composites of the source and target of P (a boundary of dimension less than n − 1 counts through identities). For P = Dⁿ it is the identity. *Unit laws:* for two n-cells composed along a common k-cell, k < n, collapsing either of them to that k-cell turns c_P into the identity of Dⁿ, relative to the boundary. So n-cells of every X have composites, preserved by all maps. For arrows this is p ; q with 1 ; p = p = p ; 1. **Associativity and interchange are not assumed.**
4. **Tensors of cells.** I ⊗ I is the free square with one 2-cell: its boundary (four arrows) with one D² attached, with source (0, i) ; (i, 1) and target (i, 0) ; (1, i), where i is the arrow of I. In general Dᵐ ⊗ Dⁿ is obtained by attaching one cell a ⊗ b of dimension dim a + dim b for each pair of a cell a of Dᵐ and a cell b of Dⁿ. Its source and target are composites, in the sense of 3, of the cells that occur in ∂(a ⊗ b) = ∂a ⊗ b + (−1)^{dim a} a ⊗ ∂b with sign − and with sign +.
5. **The product inverts the mixed squares.** X ⊗ Y → X × Y is the universal map out of X ⊗ Y that sends, for all S, T and all a : S ⊗ I → X and b : I ⊗ T → Y, the 2-cell of the square a ⊗ b : S ⊗ I ⊗ I ⊗ T → X ⊗ Y to an invertible one.
6. **Families over the interval.** Call an arrow a : u → v of E, over p : E → B, *cocartesian* if composition with a identifies the object of arrows out of v with the object of pairs (an arrow m out of u, a factorisation of p(m) through p(a)). These are objects of 𝒱, defined as limits, and u, v may depend on a parameter. A *family* over B is a map E → B in which every arrow of B out of p(e) has a cocartesian lift at e, uniformly in e. For all E₀, E₁ in 𝒱 and every map h : E₀ → E₁ there is a family over I with fibres E₀ and E₁ and transport h.
7. **Descent.** Pullback along a family E → B, as a functor from objects over B to objects over E, preserves colimits. So a family over a colimit is glued from its restrictions. Moreover, for a span B ← A → C, families over B and over C with an equivalence between their restrictions to A come from a family over the pushout.

(∞,∞)-categories with the Gray tensor product, with paths as invertible cells, satisfy 1–7.

## What is known

- **(a)** By 4 there is a map m : I ⊗ I → I that is constant at 0 on {0} ⊗ I and on I ⊗ {0}, and the identity on {1} ⊗ I and on I ⊗ {1}. If m factors through I × I, composition is associative. *Proof:* for composable arrows p, q, r of X, form p ; (q ; (r ∘ m)) in the internal hom X^I of ×, with p and q constant. This is a map I × I → X. In I × I the two ways round the square are equal, by the unit laws in each component. The image of this equation is (p ; q) ; r = p ; (q ; r).
- **(b)** Suppose that, for E₀ = ⊤, the family in 6 is the object obtained from E₁ by freely adjoining a point ∗ and an arrow λ : ∗ → h. Then composition is associative. *Proof:* (λ ; m) ; n = λ ; w for a unique w in E₁, since λ is cocartesian. The map that sends λ to an identity shows w = m ; n. The map that sends λ to an arrow q gives the claim.
- **(c)** The usual proofs that m factors through I × I, and that the family in 6 has the form in (b), use associativity of composition.
- **(d)** There are always 2-cells (p ; q) ; r → p ; (q ; r) and back, obtained from composites of squares. It is not known that they are mutually inverse.

## Questions

1. **The general statement.** Do 1–7 imply that composition in the objects of 𝒱 is fully coherent? Precisely: let [P] be [P₁] ⊗ … ⊗ [P_k] for globular pasting diagrams P₁, …, P_k, k ≥ 1. Its generators are the cells a₁ ⊗ … ⊗ a_k with a_j a cell of P_j. Are any two parallel cells of [P], built from the generators by the composites and identities of 2 and 3, equal whenever they are equal in the strict ω-category that is the Gray tensor product of the free ones on P₁, …, P_k? If not, give a 𝒱 that satisfies 1–7 where this fails.
2. If the answer to 1 is no, which of its instances do follow from 1–7, and what is the least that has to be added to get all of them?

*Fallback, if 1 is out of reach:* the case P = three composable arrows, that is, associativity up to a path. By (a) it is enough that every S ⊗ D² ⊗ T → I is invertible, for all S and T. The parameter is needed on both sides.
