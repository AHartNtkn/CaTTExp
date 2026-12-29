# Do unit laws and closed structure force all higher coherence?

"∞-category" means (∞,1)-category, and "equal" means joined by a path. Paths are the only notion of invertible cell in the axioms below.

## Setting

Let 𝒱 be a presentable ∞-category with the following structure.

1. **Two products.** 𝒱 is cartesian closed. It also has a monoidal structure ⊗, colimit-preserving in each variable (not symmetric), whose unit is the terminal object ⊤. So there is a natural map X ⊗ Y → X × Y.
2. **Cells.** There is an object I with two points 0, 1 : ⊤ → I. Put D⁰ := ⊤, D¹ := I, and let Dⁿ⁺¹ be the quotient of I ⊗ Dⁿ that collapses {0} ⊗ Dⁿ and {1} ⊗ Dⁿ to points. An *n-cell* of X is a map Dⁿ → X, a 1-cell is also called an *arrow*, and maps S ⊗ I → X are arrows between maps S → X. Each Dⁿ⁺¹ has two inclusions of Dⁿ, its source and target, and a collapse Dⁿ⁺¹ → Dⁿ, which gives identity cells. (For n ≥ 1 these are induced from the ones of D¹ by the construction.) An n-cell of X is *invertible* if it factors through the collapse Dⁿ → Dⁿ⁻¹, that is, if it comes from a path between its two ends. With parameters: S ⊗ Dⁿ ⊗ T → X is invertible if it factors through S ⊗ Dⁿ⁻¹ ⊗ T.
3. **Composition with units.** For a globular pasting diagram P let [P] be the colimit of its cells Dᵏ. The *composites* in [P] are the least class of cells that contains the generators of P and is closed under identities and under the following operation. Let Q be a pasting diagram of dimension n ≥ 1, and let s and t be parallel composites in [Q], where s uses exactly the cells of the source boundary of Q and t exactly those of its target boundary. Then there is a chosen n-cell c_{Q,s,t} : s → t of [Q], and its image under any map [Q] → [P] given by composites is a composite in [P]. So n-cells of every X have composites, preserved by all maps. *Laws:* for Q = Dⁿ with its own ends, c is the identity map of Dⁿ. For two n-cells composed along a common k-cell, k < n, collapsing either of them to an identity turns the composite into the other one, up to a path relative to the boundary, after the boundary is moved along the same laws in lower dimensions. For arrows this is p ; q with 1 ; p = p = p ; 1. **These are the only equations assumed. In particular associativity and interchange are not.**
4. **Cylinders.** Maps out of S ⊗ Dʲ ⊗ I ⊗ T, for all S, T and all j ≥ 0, are given by the two ends and one more cell. For j = 0: a map S ⊗ I ⊗ T → X is an arrow between two maps S ⊗ T → X. For j ≥ 1, let f and g be parallel (j−1)-cells between maps out of S ⊗ I ⊗ T. A j-cell f → g is the same as
   - a j-cell p : f₀ → g₀ and a j-cell q : f₁ → g₁, its restrictions to the ends 0 and 1 of I, and
   - a (j+1)-cell r between two fixed composites, in the sense of 3, of p, q and the cells f_i, g_i that f and g give at the arrow i of I and at lower dimensions. These two composites are the source and the target of the top cell of Dʲ ⊗ I in the Gray tensor product of strict ω-categories. One bracketing of each is chosen, once for every j.

   For j = 1 the cell is r : f_i ; q → p ; g_i. So I ⊗ I is the square with one 2-cell from (0, i) ; (i, 1) to (i, 0) ; (1, i), where i is the arrow of I.
5. **The product inverts the mixed squares.** X ⊗ Y → X × Y is the universal map out of X ⊗ Y that sends, for all S, T and all a : S ⊗ I → X and b : I ⊗ T → Y, the 2-cell of the square a ⊗ b : S ⊗ I ⊗ I ⊗ T → X ⊗ Y to an invertible one.
6. **Families over the interval.** Call an arrow a : u → v of E, over p : E → B, *cocartesian* if composition with a identifies the object of arrows out of v with the object of pairs (an arrow m out of u, a factorisation of p(m) through p(a)). These are objects of 𝒱, defined as limits, and u, v may depend on a parameter. A *family* over B is a map E → B in which every arrow of B out of p(e) has a cocartesian lift at e, uniformly in e. For every A, all families E₀, E₁ over A and every map h : E₀ → E₁ over A, which need not preserve cocartesian arrows, there is a family over A ⊗ I with restrictions E₀ and E₁ to the two ends and with transport h along I.
7. **Descent.** Pullback along a family E → B, as a functor from objects over B to objects over E, preserves colimits. So a family over a colimit is glued from its restrictions. Moreover, for a span B ← A → C, families over B and over C with an equivalence between their restrictions to A come from a family over the pushout.
8. **Inverses.** Let a : f → g be an arrow between maps S → X. If there are s, s′ : g → f with s ; a = 1 and a ; s′ = 1, then a is invertible in the sense of 2.
9. **Detection.** Write Q_k := I ⊗ … ⊗ I, k factors. A map X → Y is an equivalence if for every k-cube Q_k → Y, every sphere in the space of its lifts to X can be filled. Here filling is mere existence, over parameters that are spaces.
10. **Full images.** Let L be an object and G → Map(⊤, L) a monomorphism of spaces. There is an object L′ with a map L′ → L that is an equivalence on all objects of arrows between given ends, and whose space of points is G.

(∞,∞)-categories with the Gray tensor product, with paths as invertible cells, satisfy 1–10.

## What is known

- **(a)** By 4 there is a map m : I ⊗ I → I that is constant at 0 on {0} ⊗ I and on I ⊗ {0}, and the identity on {1} ⊗ I and on I ⊗ {1}. If m factors through I × I, composition is associative. *Proof:* for composable arrows p, q, r of X, form p ; (q ; (r ∘ m)) in the internal hom X^I of ×, with p and q constant. This is a map I × I → X. In I × I the two ways round the square are equal, by the unit laws in each component. The image of this equation is (p ; q) ; r = p ; (q ; r).
- **(b)** Suppose that, for E₀ = ⊤, the family in 6 is the object obtained from E₁ by freely adjoining a point ∗ and an arrow λ : ∗ → h. Then composition is associative. *Proof:* (λ ; m) ; n = λ ; w for a unique w in E₁, since λ is cocartesian. The map that sends λ to an identity shows w = m ; n. The map that sends λ to an arrow q gives the claim.
- **(c)** The usual proofs that m factors through I × I, and that the family in 6 has the form in (b), use associativity of composition.
- **(d)** There are always 2-cells (p ; q) ; r → p ; (q ; r) and back, obtained from composites of squares. It is not known that they are mutually inverse.
- **(e)** Associativity of arrows follows from one more law. For u in X let u↓X have the points (x, r : u → x). An arrow r → r′ of it is a pair [y; μ] of an arrow y : x → x′ of X and a 2-cell μ : r ; y → r′. The law says that for κ : r′ → r″ the composite [y; μ] ; [1; κ] in u↓X is [y; μ ; κ], over the identity path of y. It gives that a cocartesian arrow over an identity is invertible, and from this and 6 one gets associativity by an argument like (b). We can prove the law only up to 2-cells of the hom in both directions, not up to a path.

## Questions

1. **The general statement.** Do 1–10 imply that composition in the objects of 𝒱 is fully coherent? Precisely: let [P] be [P₁] ⊗ … ⊗ [P_k] for globular pasting diagrams P₁, …, P_k, k ≥ 1. Its generators are the cells a₁ ⊗ … ⊗ a_k with a_j a cell of P_j. Are any two parallel cells of [P], that are composites of the generators in the sense of 3, equal whenever they are equal in the strict ω-category that is the Gray tensor product of the free ones on P₁, …, P_k? If not, give a 𝒱 that satisfies 1–10 where this fails.
2. If the answer to 1 is no, which of its instances do follow from 1–10, and what is the least that has to be added to get all of them?

*Fallback, if 1 is out of reach:* the case P = three composable arrows, that is, associativity up to a path. By (a) it is enough that every S ⊗ D² ⊗ T → I is invertible, for all S and T. The parameter is needed on both sides. By (e) the law stated there is enough too.
