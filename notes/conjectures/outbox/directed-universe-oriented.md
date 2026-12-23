# Oriented categories as structures

S139, [question E](directed-universe.md). The proposed object of study is a **map over the simplex category**. Its source encodes strings of objects. Its target encodes ordered Gray tensor products. An ordinary functor between those two ordinary (∞,1)-categories carries all the substitution coherences.

This is a relative construction. In the old theory one can **state** the coefficient data, the structure and its laws. Given a coherent Gray monoidal presentation of the small categories, one can **construct** the oriented universe as an instance. Below I separate that input from the further size assumption needed for the words “all small categories”. In particular I do not use a finite associator-and-pentagon specification as a definition of weak enrichment.

## 1. The coefficient object

Let V be the (∞,1)-category of small ω-categories, functors and equivalences between functors. With [the completed universe](directed-universe-mere-closure.md) take the [2-core](../../k-core-by-classifier.md) of U, meaning keep noninvertible 1-cells and only invertible cells above them. Write |A| for the decoding of A. The core of V is the core of U. Use the inductive convention throughout.

Use as coefficient data a monoidal (∞,1)-category in the following form.

* A cocartesian fibration d : M → Δᵒᵖ of (∞,1)-categories, and an equivalence M₁ ≃ V. The ordinal [n] has n edges and n+1 vertices.
* Inverse data for M_n → Vⁿ induced by the n single-edge inclusions, uniformly over ℕ. In particular M₀ ≃ 1. The power is indexed by the finite set of edges, and the comparison is evaluation on the universal edge of the universal finite ordinal.
* Identify the nullary and binary transports with the unit and the Gray tensor in input order, naturally on V. Use the empty map of edges and the endpoint map [1] → [2] respectively. In the nullary case the ordinal map is the unique [1] → [0]. Use the canonical unit and associativity comparisons when identifying the structure with the intended Gray presentation. Merely identifying a binary functor need not identify an entire monoidal structure.

Equivalently the last item specifies the intended example of a general monoidal coefficient. The construction below works for any such d with the required right residuals. In the Gray case the residual is characterized by

    Map_V(Z, L(A,B)) ≃ Map_V(A ⊗ Z, B).

Here Map_V denotes a **space**. L(A,B) is the code of the whole ω-category of lax transformations. The ordered Gray adjunction gives the displayed equivalence by taking cores, with all Z as tests. The code and the comparison vary over the pair of cores by the smallness of the relative residual. Its evaluation is an arrow of V. At a general ordinal map α : [m] → [n], transport sends a word of length n to the m block products from α(j−1) to α(j). This follows by projecting to each output and factoring its interval map as inclusion of a consecutive interval followed, in the opposite direction, by contraction to one edge. Empty blocks give units. Transport supplies the rebracketing comparisons.

All the conditions on d used as premises are old structure data. Use [the ordinal category](../../directed-classifier.md) and its opposite and [the fibrewise tensor](../../fibrewise-tensor.md) for the binary comparison on V. The latter theorem has exactly the required base restriction. A map V × V → V causes no conflict with the impossibility of the analogous map U × U → U on all higher cells.

## 2. A finite structure over d

For a groupoid X form S_X → Δᵒᵖ with fibre X raised to the set of vertices. Over α as above the transition is restriction of the list along α. An object is (x₀,…,x_n). An arrow to (y₀,…,y_m) over α includes identifications x_{α(j)} ≃ y_j. Repetitions and omissions are allowed. This is the category of elements of the list functor. The list functor is formed by precomposition on the family of discrete vertex sets. Equivalently use the relative function object along the cartesian family of those sets, with constant target X.

A V-enriched precategory on X is

    H : S_X → M   over Δᵒᵖ

taking inert edges to d-cocartesian edges. Inert means that α includes a consecutive interval, possibly of length zero. Test this by the one lift comparison on the family of such edges. The condition on the ordinal map is α(j) = α(0)+j. A triangle over the base is an invertible cell. Use cartesian functor objects for functors of (∞,1)-categories. This is the many-object associative algebra definition of enrichment, with the order chosen for composition first on the left. See [Gepner–Haugseng](https://arxiv.org/abs/1312.3178) for the enriched-category convention and [Gepner–Heine](https://arxiv.org/abs/2510.10504) for the Gray case.

Here is what it contains.

* The value on (x,y) is a hom object H(x,y). On a string it is the list of successive homs by inertness and the Segal equivalence for M.
* Repeating a vertex gives a unit. Taking the endpoints of a triple gives a map H(x,y) ⊗ H(y,z) → H(x,z). The long edge of any string gives its many-input composite.
* Two successive subdivisions and their composite already form a triangle in S_X. Its image compares the corresponding multiplications. At four edges the different triangles are faces of higher simplices. **H is one functor**, so these simplices, with all further compatibilities, belong to the data. There is no induction from a pentagon to an infinite system of laws.

For a complete oriented category impose also

    Inv( Path_X(x,y) → Eq_H(x,y) )   over X × X.

Eq_H is the space of invertible arrows in Core(|H(x,y)|), meaning the full locus of **points** admitting left and right inverses under H-composition, with invertible comparisons to the units. Use the property of admitting inverse data, or the contractible two-sided version. Path_X is the family of paths in the object groupoid and the map transports the identity. This is completeness at the object level. The requirement does not invert any general interchange cell.

For fixed X,d take the fibre of Fun(S_X,M) → Fun(S_X,Δᵒᵖ) at the projection, then the full locus satisfying the indicated tests. Its core is a groupoid of structures. Keeping the whole fibre with its full locus gives maps of algebras over the fixed object list. Allowing a map f : X → Y uses a comparison to the pullback of H′ along S_f. This is different from declaring transformations between individual functors to be 2-cells of an ordinary universe. To collect structures with varying small X, form the relative version over the groupoid of small groupoids, using the universal groupoid family at that level. This last collection needs the corresponding size classifier. A single structure only uses the data above.

## 3. The self-enrichment as an actual functor

Take X = Core(V), or more generally a groupoid with a map a : X → Core(V). Write A_i = a(x_i). We construct H on X. The problem is assembling all arities and all homotopies, even when the mapping spaces are far from discrete.

**Idea.** Over a list of vertices put all chains of actions

    A₀ ⊗ P₁ → A₁,   A₁ ⊗ P₂ → A₂,   …,   A_{n−1} ⊗ P_n → A_n.

Each edge has a terminal choice of P and action, the residual with evaluation. An arrow of lists acts by composing actions in blocks. We need a category in which these block comparisons compose coherently before selecting the terminal choices. The following construction obtains that category directly from M.

### Suffix diagrams

Let J → Δᵒᵖ be the cartesian fibration of **ordinals**, with fibre [n], including its arrows. Its arrows (n,i) → (m,j) over α : [m] → [n] are the inequalities i ≤ α(j). They are cartesian exactly at equality. Define ρ : J → Δᵒᵖ by

    (n,i) ↦ [n−i+1],
    [m−j+1] → [n−i+1] :   0 ↦ 0,    k+1 ↦ α(j+k)−i+1.

The inequality makes this monotone. For a second map β the composite positive-index formula is α(β(l+k))−i+1 for a final marked vertex l. Thus it is a functor including at repetitions and endpoints. The extra first edge stores the current A.

Over S_X build a category T of diagrams. A map W → T above W → S_X consists of a functor

    W ×_{Δᵒᵖ} J → M    over ρ

with the following restrictions.

1. At (w,i) identify the head (the first factor) with A_i. This identification is natural on the arrows cartesian in J, where the first edge is carried to the first edge without change of block. More explicitly, on J's cartesian subcategory the inclusion selecting the first edge commutes with ρ's ordinal maps. Cocartesian transport for this natural family of inclusions gives a head functor to V. Identify it on the indicated pullback with vertex evaluation followed by a.
2. Along each vertical i → i+1, require the comparison on the **remaining tail** after the new head to be an equivalence. The first output uses the former head and the next edge. The rest use single edges. Test their comparisons by the inert projections. There is no condition of invertibility on the action itself.

This is a relative functor object. The domain extension of W by J is allowed since J → Δᵒᵖ is cartesian. Its cartesian subcategory is the cartesian family of vertex sets. The head identification uses that second extension and a pullback of functor objects. The vertical tests can be imposed on objects by a full locus. All bases and values in this diagram calculation have groupoid homs. See [extension by comma](../../extension-by-comma.md) §§1–2 for the allowed extension. In particular the display is an internal prescription with variable n.

There is a functor T → M over Δᵒᵖ given by taking i = 0 and dropping the head. Indeed 0 ≤ α(0) gives a section of J, and restricting ρ to the tail at zero gives exactly α on every arrow. The inclusion of the tail selects vertices 1 through n+1. For any α its composite with the ordinal map of ρ has values α(k)+1, as required.

### Fibres and arrows

Over a fixed string the diagram has successive values

    (A_i, P_{i+1}, …, P_n).

A vertical step is an action and identities on the tail, up to the specified equivalences. This follows by factoring the step through cocartesian transport and using the Segal equivalence in the target fibre. A diagram on a linear ordinal is determined up to contractible choice by its successive arrows. Identifying each tail through the equivalence to the preceding one therefore gives the fibre as the product, over edges i, of

    { P in V,   A_{i−1} ⊗ P → A_i }.

Morphisms in a factor are maps of P with invertible triangles. This is the ordinary comma of A_{i−1} ⊗ (−) with A_i. The identification is by the spine calculation on [n], so also holds with a parameter and at n = 0.

Fix now a base arrow α and vertex identifications, and two strings of actions. Restrict the source diagram along α. At j take its value at α(j) and transport along the map keeping the head and taking the consecutive blocks of the suffix specified by α. This gives a new diagram on [m]. Indeed the cartesian arrows (n,α(j)) → (m,j) form a natural transformation of the two ordinal diagrams, and cocartesian transport in M along a natural transformation is functorial on diagrams. Its vertical steps are the successive composite actions on the blocks. Empty steps are unit actions. For the first and last unused portions no choice of an action in the target is required.

To verify the arrow calculation, pull J back to the walking base arrow. Its cross arrows i → j factor as i → α(j) in the source followed by the cartesian arrow to j. A diagram on this pullback is therefore the two vertical diagrams and a natural comparison on [m] at the cartesian arrows. This is the cartesian Grothendieck construction of one map of ordinals, or its ordinary collage. Factoring the comparison through the cocartesian transports just described leaves precisely a map from the new diagram to the target in the fixed target fibre. The head condition fixes the vertex identifications. The argument uses the universal property of the comparison, so computes the **space** of arrows over the fixed base arrow, including its higher paths.

### Terminal choices

Let Tᵗ be the full locus of fibrewise terminal action chains. A single factor is equivalent by the residual adjunction to V over L(A_{i−1},A_i). Its terminal object is the identity, corresponding to evaluation. Take products to obtain terminal chains over every string. The test can be imposed by invertibility of the adjoint map P_i → L(A_{i−1},A_i), uniformly over the family of edges.

The projection Tᵗ → S_X is essentially surjective. It is fully faithful by the arrow calculation: for **each** base arrow the comparison to the target terminal chain has contractible space of choices. The transported source need not be terminal. Therefore the projection is an equivalence. Compose an inverse with T → M. This is the desired single H. On an inert arrow the transported chain is a consecutive subchain of evaluations and is terminal, so the comparison is an equivalence in the fibre. Dropping the head thus gives a cocartesian arrow as required.

On (A,B,C) the resulting multiplication is the transpose of

    A ⊗ L(A,B) ⊗ L(B,C) → B ⊗ L(B,C) → C.

On a repeated vertex it is the transpose of the unit action. The same calculation on an arbitrary block gives iterated evaluation. The space of these constructions **with the representing action chains** is contractible by the equivalence Tᵗ → S_X. No claim of uniqueness of all algebra structures on the same bare hom objects is involved.

For X = Core(V) and a the identity, an underlying arrow is a point of L(A,B), equivalently a map A → B in V. Composition is the ordinary one by the evaluation formula. Invertible arrows are exactly equivalences in V, hence paths of X. This proves completeness. For a general labelling a the construction gives a precategory, complete precisely when the corresponding comparison on paths is an equivalence.
