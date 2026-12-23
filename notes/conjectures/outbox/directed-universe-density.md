# Recovering maps by finite iterated nerves

S139. A proposed internal substitute for the density input in [the oriented construction](directed-universe-oriented.md). Work in the hierarchy of small categories, with ambient room for the categories of diagrams below. All statements are about spaces of functors and their invertible comparisons. The proof uses [Segal reconstruction with specified vertices](../../segal-families-by-modules.md), including its full faithfulness in §4a, and **both** parts of (fill), that is, Whitehead for groupoids and detection on cells. This is an argument for review.

Write V for the underlying (∞,1)-category of small ω-categories. Write N X for its simplicial nerve with vertices Core(X), and Map for the mapping space in V. We need the following two conclusions.

1. Every X is naturally a sequential colimit of objects of bounded dimension, with the dimension varying along the sequence.
2. On each bounded stage the identity is a left Kan extension of a family of shapes made by iterating strings of suspensions. The extension is computed in V.

Together they determine natural transformations between separately cocontinuous functors out of V by restriction. The proof does not infer full faithfulness of a nerve just from conservativity on cells.

## 1. The tower

Use dimension ≤ 0 for groupoids. Recursively, X has dimension ≤ n+1 if its homs have dimension ≤ n. Write V_n for the full locus. This is the hom recursion of [the core construction](../../k-core-by-classifier.md), with the index shifted by one. Write K_n X for the core through dimension n.

Here are details for using the tower with n a variable. They avoid treating an external sequence of theorems as a single diagram. Work with the full loci in V. The successor predicate is formed by testing membership of all homs over the pair of cores. Loci can be iterated by recursion on the space of subobjects of Core(V) in a larger level. Each is replete. Equivalently use recursion on the pair consisting of a predicate and its right adjoint data, as described below. The operations on predicates use only pullback and universal quantification over groupoids, hence act on equivalences of the input data. Dimensions are nested by induction, starting with the homs of a groupoid. They are stable under limits and groupoid-indexed sums: use the hom formula for a limit over fixed endpoints, and for a sum over G use the sum over paths in G of the fibre homs after transport. At zero both assertions concern groupoids.

**Inductive construction.** At zero the right adjoint is Core and the counit is monic. Suppose K_n is right adjoint to inclusion, with monic counit. As an endofunctor on V it preserves limits, by limit closure of V_n. Apply K_n degreewise to N X. This preserves the Segal comparisons and the vertex groupoid. Realize the resulting Segal family **with these vertices** and call the result Z. By Theorems C–E of the linked reconstruction, we have a map Z → X and

    Hom_Z(jx,jy) ≃ K_n Hom_X(x,y),

with the counit as comparison. Indeed these homs are fibres over vertices, hence calculated by limit preservation. The map j : Core(X) → Core(Z) covers. In this particular construction it is an equivalence. It has a retraction from Z → X. On paths between jx and jy the retraction is monic, being the restriction of the monic hom comparison to the equivalences. More explicitly, the inclusion of equivalences into the hom core is a union of components, and the composite into the target hom core is monic. The retraction on paths has a section from j and is therefore invertible. Thus j is fully faithful and covers.

This proves Z has dimension ≤ n+1, and Z → X is monic by applying the core-and-homs test to its diagonal. For W of dimension ≤ n+1 each degree of N W lies in V_n, being a groupoid-indexed sum of finite products of homs. Maps of nerves N W → N X therefore factor uniquely up to contractible choice through K_n N X by the pointwise adjunction on diagrams. Since the vertices of Z are its actual core, this is exactly the universal property of K_{n+1} X. These arguments also show that the counits are compatible with the hom formula, including the comparison to the original hom.

**Functoriality and recursion.** Use the nerve on V with values in Fun(Δᵒᵖ,V). Its assembly is the nerve-with-vertices construction of [§4b](../../segal-families-by-modules.md#4b-in-families-over-an-1-category), taking the full core for the vertices. One can use the category of maps of families preserving the ordinal transports there, with the 2-core taken on both sides. Realization on its image is the inverse equivalence for specified vertices. All statements about the right adjoint above can also be imposed as a single locus: take the object of candidates Z → X in V, with Z in the locus and the mapping-space comparison invertible for every W in the locus. Its fibre of terminal candidates in V_n over X is contractible. Ordinary representing-object assembly gives K_n with its counit, and all choices together form a contractible space. Thus at the recursion step use the graph of the successor predicate with the indicated universal data, whose projection to the allowed input data is an equivalence. The induction never chooses an element of an arbitrary inhabited space.

To see the transitions all at once, use the category of pairs (n,Z) in ℕ_{≤} × V with Z in V_n. Over (n,X) retain an arrow Z → X exhibiting the core at that n. A map to a second such arrow over n ≤ m and X → Y is a commuting square. Its space is contractible since Z belongs to V_m and the target exhibits K_m Y. The projection to ℕ_{≤} × V is an equivalence. This gives the desired diagram without choosing composites along ℕ. The hom formula on the positive tail is an identification of diagrams: for any two stages the comparison is the unique lift over the original hom into the later core. The same holds for the vertex identifications.

## 2. The colimit with the vertices retained

Set L X = colim_n K_n X and write p_X : L X → X. Compute this colimit by realizing the degreewise colimit of the nerves. Here are the two checks required for that assertion.

* The vertices are the fixed groupoid G = Core(X). In degree r the Segal products are over fixed vertices. In the slice over G raised to the r+1 vertices, pull back the r edge families and take their product. Pullback over groupoids preserves colimits and products in this slice preserve colimits separately, by the function object over a groupoid or the fibrewise calculation. For r varying, the same assertion follows by induction, adjoining one more edge at a time. The diagonal ℕ_{≤} → ℕ_{≤}² is final by max. Thus the product of the two sequential colimits is the colimit of the diagonal products. The zero-edge case is the fixed base since the index contracts. This needs no assertion that filtered colimits of arbitrary ω-categories commute with arbitrary finite limits.
* By [Corollary 1 of §4a](../../segal-families-by-modules.md#4a-the-nerve-is-fully-faithful), maps from the realization to Y are maps from that simplicial diagram to N Y. These are compatible maps out of the stages, which are precisely maps from the proposed colimit. The calculation uses the **specified** vertices; it does not assume that completeness passes to a colimit.

Consequently we have a cover j_X : G → Core(L X), with Core(p_X) j_X ≃ id, and

    Hom_{L X}(j_X x,j_X y) ≃ L Hom_X(x,y).

Indeed take the fibre of degree one, drop the first stage by finality and use the hom formula for the tower. Under this equivalence the map to Hom_X is p for the hom object. The map from Core(Hom_X) to the core of the displayed hom is the vertex map j for that hom object. It is induced by the stage K₁ X → L X. In particular it takes an equivalence in X to an equivalence in L X. The assertions hold with parameters by the same calculation in the slices over G².

## 3. Ruling out extra equivalences

A split cover need not be an equivalence. Here the splittings exist also for homs, and this is where Whitehead enters.

For every X and x,y in its core the map on paths induced by j_X is, up to the displayed identifications, the restriction of

    j_H : Core(H) → Core(L H),        H = Hom_X(x,y),

to the components of equivalences. This follows using the functor K₁ X → L X on equivalences; its restriction to the core gives j_X. More precisely this restriction is a pullback along the inclusion of equivalences on the right. One implication is preservation as just proved, the other follows by applying p_X. In particular the path map is a cover since j_H is one. The argument works uniformly for all H, without any decrease-of-dimension assumption.

For detail, say a space map is 0-good if it covers and (r+1)-good if it covers and all its maps on path spaces between source points are r-good. These predicates are stable under pullback by induction, since the path spaces of a pullback are pullbacks with the base path fixed. By simultaneous induction over all X the preceding paragraph proves that j_X is r-good for every r. This is ordinary induction with an internal index: the recursion on predicates can equivalently be replaced by the cover test on the r-fold relative diagonals, as in [the finite-family proof](whitehead-finite-families.md). The relative diagonal of a space map, tested over a pair of source points, is its map on paths, by contraction of one endpoint. Thus these are exactly the successive sphere-lifting tests on spaces. Whitehead, or (fill) on groupoids, makes j_X invertible. A cube in a groupoid is constant up to equivalence, so the groupoid tests suffice.

Now p_X is an equivalence on cores for every X. On the homs at these vertices it is p_H. Induct on the disk dimension simultaneously for all X. The space of (r+1)-cells is the sum over pairs of vertices of the spaces of r-cells of their homs. The core result starts the induction, and the hom calculation gives the successor. By (cells), p_X is invertible. This proves conclusion 1. In particular there was no compactness assumption on a disk mapping into an arbitrary sequential colimit.

## 4. Bounded stages have dense string shapes

Let S be the category of small spaces. Iterate the fully faithful nerve on each successive degree. At dimension zero take V₀ = S. At n+1 take N followed degreewise by the n-fold nerve. This yields a fully faithful functor

    Nⁿ : V_n → Fun((Δᵒᵖ)ⁿ,S).

Indeed N is fully faithful by Theorem E with actual cores, its degrees are in V_n on inputs from V_{n+1}, and postcomposition with a fully faithful functor is fully faithful. This is recursion on functors and their Inv comparisons over the family of finite powers, with the empty power terminal.

For a tuple t of ordinals let P_t represent evaluation at t. Start with 1 on the empty tuple. At ([m],t) take the string of m copies of ΣP_t joined end to end, with the point at m = 0. A map out is a choice of m+1 vertices and m maps P_t → Hom_X(x_{j−1},x_j). This is Map(P_t,(N X)_m): the vertex projection lands in a groupoid and P_t has contractible groupoid reflection. For the latter assertion use induction, since the reflection of a suspension of an object with contractible reflection is the groupoid pushout of two points over a contractible space, and the reflection of the joined string is again contractible. The shape belongs to V_{n+1}: suspension has the given hom between the two distinct endpoints and otherwise only identities and the empty reverse hom. The string is the finite pushout of the suspensions, and V_{n+1} is closed under colimits in V since its inclusion has the right adjoint K_{n+1}. This proves representability, including at the empty string. The ordinal [m] here is the ordinary string of m arrows with its composites, so its inert edges give the Segal comparison used in the calculation.

For uniformity one can take the family of evaluations at all tuples and factor it through the full locus of corepresentables in the functor category, by Yoneda. That supplies all the maps P_t → P_{t′}, with no choice of rebracketing for a map of strings. It identifies the restricted nerve with Nⁿ by the representing comparisons. The family of finite strings itself is obtained by appending one suspension over ℕ, or by the pushout of the m copies with their adjacent endpoints identified.

The canonical cocone of all P_t → X for X in V_n is a colimit. Testing against Y in V_n gives exactly the maps of presheaves Nⁿ X → Nⁿ Y by the category-of-elements formula. To see this formula directly, an element of Nⁿ X is a map P_t → X, and a compatible choice of a point of Nⁿ Y at each such element is a map of the corresponding right fibrations. The test is an equivalence by full faithfulness. Testing against arbitrary Y in V reduces to K_n Y by adjunction. This proves conclusion 2. All indexing categories here are small for small X, using finite products of Δ, the small mapping spaces and the total of their family of elements.

## 5. Consequence for transformations

For any fixed finite arity, write V_nʳ for the simultaneous bounded input category. A separately cocontinuous functor A on Vʳ is the left Kan extension of its values on the tuple shapes of §4 when restricted to V_nʳ, by successive substitution of the colimit formulas. Hence maps from this restriction to another functor B are determined, as a **space**, by maps on the shape diagram. This uses the universal property of the left Kan extension, with B restricted along the shape functor. Full faithfulness of the shape functor itself is unnecessary. The assertion for a variable r is obtained by induction adding one variable, including r = 0.

On Vʳ itself, A is likewise computed from the simultaneous stages by §3 and finality of the finite diagonal. In particular compatible transformations on all V_nʳ determine a transformation uniquely. Explicitly at a tuple X apply the transformations at K_n X, follow by B of the counits and pass out of the colimit. This is natural, since the tower and counits are functorial. On a bounded tuple the tower is eventually constant. Conversely naturality at the counits identifies the reconstructed transformation with the original one on its colimit cocone. These comparisons hold with space parameters. Compatibility here is a limit of spaces, including the homotopies on restriction. In particular a limit of contractible spaces of transformations is contractible.
