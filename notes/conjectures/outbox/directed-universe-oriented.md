# Oriented categories as structures

S139, [question E](directed-universe.md). The proposed object of study is a **map over the simplex category**. Its source encodes strings of objects. Its target encodes ordered Gray tensor products. An ordinary functor between those two ordinary (∞,1)-categories carries all the substitution coherences.

For the role of the oriented universe see [the pseudo part](directed-universe-pseudo-part.md). The terminal vertex recovers decoding by composition. The oriented universe classifies coherent Gray actions, and the ordinary universe is terminal among cartesian enrichments mapping to it with the same homs out of that vertex.

For general H see [the pseudo part of an oriented category](directed-universe-general-pseudo.md). It gives a cartesian enrichment with the same vertices and hom cores and a right adjoint on maps preserving pseudo families.

Sections 1–3 work in an old context with monoidal coefficients. Section 4 proposes a derivation of those coefficients from the [completed size hierarchy](directed-universe-mere-closure.md) and the old rules, including (fill). Thus the proposed extra input for “all small categories” is size. The constructions are paper arguments awaiting review.

## 1. The coefficient object

Let V be the (∞,1)-category of small ω-categories, functors and equivalences between functors. With [the completed universe](directed-universe-mere-closure.md) take the [2-core](../../k-core-by-classifier.md) of U, meaning keep noninvertible 1-cells and only invertible cells above them. Write |A| for the decoding of A. The core of V is the core of U. Use the inductive convention throughout.

Use as coefficient data a monoidal (∞,1)-category in the following form.

* A cocartesian fibration d : M → Δᵒᵖ of (∞,1)-categories, and an equivalence M₁ ≃ V. The ordinal [n] has n edges and n+1 vertices.
* Inverse data for M_n → Vⁿ induced by the n single-edge inclusions, uniformly over ℕ. In particular M₀ ≃ 1. The power is indexed by the finite set of edges, and the comparison is evaluation on the universal edge of the universal finite ordinal.
* Identify the nullary and binary transports with the unit and the Gray tensor in input order, naturally on V. Use the unique ordinal map [1] → [0] and the endpoint map [1] → [2] respectively, read in the opposite category. Use the canonical unit and associativity comparisons when identifying the structure with the intended Gray presentation. Merely identifying a binary functor need not identify an entire monoidal structure.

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

This is a relative functor object. Concretely first form the last structure over S_X for the displayed map into M over ρ. Restrict its evaluation to the cartesian subcategory of J and apply the head functor. Pull back along the required vertex diagram in the relative functor object on that subcategory. This attaches the natural identification, including its higher paths. The domain extension of W by J is allowed since J → Δᵒᵖ is cartesian. Its cartesian subcategory is the cartesian family of vertex sets. The head identification uses that second extension and a pullback of functor objects. The vertical tests can be imposed on objects by a full locus. All bases and values in this diagram calculation have groupoid homs. See [extension by comma](../../extension-by-comma.md) §§1–2 for the allowed extension. In particular the display is an internal prescription with variable n.

There is a functor T → M over Δᵒᵖ given by taking i = 0 and dropping the head. Indeed 0 ≤ α(0) gives a section of J, and restricting ρ to the tail at zero gives exactly α on every arrow. The inclusion of the tail selects vertices 1 through n+1. For any α its composite with the ordinal map of ρ has values α(k)+1, as required.

For example, the string (A,B,C) gives a diagram in M

    (A,P,Q) → (B,Q) → (C).

The first map acts by A ⊗ P → B and carries Q through unchanged. The second acts by B ⊗ Q → C. Restricting to the endpoints gives (A,P ⊗ Q) → (C). This is where the order of tensor factors matters. The [ordinal check](directed-universe-oriented-check.py) exhausts the indexing formulas through [4], including the head and tail restrictions, identities, repetitions and composition. It checks 4,950 marked arrows and 1,991,640 composable pairs. It does not test any claim about higher categories.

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

## 4. How much of the coefficient object has to be given?

### Construct the action on the colours

[Currying one variable](directed-universe-currying.md) shows that the natural endomorphisms of every tensor power on V form a set. The simultaneous claim compares folds starting at two arbitrary cubes. Transposing the first input gives a diagram of residuals. Mapping individual cubes into those residuals returns the preceding arity by Yoneda. Segal reconstruction and convergence of finite-dimensional cores transfer the set condition back to the residual diagrams. This avoids both the density of a category of tests and the proof that every self-equivalence fixes the generators.

Normalize the block expressions using the natural unitors and associator with the [marked comparison cells](directed-universe-representability.md#2-natural-comparisons). The set condition allows the [incoming-arrow lemma](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram) to turn the resulting comparison paths and their equations into a single diagram on Δᵒᵖ. Decoding gives M. Its [mapping and composition formulas](directed-universe-currying.md#3-operators-on-the-given-colours) recover the multimap rows and permit restriction to any given family of small colours.

### Alternative via operators on tests

[The operators as maps of families of tests](directed-universe-operators.md) constructs a category O over Δᵒᵖ before asking for a coherent tensor on V. Take finite Gray cubes as tests. A colour A is represented by the presheaf T ↦ Map(T,A). On a single output the operations are natural maps

    ∏_j Map(T_j,A_j) → Map(⊗_j T_j,Y).

Two relative function objects supply composition. The first uses inverse images of subsets of edges and products of spaces. The second varies the tests covariantly in blocks. This puts the order of tensor in the test category, where the pair and unit comparisons take values in sets of maps. Substitution is composition in an existing category.

Reconstructing each colour from its cube probes identifies the operations with the original multimaps. The elementary universal operations then give cocartesian lifts by [the representability argument](directed-universe-representability.md#6-the-direct-theorem-for-an-internal-multicategory). This gives M = O. There is no test on natural automorphisms of the tensor on V. Reconstruction is the density step, already required to recover unary maps by this method. [The relative form](directed-universe-operators.md#8-a-relative-theorem-on-the-universe-free-sheet) uses just a given family with the two indicated tests in an old context.

### Alternative via rigidity

We can also build the simplicial diagram by selecting components of ordinary functor objects. The key is to prove that the permitted components are contractible. This will supply all the coherence data at once.

For an ordinal map α : [m] → [n] let

    B_α : Vⁿ → Vᵐ

be the block functor, using a fixed bracketing. Denote the single-output tensor on r variables by T_r. Use the point for zero inputs and the identity for one. These are functors on the (∞,1)-category V. To form the binary one, apply [Theorem T](../../fibrewise-tensor.md) to the two tautological families over V and classify the result on V². Its fibres are small by tensor closure on the core and its diagram factors through V because the base has groupoid homs. The same construction gives a functor with any fixed number of inputs.

Here are the precise two checks for the reduction.

* **Block comparison.** There are equivalences of functors B_id ≃ id and B_β B_α ≃ B_{αβ} for successive ordinal maps, merely, uniformly over the discrete parameters. These are the unit and reassociation comparisons. No coherence among choices is required. One needs comparisons natural for all functors of the inputs, beyond comparisons on their cores.
* **Rigidity.** The groupoid of natural self-equivalences of T_r as a functor Vʳ → V is contractible, uniformly in r. One map to test is the identity section into this groupoid over ℕ. Equivalently use loops at T_r in Core(Fun(Vʳ,V)).

The arities can be assembled by recursion over ℕ on the family of functor objects Fun(Vʳ,V). Append the last argument by the binary tensor. This step is a map between successive fibres by the ordinary cartesian functor operations, and a section is obtained by indexed recursion. The powers use the family of edge sets. Applying the resulting T to each indicated block gives B. A block comparison follows from natural binary unitors and a natural ternary associator by induction on the length of the appended list, then on the list of blocks. Keep the comparisons as paths until the induction is finished, or eliminate mere existence into mere existence at each step. This explains the uniformity required of the input. Both checks are ordinary statements in the proposed hierarchy.

**Proposition.** These checks give M inside the theory with the size classifier.

First, every B_α has contractible space of self-equivalences. For each output component restrict to its block of arguments. Extension back along the projection does not add automorphisms. Indeed insert the terminal category in each unused slot to give a section of the projection. The natural map from any tuple to this replacement is the identity on the block. Naturality along this map identifies a transformation with the extension of its restriction, also in families. Apply rigidity to the remaining inputs and take the product over outputs. This includes the constant unit blocks and the empty output. The component of B_α in the core of the functor object is therefore contractible.

Now use [Theorem A of objects from homs](../../objects-from-homs.md) in

    Δᵒᵖ × Cat,

with Cat the underlying (∞,1)-category of categories of sufficient size. One may take a larger 2-core and restrict to the needed categories, or just use the 2-core of the classifier of the given family Vⁿ. The object labels are n ↦ ([n],Vⁿ). Keep over α the maps merely equivalent to B_α. This is a monic family of allowed maps and the block comparison gives its closure under identity and composition. Theorem A supplies a category with these homs and a functor to the product. Its projection to Δᵒᵖ is fully faithful by the contractibility just proved, and hits all objects. Invert that projection and take the second coordinate. Pull the decoding back along the result. This is M → Δᵒᵖ, with all reindexings coherent. The single-edge block projections give its Segal comparison. In particular the associativity paths supplied by composition agree with the intended ones whenever specified, by the same rigidity. ∎

**Direct approach.** [Keeping the universal multimap](directed-universe-representability.md) gives the natural pentagon and triangle directly. Its §5 weakens rigidity to set-valued natural automorphism spaces by realizing the comparisons on incoming arrows. Its §6 is the last step of the operator construction above. Neither construction for all of V has yet eliminated reconstruction by the tower.

### Verifying the checks internally

1. [Block comparisons](directed-universe-blocks.md) constructs a single family over V³ mapping by fibrewise equivalences to both bracketings. Its pushout imposes the transport comparisons in each slot with all other inputs present. This proves naturality on the directed base, including maps between inequivalent objects. The same construction gives unitors and comparison after change of base.
2. [Recovery by iterated nerves](directed-universe-density.md) expresses each category as the sequential colimit of its finite-dimensional cores. The proof uses Segal realization with specified vertices. The potential extra paths in the realized core are controlled by applying the same comparison to all homs and then using Whitehead. At each bounded stage an iterated nerve gives a colimit by strings of suspensions.
3. [Rigidity of the ordered tensor](directed-universe-rigidity.md) shows that the string shapes are retracts of cubes. The tensor on cube tuples has set-valued spaces of maps into it, and each component of a natural endomorphism is forced by its faces. The colimit calculation then gives contractibility of **all** natural endomorphisms. In particular there are no higher choices of compatibility invisible on the components.

Together these arguments supply the checks of the proposition. The order matters. The proofs use the fibrewise binary functor, the ordered residuals and comparisons for fixed words before the monoidal diagram has been built. The action-chain construction of §3 can now be applied to the result.

**Comparison with the model.** In the inductive model the [monoidal Gray product](https://arxiv.org/abs/2311.00205) gives the block comparisons. [Campion's density theorem](https://arxiv.org/abs/2209.09376) gives a shorter route to rigidity. By separate cocontinuity, substitute the canonical cube colimit in each variable. The resulting left Kan extension along the full inclusion of cube tuples identifies transformation spaces with those on cubes. Apply the boundary argument of the rigidity note directly there. The internal proof uses the tower in place of this density theorem. The sheet's test detecting equivalences on cubes alone would not justify such a restriction of transformation spaces.

## 5. Size and the interchange obstruction

For a fixed index i, V_i and M_i concern i-small categories. The hom L(A,B) is i-small, while the object groupoid Core(V_i) generally lives at i+1. Thus the oriented universe is a **large structure with small homs**. To include it among structures with small object groupoids as well, go up a level and use the monoidal inclusion of the smaller coefficients. For the block construction the required comparison follows from change of base. A fixed coefficient and a fixed groupoid of labels already suffice to state and use a single instance. The old universe-free kernel has no closed object of all small categories supplied by this argument.

For the action on the colours, construct both levels as full loci of lists in a common ambient coefficient, as in [the restriction argument](directed-universe-currying.md#3-operators-on-the-given-colours). The two inclusions preserve the same cocartesian lifts. This gives compatible coefficients without any rigidity test.

For the alternative via operators on tests use the same cube family and its comparisons at both levels. Work in the larger presheaf operator category. Inclusion of the smaller spaces is fully faithful and preserves finite products. Postcomposition therefore embeds the smaller operators fully faithfully by their mapping formula. The smaller colours form a full locus of the larger ones, since the decoding identification gives the same presheaf on cubes. The elementary lifts stay cocartesian even against larger targets. Indeed their test formulas are the same pairing or empty map and the pair and unit rows apply at every target. This gives a coherent monoidal inclusion over Δᵒᵖ directly. In particular the smaller completeness comparison still tests exactly the same equivalences.

For the alternative via rigidity, changing levels as a **monoidal** map requires coherent compatibility. Let u : V_i → V_{i+1} be the fully faithful inclusion with its decoding identification. Pull the upper universal input families back along u. They are equivalent to the lower ones by that identification. By [change of base for J](directed-universe-blocks.md#3-passing-to-code-functors), the upper binary family pulled back to V_i² and the lower binary family are therefore equivalent over V_i². Classify both at the upper level to get the natural comparison τ_{i+1}(u,u) ≃ u τ_i. The unit is the same point at both levels. Whisker the comparison along successive folds starting at this unit to obtain the block comparisons over every ordinal map. In the construction of §4 use the category of arrows of Cat in place of Cat, with labels V_iⁿ → V_{i+1}ⁿ. Over α use the two prescribed block components and a commuting equivalence. The two components are contractible by rigidity. The space of commuting equivalences is contractible when inhabited, by full faithfulness of the inclusion and rigidity on the smaller input. Closure follows by pasting. This gives the required coherent map. For inert projections the comparison is the ordinary projection comparison by uniqueness, so postcomposition takes inert-preserving structures to inert-preserving structures. The spaces testing completeness are unchanged by the decoding identification.

Finally, morphisms of M and S_X are composed with ordinary invertible interchange. The two-variable action in the structure instead has domain L(A,B) ⊗ L(B,C). The mixed generator in this domain is still directed. For the walking square its evaluation is the noninvertible generating interchange. There is no induced requirement that action descend through the cartesian product. Thus an ordinary object of **descriptions** of oriented categories can have the oriented universe as a point. It does not follow that its own hom at two such points is the oriented category of all functors and lax cells. In particular the earlier obstruction from evaluating such a putative hom at the point still applies.

The [earlier account of the lax side](directed-universe-extensions.md#e-what-can-be-kept-lax) gives the hom formula and the external substitution operations. The new content here is the one functor of strings and the construction of that functor by a terminal choice in an ordinary internal category.
