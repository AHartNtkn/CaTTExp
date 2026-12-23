# What the relative classifier gives

Companion to [the rules](directed-universe-answer.md). Test numbers refer to [the request](directed-universe.md). Write V for a larger bound when the object of small categories U must itself be small. In statements in the syntax, local smallness includes the witness over the **groupoid of pairs**, not a metatheoretic list of witnesses at closed points.

## T1, T2, T11. Changing the parameter

Classification already gives the space of diagrams, naturally under pullback by uniqueness. For an arrow between diagrams c,d classify on X ⊗ I relative to its two ends. Effective cylinder descent identifies the answer with a map of total objects over X, without a marking condition. All fibres are small since every vertex comes from an end. For X × I the mixed squares are inverted, so exactly the transport comparisons of the map must be invertible. These are the lift-preserving maps. For equivalences use the walking equivalence or the maximal subgroupoid. The hom calculation at X = 1 with a variable suspension is T2.

Keep the distinction between two sorts of parameters. A map W → Fun(X,U) uses W × X. A W-shaped cell of the right Gray hom uses X ⊗ W. For the former, take families on W × X. For the latter, take families on X ⊗ W. These descriptions are valid even for noninvertible higher cells by classification on the indicated base. For example a W-point of the hom from c to d in Fun(X,U) uses X × ΣW with fixed ends (Σ is the two-vertex suspension). For W = I this includes the modification, with invertible naturality in X. Equivalently compute with a cylinder at X × W, constant end diagrams in W, and mark the X comparisons, leaving W comparisons unrestricted. Indeed the cylinder quotient collapses the W directions at the two ends and interchanges X with the crossing. In total spaces this gives a preserving map W × E_c → E_d over X. This is the parameter convention of [Yoneda §2](../../yoneda-kan-and-quotients.md).

There are two different implications about descent.

* From classification **including the arrow comparison**, pushout descent follows by mapping out of the pushout. Cylinder descent follows by the Gray adjunction, using the arrow comparison at X, also with parameters. For maps of glued objects apply the same argument to transformations with the required comparisons inverted. This gives the small-family versions. For pushouts the vertex cover follows by factoring the two legs into the full image of their joint core image and using the pushout property.
* The proof from (dua) through Cl in the first note already uses effective descent. It cannot justify deleting it. In particular the identification of an arbitrary map over X with a cylinder family is a substantive input. Pointwise transport equivalences by themselves only convert each component to an arrow. They do not in this proof assemble the laxity cells. No independence claim about the remaining kernel rules follows from this dependency.

## T3, T10. Full subobjects

Take the locus in Core(U) where the decoded fibre is equivalent to its n-categorical truncation, tested by Inv of the unit. Take its full image. Equivalently iterate the condition on all homs, starting with propositions (the diagonal is an equivalence) and sets (all paths propositional and all arrows invertible). Use the groupoid reflection unit for the groupoid locus. These are properties, so the full image adds no points. The function object into an n-category is an n-category by the truncation test with parameters, or by computing transformations and their equations pointwise. Thus the hom formula gives an (n+1)-category, with sets and functions at n = 0 and implication at n = −1. Classification restricts by the vertex condition. For F take the component of its code in the core, equivalently the image of 1 there. Its based loops are the equivalences in Fun(F,F) by transport and (eqv). This latter result also follows from the old singleton-family classifier.

For a variance defined by diagrams on X with specified dimensions reversed, use U on that opposite. For finitely many external dimensions use [the iterated opposite construction](../../opposites-and-stabilisation.md). This statement concerns diagrams. For a definition by lifting conditions on an unchanged total object one must also prove the corresponding straightening formula. Simply reversing fibre arrows of a covariant family over an arbitrary base fails. A directed 2-cell of transport functors would reverse direction on opposite fibres. Take the walking 2-cell with source fibre 1, target I and the two endpoints as transports. There is no arrow 0 → 1 in the opposite target. An arbitrary infinite pattern also requires a supplied construction of that duality. No new size classifier is suggested by either issue.

## T4. Construct the bifunctor before currying

Use [the definition of the opposite](../../wanted-rows-second-batch.md#4-the-opposite-category) with U as classifier. For a in Core(C), the free cocartesian family a ↓ C has small fibres by hypothesis. This works at once over Core(C) × C by the relative comma construction. Classify and curry to obtain r : Core(C) → Fun(C,U). Put D equal to its full image. For every parameter W the maps from r(a) to r(b) parametrized by W are preserving maps from W × (a ↓ C) to b ↓ C. Restriction to the identity gives exactly maps W → Hom_C(b,a). The inverse transports the given map along the universal arrow. The unit law gives one inverse comparison and preservation of lifts gives the other, as in the linked Yoneda proof. Composition is precomposition since extension of h sends g to h followed by g. Hence equivalences correspond to equivalences and the core map to the image is an equivalence. This is D = Cᵒᵖ.

Now **restrict evaluation** along D → Fun(C,U). It is already a map D × C → U. Its value at r(a),c is Hom_C(a,c), with precomposition just computed and postcomposition given by the comma lifts. Curry in the other order to get y. This avoids assuming involutivity of an object operation to manufacture a map.

For precision, y(c) is represented on D by r(c). The universal element is the identity in r(c)(c). It gives a preserving map from r(c) ↓ D to the family of evaluation at c. At r(a) this is exactly evaluation of a transformation r(c) → r(a) on the identity at c, the equivalence just proved. The core cover and fibrewise equivalence test give the assertion. For every F restriction at this element now gives

    Hom_{Fun(D,U)}(y(c), F) ≃ F(r(c)).

The inverse at z sends h : r(c) → d to F(h)z. Both comparisons are the unit and transport comparisons, valid with W. Naturality in F is preservation of transport. In c it is precomposition along the arrow r(c′) → r(c) corresponding to c → c′, by the composition calculation. At F = y(c′) the inverse is y on homs. This proves full faithfulness even if C has many objects. It does not imply that all homs between arbitrary large presheaves are small.

**Failure with lax maps.** On I the covariant representable at 0 is constant 1. Take fibres 1 and I with transport selecting 0. A map of total spaces over I from the representable chooses a target b and an arrow 0 → b. The identity and the nonidentity choices are inequivalent and evaluate to the same element at 0. Only the former preserves lifts. This already refutes the analogous formula for all lax transformations of diagrams.

## T5, T6. Specify the weights and the size of the theorem

Use cartesian enrichment, small category-valued weights and pseudo transformations. Here is the enriched argument, with its existence inputs made explicit. Write [A,B] for Fun and N for its hom object. For a small A, homs of [A,U] are small. By T1 they are preserving maps between small totals over A, obtained by imposing Inv on the transport comparison in the relative function object. The smallness certificates use totals and last structures. This works uniformly over the pair of cores.

For a small weight W on Aᵒᵖ and diagram H : A → U the weighted sum is the balanced product W ★ H. One model presentation takes the two-sided bar with strings

    W(a_n) × A(a_{n−1},a_n) × … × A(a₀,a₁) × H(a₀)

summed over the groupoid of vertex tuples. Faces use the two actions and composition, degeneracies the units. Use the coherent nerve, so the interior faces are restrictions of strings, with the two module actions at the ends. Realize in Cat_ω. The result is small. Mapping to Z gives the limit of the curried maps of strings, i.e. coherent pseudo transformations W → [H(−),Z]. Indeed degree zero gives the components, degree one their invertible action comparisons and the remaining simplices their coherences. The same computation after multiplying by a test object gives the hom object since product preserves realization. This is a **model argument** for the weighted sum formula. The corresponding weighted limit of K : A → U with covariant weight V is simply N(V,K) in [A,U], by currying with a constant parameter.

For a cocomplete locally small L define W ★ H by representation of N(W,L(H−,z)) in z. These formulas are natural in the weights and diagrams by the representing property. For small C the weighted sums in P(C) are pointwise, by applying the formula with one further variable and commuting the two limits of coherent comparisons. Yoneda gives W ★ y ≃ W by testing against every presheaf. Thus a functor H : C → L extends by W ↦ W ★ H. It preserves the indicated sums since testing a sum against z converts it to the corresponding limit of homs, twice by the defining formula. Restriction is inverse by Yoneda and density, also on transformations by the same natural comparisons. For f : C → D one obtains

    Lan_f H(d) = D(f−,d) ★ H
    Ran_f H(d) = N(D(d,f−),H).

For the left adjunction, maps from the first formula into K amount to coherent maps D(fc,d) × H(c) → K(d) in both variables. Restriction at identities in d and extension by K give maps H → Kf. For the right adjunction maps out of K amount to coherent maps K(d) × D(d,fc) → H(c), reduced by the other Yoneda formula. These are pseudo adjunctions and hence give units and counits in the ambient theory.

Take presentable to mean a locally small reflective localization L of P(C) for small C with reflector q and fully faithful inclusion j, with small weighted sums computed by reflection. One can additionally require accessibility. For a sum-preserving G : L → M between these objects put R_b(c) = M(Gqy(c),b). Then

    M(GqW,b) ≃ N(W,R_b)

by density. In particular R_b is local since the right side inverts every q-equivalence in W. Explicitly precomposition with the reflection unit of R_b gives a retraction of that unit, and the other composite is the identity by reflection into j q R_b. Hence b ↦ q R_b is right adjoint, naturally by the hom bifunctor. The size assumption on M is essential to this formula. This argument proves the theorem for the given presentations, without an equivalence to an independent accessibility definition.

## T7, T12. Compute the arrows before imposing laws

Let S = U₀. Form the comma of square and identity on S and pull its projection to S × S back along the diagonal. Here square means A ↦ A × A by classification of the product family. The diagonal is essential. The unrestricted comma permits unrelated source and target sets. Adjoin a point by the corresponding pullback for the constant singleton. The two comparisons on an arrow f are

    f(m(x,y)) = m′(fx,fy),     f(e) = e′.

Indeed a square in S between functions has a filler exactly for equality of the composites, uniquely when it exists, since the homs are sets. Pulling back along the diagonal identifies the two side maps, even when A has automorphisms. Take the full locus of associativity and both unit equations, which are propositions. Thus the hom of monoids is the subset of B^A cut out by the two displayed equations. There is no choice of homotopies and no quotient by conjugation. The same finite construction with more operations and equations gives groups and rings.

For a set A take finite lists in A + A, with opposite signs exchanged by an involution. Quotient by the equivalence relation generated by insertion and deletion of adjacent inverse pairs in arbitrary list contexts. Concatenation respects the relation by the contexts, and reversal with sign change does by symmetry of the generators. The empty list is the unit and induction cancelling the middle pair gives both inverse laws. All presentations are small first structures with set truncation. Evaluation of a word in a group extends a function from A, descends by cancellation and is unique by list induction and surjectivity. To assemble a functor, form the object of triples (A,G,u : A → |G|) with this universal property as a full locus. Test bijectivity of the restriction maps for every group by a dependent product of propositions at the larger level. Its projection to S hits every object and over f has exactly one homomorphism extending f followed by the target generator. Hence it is fully faithful and an equivalence. Its inverse followed by projection gives the free functor, with the displayed natural hom bijection. This method only needs pointwise existence over the core. It does not presuppose functoriality of arbitrary first structures on U. Maps from the resulting category of groups have the promised naturality. An arbitrary term depending on a group instance still need only respect equivalences.

## T8, T9. Recursion and separation

Classify Fun(E_a,E_b) over the pair of cores and factor the classifying map through Core(U). For a chosen a iterate its diagonal by the first structure of ℕ. Pull p back along the result. At zero use the initial comparison, at the successor use the recursion comparison followed by the declaration's decoding comparison. They hold over ℕ. No action of the endofunction assignment on arbitrary functors is involved. The family itself has small total by the family clause. The same argument with raw K uses its supplied m and has no need of univalence.

Let Ω be the **core** of the proposition locus. It is a set since equivalences between propositions are propositions. Its points identify iff implications hold both ways. Decode a point by pulling back p. Having a point of the decoding is equivalent to equality with the singleton code. Empty and singleton are distinct by transport. Product, truncated coproduct and truncated total over a small set give meet, join and existential quantification. For a map of small sets use the total over each fibre with its induced predicate. These operations are maps by the declarations over parameter groupoids and the property of being a proposition. No resizing of all large propositions follows.

Here is a direct target for the [premetric presentation](../../sketched-rows-written-out.md#157-the-cauchy-reals-completion-order-and-field-g12). Use rounded lower sets L of rationals valued in Ω, so L(q) iff there merely exists r > q with L(r). Put L ∼_ε M when for every q, L(q) implies M(q−ε) and conversely with L,M exchanged. Symmetry and triangle follow by shifts. All shifts imply equality by rounding and extensionality. The rational a maps to q < a, a short map. For an approximation X put

    L(q) = ∃ δ > 0, X_δ(q+δ).

This is rounded by rounding each witness and is a small truth value. For η,θ positive, X_η(q) implies L(q−η−θ) by choosing δ with 2δ < θ and using closeness at η+δ. Conversely X_δ(q+δ) implies X_η(q−η) by the same closeness, hence X_η(q−η−θ). This proves the required limit law. Initiality gives a map from R. The images of 0 and 1 differ at 1/2. Only the indicated countable existential and rational tests enter this separation proof.
