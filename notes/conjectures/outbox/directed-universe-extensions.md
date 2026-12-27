# Weighted sums without a bar construction, and the lax alternative

Supplement to [the tests](directed-universe-tests.md) and [the revised closure scheme](directed-universe-closure.md).

## An internal route to T5

The point of the following reduction is to replace a large target of a Kan extension by a small one **before** taking the extension. Only the given diagram and the representables need to land in it.

Write N for cartesian hom of diagrams, and V for a level high enough to contain the diagrams under discussion. Raise the level again for reasoning about V as needed. Use the following representability observation. Given a functor R : Y → X between locally small objects, form the full locus in the pseudo comma of x → Ry consisting of arrows u inducing equivalences

    Y(y,z) → X(x,Rz),    k ↦ u followed by Rk,

for all z. This is an Inv condition over the groupoid of z. The pseudo comma uses Fun(I,X), so its hom over h : x → x′ is the fibre of this comparison at h followed by u′. It is contractible. If there is such a universal arrow at every x over the core, projection to X is an equivalence. Its inverse supplies the left adjoint as a **map**, unit included. Reverse the universal arrow construction for right adjoints. This argument also assembles representing objects of a bifunctor by pulling back the fully faithful Yoneda map, taking a full image and using its core cover. This is how to pass from the pointwise calculations below to maps, without any quotation of variables.

### First obtain the left adjoint

For f : J → B, a diagram on J with total E, put T_B for free cocartesian family and Q = T_J E over B by the target followed by f. Form the pushout of families

    T_B E ← T_B(Q ⊗ I) → T_B Q.

Use the extension of the universal transport comparison and the projection, exactly as in [the checked calculation](../../reviews/kan-families-without-descent-check-2026-12-23.md). A preserving map out is a map E → f*F over J together with a factorization of its comparison through the projection. This is Inv on the comparison. For the pseudo hom calculation take a cartesian test parameter throughout: product with it preserves the pushout, and T_B(W × Z) = W × T_B Z over B. The factorization test then applies to the W-parametrized map, with cylinder W × (Q ⊗ I). Equivalently curry the cartesian parameter into the target family, taking the fibrewise power by W. The comparison in that power is invertible iff its evaluations are invertible. This proves the hom equivalence. The unit is the map supplied by the universal pushout legs. Apply the observation above to restriction. In this paragraph the entire calculation may be made at the larger level.

**Size for small J and B.** The total E is small by the family clause. Q and all three free families have small totals by the comma presentation. Their pushout has small total and its fibres are small by pullback. Thus the result can be classified into U. Work over the core of the input diagram category throughout, using the universal input family there. Nothing here assumes that a family with small point fibres and no specified transport is classified on a directed base.

### Recover all weights and the right adjoint

For b in B the right adjoint to evaluation on [B,V] sends Z to

    K_b Z(t) = Fun(B(t,b), Z).

The functor uses the opposite of B(−,b) and the hom bifunctor. To spell out the double opposite identification, the evaluation map of T4 embeds B fully faithfully into presheaves on Bᵒᵖ with image exactly the representables there, since every point of Bᵒᵖ is covered by r. That image is the definition of the second opposite. A map into K_b Z evaluates at b on the identity. Conversely g : F(b) → Z gives at t the transpose of (x,h) ↦ g(F(h)x). The unit and the naturality square of the original transformation against the universal arrow into b give the inverse comparisons, including at a cartesian parameter. Hence

    Fun((Lan_f W)(b),Z) ≃ N(W, K_b Z ∘ f).

Fix small A and H : A → U. The tempting target [A,U] is large. Instead take the following **one given family** on the small groupoid Core(A)² ⊔ Core(A):

    (a,a′) ↦ A(a,a′),       a ↦ El(Ha).

Its total is small by the family clause. Apply the old classifier construction to this small base and total. The result B₀ and its decoding total are small by the signature scheme applied to the old construction, including its sequence of stages. Classify the decoding into U. The resulting i : B₀ → U is fully faithful by the hom comparisons. Both H and all representables factor through i by the given-family theorem on the corresponding bases. The latter assertion is uniform over Core(A). Thus r : Aᵒᵖ → [A,U] factors through [A,B₀]: pull back the fully faithful inclusion along r, and the projection is fully faithful and hits every point by the core factorizations. Full faithfulness after exponentiation follows by testing transformations with fixed ends, since every diagram landing on the full locus factors uniquely there. Equivalently classify the evaluation family directly over Aᵒᵖ × A. The opposite Aᵒᵖ is itself small by the same definition as in T4 using B₀ and the full image there. The equivalence with the earlier opposite is induced by i.

Take J = Aᵒᵖ, B = [A,B₀], f the lifted r and b the lift of H. Now both J and B are small. T4 identifies B(f−,b) with H under the double opposite identification, including the action on arrows by precomposition. The right side of the last display is therefore the defining hom for W ★ H. The construction works over the core of H since the input family there is obtained by evaluation. Dependence on arbitrary maps follows from representability, independently of the auxiliary B₀: the functor of Z just represented varies contravariantly in W and H by precomposition. Factor it through the full locus of corepresentables by the preceding observation. This proves the weighted sum formula of the tests without requiring an internal bar construction. Small weighted limits are N(V₀,H) for the indicated covariant weight V₀ by cartesian currying.

Finally for f : C → D and H : C → U take the map d ↦ N(D(d,f−),H), using T4 on the diagram category. A map K → this diagram transposes to the coherent family

    K(d) × D(d,fc) → H(c).

Indeed naturality in c is the hom in the diagram category, and naturality in d is the outer transformation. Cartesian currying interchanges these conditions with their joint coherences. Restricting to d = fc and the identity gives Kf → H. Its inverse uses K on the displayed arrow followed by the component at c. The two comparisons are the unit and naturality at that arrow, stable under parameters. This proves the right adjunction as maps. The density and reflective localization arguments in the tests now apply to these sums.

## E. What can be kept lax

For the single coherent structure extending the formulas below see [oriented categories as structures](directed-universe-oriented.md). It gives a finite definition relative to monoidal coefficients, the self-enrichment construction, and a proposed internal derivation of the coherent coefficients in the completed size hierarchy.

Over K = Core(U) take the relative right residual L(a,b), characterized for every Z by

    maps Z → L(a,b)  ≃  maps E_a ⊗ Z → E_b.

Use the family of these last structures over K². Over K³ compose by transposing successive evaluations, first at b then at c. The unit transposes the identity. For an ordered string use the same construction over the corresponding power of K. This gives a scheme of data **in the old theory**. Its universal property is representation with evaluation and compatibility with substitution of a string of evaluations. To check coherence fix the uncurried iterated evaluation with its associativity comparisons. The space of its transposes *with the identification* is contractible. Every parenthesization comes with this identification by the counits. Composites of the identifications give the associativity and unit comparisons, and the space of fillers of each compatible boundary in this contractible fibre is contractible. Use the same argument after change of the tuple by equivalences. This specifies the representable Gray enrichment, up to compatible equivalence. It does not assert the existence of a single kernel object of all enriched categories.

From (U,p) this construction recovers the oriented category on the decoded objects. In the other direction keep evaluation and the distinguished point category. Its hom out of the point recovers each decoding. Represent the subproblem of maps E_a ⊗ Z → E_b factoring with the specified inversion of mixed cells through E_a × Z. This recovers Fun(E_a,E_b) by the product rule. Alternatively apply the given-family classifier to the recovered family over K. This recovers U **with the specified smallness class**. Merely taking the core of every lax hom would discard noninvertible pseudo transformations too.

[The intrinsic comparison](directed-universe-pseudo-part.md#5-a-universal-property-and-its-limit) removes the need to supply the point and the evaluation separately. It identifies the pseudo inclusion on coherent structures and characterizes its image on diagrams. Unrestricted oriented diagrams classify actions, and some fail to come from ordinary diagrams even on a suspension.

**Two obstructions of different dimensions.** In the oriented category take the functors 1 → I selecting the ends, with their walking transformation. For the two maps I → I ⊗ I including the ends of the other coordinate, take the lax transformation furnished by the identity of the square, ordering the coordinates as in the residual. Their interchange is the generating square, noninvertible. The two boundary composites are different in the free directed square (also detected in the strict square with a single noninvertible 2-cell). Interchange in any ordinary ω-category identifies them invertibly. This excludes all object rules demanding the usual whiskerings, independently of size, computation or checking.

One level higher suppose an oriented category O of oriented categories has a point object 1 and satisfies the expected functor-object test O(1,X) ≃ X with **all** cells and their compositions. Every O(1,X) is an ordinary ω-category by the definition of orientation. Taking X to be the preceding oriented category gives the same contradiction. Thus even changing the objects once cannot give a self-classifier with that test. This does not exclude a classifier of ordinary fibres over oriented bases. In the model its appropriate universal property is the oriented Grothendieck construction of the question's GH2–GH3, with comparison-preserving maps distinguished. The enriched data above are the target on small ordinary fibres. A theory taking oriented categories as objects would need directed interchange *inside* each carrier, Gray-enriched free categories in place of free globular categories there, and new rules for maps between those enriched objects. The existing free Gray-enriched category decides the outer pasting problem only. It supplies no decision or gluing theorem for a second directed interchange. The representable scheme avoids this change altogether.

For T1 and T11 one retains the lax external cells and the pseudo maps separately. For T2 the representability test with ⊗ gives exactly the lax hom. T3 and T7–T10, T12 use the same objects and decoded families, so are available by recovery. For T4 the all-lax replacement already fails on I as computed in the tests. For T5 the free cocompletion claim with that Yoneda formula therefore cannot be transferred wholesale. T6 uses the pseudo density theorem. One can retain both by the cartesian restriction. A further illustration is the lax universal evaluation: two independently varying lax transformations admit a functorial composite on their Gray tensor, and the two orders of substitution need not be equivalent. It is expressible by the displayed residuals and cannot be expressed as ordinary internal hom composition of an object with those homs. No independent loss of theorems about these residuals is forced by using the pair (U,p).

## Strength and economy

There is a sharp size calculation in the full classical model, for a set-sized replete collection of small objects in a larger ambient universe. Assume ℕ, binary function spaces, finite set constructions, and totals of all coded families on members. Let κ be the least cardinal absent among discrete members. It exists by the size bound, and κ is uncountable. If λ is a smaller infinite cardinal, 2^λ is represented. If that cardinal were at least κ, choose a subset of size κ and use its characteristic map into the two-element set. The fibre over true is small by finite limits (alternatively sum singleton and empty fibres over the power). Contradiction. Thus κ is strong limit. If it had cofinality μ < κ, choose a cofinal μ-sequence of smaller cardinals. A diagram on the discrete member μ selecting their codes has total of cardinality κ, again impossible. Hence κ is regular. This proves necessity of an inaccessible in this **full external** sense. It is not a proof of a proof-theoretic lower bound for arbitrary realizability or Henkin models. Conversely the proposed model uses just such a bound per level plus ambient room.

For comparison:

* A fixed family, including the singleton family for T10, costs no new closure. The singleton point family satisfies (dua) but fails T8 with a code for ℕ and fails T9 as a universe of propositions. A family consisting of all finite sets admits function spaces and finite dependent sums yet misses the requested infinite seed.
* With ℕ and function closure the iterates in T8 already force at least the beth tower in the total. The old bounded-model argument is [§6 of the size note](../../full-subobjects.md). A strong limit singular bound such as beth-omega allows individual finite products and exponentials of smaller sets. The sequence of iterates over ℕ shows precisely why the total clause fails there. Conversely all countable sets admit countable indexed sums but fail function closure at ℕ. These separate the closure demands, without asserting independence of every syntactic presentation of a signature.
* Duplicating every code by a discrete two-element tag and pulling the universal family back retains choices for objectwise closure (choose tag zero), but fails T1 uniqueness and T2 between different tags. This explains the use of completion or (dua). With effective descent already available, the given-family construction removes the need to postulate directed univalence separately. The revised proposal tests uniqueness on the groupoid and uses its own [gluing row](directed-universe-closure.md#canonicity-for-the-revised-rule). For a raw Γ_U with total operation referring to its **derived** classifier, the [additional gluing argument](directed-universe-gluing.md#the-raw-hypothesis-of-43) uses only coverage of its semantic vertices.
* Separate levels are needed for the uniform next-universe assertion of T3. In the full hierarchy model truncating at the top leaves no next level there. A single bound suffices for T8 and the indicated small truth values. Full images and cell detection are used for the passage from fully faithful and essentially surjective to equivalence and the subobject constructions. No independence results for these old rules are claimed. In particular deriving the small instances of descent from full T1 does not establish that one may discard ambient descent in the proof of T1.

These are separating examples for the new assumptions. Requiring a failed test for every retained old rule would be stronger than justification of a sufficient presentation: the tests themselves include consequences of the old theory, and competing derivations can use different bases.
