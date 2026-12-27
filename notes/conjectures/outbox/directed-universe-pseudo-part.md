# The oriented universe and its pseudo part

S139, [questions A and E](directed-universe.md#5-the-question). **Use the oriented universe for the mathematics of substitution. Use its pseudo part for classification in the ordinary theory.** There is an intrinsic test for the pseudo part, and it determines which diagrams the latter classifies. In particular the direction of the test matters. Commuting with *all subsequent* lax cells would even discard some ordinary cells out of the point.

This is a paper argument in the inductive setting of [oriented categories as structures](directed-universe-oriented.md). Sections 1–2 give the characterization and recover an ordinary classifier. Sections 3–5 check that the comparison respects the entire structure on strings. This last check uses the coherent Gray coefficient of [the currying construction](directed-universe-currying.md). It is stronger than just recovering equivalent hom objects.

For an arbitrary oriented category, [the general pseudo part](directed-universe-general-pseudo.md) represents diagrams acting by products on every incoming representable. The point of the universe reduces this entire test to one object.

## 1. Can we recognize the universe without a decoding?

Fix the monoidal coefficient of small ω-categories V with ordered tensor ⊗. Write Map for its mapping **spaces**, U for an ordinary classifier and H for a complete oriented category on a groupoid X. Write H(a,b) also for the corresponding ω-category. Our order of composition is first a → b, then b → c. Here is a test on H itself.

1. There exists a vertex o with H(a,o) terminal for all a.
2. Set A_a = H(o,a). Require that the transpose of **composition**

       A_a ⊗ H(a,b) → A_b

   be an equivalence H(a,b) → L(A_a,A_b), where L(A,B) represents Z ↦ Map(A ⊗ Z,B).
3. To specify the whole universe at a given size require that the A_a cover the requested class up to equivalence. Without this last condition the test describes a full collection of objects containing the point.

Use the terminal-object and equivalence tests over the indicated groupoids. In 3 the objects compared must have the intended size. With a given family specifying the class one can compare the two membership images in both directions. An object of all size bounds is unnecessary. For the canonical self-enrichment, 1 follows from L(A,1) ≃ 1, and L(1,A) ≃ A identifies the test in 2 with the residual comparison. Its multiplication is iterated evaluation. Thus the canonical example passes the test.

**The vertex is intrinsic.** Any two such vertices have contractible homs in both directions and contractible endomorphism objects. Consequently every arrow between them is invertible and the space of these arrows is contractible. Completeness identifies it with their path space in X. The locus in 1 is therefore contractible when inhabited. No marking or choice of evaluation has to be added to H.

**Univalence of the recovered family.** Evaluating 2 at the unit identifies the underlying space of arrows from a to b with Map(A_a,A_b). The comparison respects identities and composition by the unit and three-input comparison of H on strings beginning with o. Restrict to equivalences. A two-sided inverse lifts and its laws lift by the same comparison of spaces. Completeness now gives

    Path_X(a,b) ≃ Equiv(A_a,A_b).                             (1)

The map is transport of the family A, since this is true at reflexivity by the unit action and hence on paths by induction. Everything varies over X². In particular a choice of labels for a fixed family must be completed if it has extra copies of a code. With 3 for all small categories the map X → Core(V) given by A is an equivalence.

**The comparison is coherent.** There is a direct check that 2 determines the multiplication in *all* arities. In the [suffix construction](directed-universe-oriented.md#suffix-diagrams) send a word with marked vertex i to

    (o, x_i, …, x_n).

An arrow lying over α : [m] → [n] with i ≤ α(j) keeps the new vertex zero and sends k+1 to α(j+k)−i+1. These are precisely the ordinal maps ρ of that construction. They compose by substitution. Applying H therefore gives a section of its category T of action chains with heads A_{x_i}. The head identification along the cartesian arrows and the tail equivalences follow from the corresponding single-edge restrictions. Dropping the head at zero gives H again by inertness. By 2 the section lands in the terminal chains. Since their projection to the word category S_X is an equivalence, H is equivalent as an enriched structure to the self-enrichment on A. This argument applies to a supplied H. It requires no prior identification of its associativity cells with those of the example.

Thus, relative to the coefficient and a size class, this is a recognition theorem for the oriented universe. If one starts with the whole V, comparison with the canonical example uses the equivalence of vertices from (1) and 3. The assertion of uniqueness is with the represented actions, as in the terminal-chain construction.

## 2. Detecting pseudo cells by substitution

For z : Z → H(a,b) let z act on the preceding hom by composition. The following are equivalent.

* Its action on the hom out of o factors through the product,

      A_a ⊗ Z → A_a × Z → A_b.                              (2)

* For every d the corresponding action H(d,a) ⊗ Z → H(d,b) factors through H(d,a) × Z.
* Under test 2 of §1, z comes from a map Z → Fun(A_a,A_b), where Fun denotes the cartesian function object.

The first and third tests are the two adjunctions. The second includes the first. To prove the other implication put D = A_d and R = H(d,a). Given the last leg u of (2), form

    D ⊗ (R × Z) → (D ⊗ R) × Z → A_a × Z → A_b.             (3)

The first arrow projects to R in the tensor and discards D for the projection to Z. The second evaluates the D,R pair. Transpose in D using 2 of §1. After precomposing by R ⊗ Z → R × Z this gives the original action by associativity on (o,d,a,b). To check the composite in (3), its two projections before u are evaluation after discarding Z and projection to Z. These are also the projections of the product comparison after evaluating the first pair. There is no interchange of D with Z.

For any B,C the map

    Map(B × Z,C) → Map(B ⊗ Z,C)

is monic by [(prod)](../../../spec/kernel-summary.md#products-ch-8). Factoring means that the specified mixed cells are invertible, a property including on invertible comparisons. Consequently all these factorizations are unique as spaces with the comparison included. The action in (3) works for the family of all d together. There is no choice of a family of unrelated witnesses at its points.

We have obtained a subobject in the sense of a monic map

    P(a,b) = Fun(A_a,A_b) ↪ H(a,b).                         (4)

It represents precisely the parameters passing the first two tests. It has the same core as the lax hom by testing groupoid parameters, for which the tensor with that parameter is the product. Its cells include noninvertible pseudo transformations. For instance P(o,b) ≃ H(o,b) ≃ A_b. Taking just the core would already destroy the walking arrow at this hom. The inclusion generally fails to be fully faithful as a map of ω-categories. Monicity here refers to the spaces of maps with invertible comparisons.

**The side of the test.** Take A_o = 1, A_a = I and A_b = I ⊗ I. The universal arrow I → H(o,a) passes (2). Follow it by the family I → H(a,b) transposed from the identity of I ⊗ I. Their composite on I ⊗ I is the identity up to the unit comparisons. It cannot factor through I × I since the generating interchange is noninvertible. Thus testing a candidate against arbitrary *following* families would reject that universal arrow. Testing the second family against the preceding one correctly rejects the second family. This is the [walking-square obstruction](directed-universe.md#42-four-obstacles) with the rejected parameter specified.

**Recovery as an object.** Apply the [given-family theorem](../../directed-classifier.md) to A over X. The result U_H with its family E has these homs P(a,b) by transport. The inclusion of labels identifies X with Core(U_H) by (1) and the vertex cover. The point label gives an object o of U_H and the family E is represented by o. Indeed the free family o ↓ U_H maps into E by the unique element at o, and on fibres this is evaluation Fun(1,A_b) → A_b. It is an equivalence of families by the fibre comparison. In particular the ordinary universal fibration itself is recovered, including transport.

For every ordinary base B, maps B → U_H classify the cocartesian families with fibres in the recovered class. On B × I we recover lift-preserving maps, and on B ⊗ I arbitrary maps over B, with the [parameter conventions of T1](directed-universe-tests.md#t1-t2-t11-changing-the-parameter). The different products in this sentence are still necessary. The next question is whether (4) is an inclusion of coherent structures and in what sense it is universal.

## 3. Putting cartesian and Gray composition in the same category

We need to compare two actual diagrams, including their higher cells. Write M for the Gray operators over D = Δᵒᵖ, as in [the construction on colours](directed-universe-currying.md#3-operators-on-the-given-colours). For a word R write T R for its tensor and Π R for its product. There is a natural map

    q_R : T R → Π R

whose projections keep one letter and discard all the others. The empty word gives the unit comparison and a singleton gives the identity. Precomposition with q_R is monic on mapping spaces, uniformly over the word length. At a binary node first use (prod) and then the two smaller comparisons inside the tensor. Tensoring a comparison with a fixed object preserves this monicity test by transposition against the appropriate residual. This proves the assertion by induction starting with the empty and singleton words.

For f over α : [m] → [n] keep in M just the arrows R → S whose component on every block I_j = (α(j−1),α(j)] factors through q on that block. Denote this category by M_p. The chosen-arrows theorem applies. Indeed the comparison for nested blocks satisfies

    T(T R₁,…,T R_k) ──μ──▶ T(R₁ … R_k) ──q──▶ Π(R₁ … R_k)
         │                                             ▲
         │ q                                           │ flatten
         ▼                                             │
    Π(T R₁,…,T R_k) ─────────────Π q──────────────▶ Π(Π R₁,…,Π R_k).

Read the two routes as naturally identified. Project to one retained letter. At a rotation the two routes discard the same other entries by naturality of the associator with respect to the maps to 1 and the unit comparisons on the remaining letter. The unit overlaps are precisely the [marked unit comparisons](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram). Iterating along the normalization gives the claimed path on that projection. Empty products have a unique comparison. Pair in the product of functor categories, using the universal property of the pointwise product. This proves the identity for variable lists as a comparison of functors. The same calculation after discarding unused ends gives closure of the chosen arrows by the actual substitution formula with μ inverse.

Thus M_p has the same fibres as M, and its space over f is

    ∏_j Map(Π(R restricted to I_j), S_j).                   (5)

Composition in (5) substitutes products with the usual flattening. The arrows given by the q's into the block products are cocartesian **in M_p**. Precomposition against any further base map is an equivalence by flattening its consecutive intervals, including empty intervals. Thus we have a cartesian monoidal coefficient. The inclusion M_p → M preserves inert lifts. It generally does not preserve active lifts.

### A concrete cartesian presentation

We give details identifying M_p with the coefficient in which an ordinary nerve takes values. This prevents using mere equality of binary functors to compare two coherent structures.

Use the [relative diagram construction](directed-universe-operators.md#2-two-relative-function-objects) with intervals of vertices in place of subsets of edges. At n take closed intervals [r,s] in [n], ordered by reverse inclusion, including points. Pull [r,s] back along f to [α(r),α(s)]. These operations compose literally. Over D take the cartesian family of these posets. In its relative function object with constant target V take the full locus of diagrams that are products of the single edges on every interval. A point interval has value 1. Denote the result by M_×.

At each n this condition is right Kan extension from the edges. The comma for [r,s] is the discrete list of its edges. Over f an arrow is a map of interval diagrams from the source reindexed by this pullback to the target. By right Kan extension of the target this is exactly (5). The comparison for two such arrows is product flattening by the same projection test. In particular transport uses the same block product functors as M_p.

**Coherence of the identification.** Here is one way to justify passing from those calculations to an equivalence over D, using only the set result already available for V. Fix the product functors b_f on the powers Vⁿ and their ordinary flattening paths. In D × Cat take the labels ([n],Vⁿ) and components of b_f. Each mapping space in this chosen-arrows category is a 1-type. For one output the endomorphism space of the product functor splits into the spaces of transformations from that product to each selected projection. For a selected coordinate, replacing the other inputs by terminal objects has a natural map from the identity. Naturality identifies a transformation to the projection with its restriction at those terminal inputs followed by the product projection. These are inverse comparisons with space parameters. The restricted space is Nat(id_V,id_V), a set by [arity one](directed-universe-currying.md#2-the-arity-induction). The empty product gives a contractible space. Multiply over the outputs.

Both actions therefore give sections in this same category after identifying the fibres. For each action pull back the chosen-arrows map along its classifying functor and take the full image of the specified fibre identifications. Over a base arrow between these labels the lift space is the fibre of a mapping-component inclusion. It is contractible by the indicated identification of the transport. Hence the projection to D is an equivalence, giving the section. This uses [no monicity on objects](directed-universe-coherence-review.md#5-implication-for-the-cartesian-comparison). For M_p use the lifts q, natural in the inputs by naturality of deletion. Its composition comparison is the indicated flattening **with its path**, by the square above and cocartesian factorization. For M_× use the projections of the interval products. At either choice the equations for three arrows hold by the product projections.

For clarity, the [incoming-arrow lemma](directed-universe-representability.md#an-internal-realization-lemma) also identifies two such realizations. Each section with the given comparisons lifts to the category of marked values of that lemma. Take u_a to be its value on each incoming arrow, using the identifications of source labels. For θ use its composition comparison with the identification of the fixed preceding arrow b_h. These are transformations on the incoming-arrow diagrams since the last arrow varies by postcomposition and the section is a functor. At the triple equation the agreement of its composition comparisons with the prescribed ones is used. The category of marked values projects equivalently to D. The two lifts therefore agree over D, with the comparison on objects and arrows obtained by evaluating at the identity marking. Forget and decode. This gives the desired equivalence M_× ≃ M_p compatible with the individual products and projections. No rigidity of natural automorphisms is needed. The set argument here concerns the whole ambient V, before restricting the labels of H.

## 4. The comparison on strings

**Ordinary nerves.** Fix the vertex groupoid X. A cartesian enrichment S_X → M_× specifies a simplicial diagram over the lists of vertices. At a word take the value on its whole interval. For an ordinal map first restrict to [α(0),α(m)] and then use the interval comparison. The whole interval is functorial in this direction since it contains the pullback of the target whole interval. Inertness identifies every subinterval value with the whole value on the corresponding shorter word. The product condition is precisely Segal. Conversely evaluate a Segal diagram on the consecutive subwords, acting on an interval by the restricted ordinal map. These constructions are inverse by inertness, also for maps over fixed vertices. Equivalently one takes totals over the groupoids X raised to the vertex sets to get the usual Segal family. Use ambient room for these totals. This is the family version of [nerve reconstruction](../../segal-families-by-modules.md#4a-the-nerve-is-fully-faithful).

Write Q for the change of coefficients M_× ≃ M_p → M. It lets us regard the ordinary nerve as an oriented structure. In the reverse direction a structure whose block operations all factor through q lands in M_p by the chosen-arrows property. For the latter assertion one can pull the subcategory back along the functor. It contains all the objects and arrows and all higher comparisons between the retained arrows, so the pullback projects equivalently to the domain.

**Identifying the pseudo enrichment.** Apply the terminal-chain construction to the same labels A twice, first with M_p and then with M. In M_p the terminal arrow object on a pair is Fun(A_a,A_b) with cartesian evaluation. The ordinary nerve of U_H is this first terminal-chain construction. To see this, prepend the object o of U_H to each suffix as in §1. Its heads are Hom(o,a) ≃ A_a. The actions by composition are the universal evaluations under the transport comparison of the classifier. Indeed a map out of 1 followed by transport is evaluation of the transported functor, with parameters, by the lift composition law. This identifies the transpose with the given hom comparison. The resulting chains are terminal in the cartesian calculation, proving the assertion on all strings.

Include these chains in the Gray chain category T. Here their actions are cartesian evaluation precomposed by q. There is a coherent comparison to the Gray terminal chains. Explicitly take the category of vertical arrows of T ending at fibrewise terminal chains, with the target restricted by a full locus. Projection to the source is an equivalence. Over each chain there is a contractible choice of terminal target and arrow. Over a map of sources the target map over the same base arrow and the commuting square are contractible choices by [the arrow calculation](directed-universe-oriented.md#fibres-and-arrows). Both composites belong to the contractible space of maps into the terminal chain over that arrow. This proves full faithfulness as well as existence. Invert the projection, drop the heads and use §1. The result is a single map of oriented structures

    ι : Q N(U_H) → H                                       (6)

over X. On a pair its component is exactly (4), by transposition of the action. In particular (6) includes the comparison of all composites and all unit and higher coherences. There was no step inferring this from just a bijection on the individual operations.

## 5. A universal property and its limit

Let K be a cartesian enrichment with vertices Y and let f : Y → X be a map of labels. Use maps of enrichments over f, i.e. maps over the identity of Y into the pullback along f. The comparison (6) induces

    Map_f(K,N(U_H)) → Map_f(QK,H).                          (7)

**Claim.** This is monic and its image consists exactly of the maps F whose individual hom maps

    K(y,y′) → H(fy,fy′)

pass the preceding-action test (2). It is enough to test the single object o of H, whether or not it lies in the image of f.

**Proof.** First work in M. At a word the target comparison is a list of monic maps by (4). It is monic even tested by maps of M over an arbitrary base arrow. Each factor in the test is a space of maps from a tensor into one component, so use (4) at that tensor. Thus the comparison of diagrams is pointwise monic. A transformation factors through such a comparison exactly when its components do, with contractible space of factorizations. For instance apply Yoneda in the target and take the pointwise pullback of the comparison along the transformation in presheaves. At each object of the source the pullback projects equivalently to the given representable, by monicity and the component factorization. Invert this equivalence of diagrams and use full faithfulness. This proof uses ordinary Yoneda in an ambient level. The factorization is over D since the comparison is vertical and the triangle fixes the projection. Inertness reduces the component tests to the individual edges.

For the lift thus obtained, the two diagrams land in M_p. Each new component is vertical, hence belongs to M_p as well. The arrows of its transformation diagram are composites of these with arrows of the endpoint diagrams. Consequently the entire lift and its paths lie in M_p by the chosen-arrows construction. Use the identification in §3 to read this as the left side of (7). This proves the claim.

Two consequences single out the comparison.

* **Largest cartesian part retaining the point homs.** Fix X. For any map QK → H which is an equivalence on K(o,a) → H(o,a) for every a, the test in (7) is automatic. The composition square at (o,a,b) gives precisely (2) after using the inverse of that equivalence on the first input. The lift still has the required equivalences out of o. Thus (6) is terminal among these maps, with morphisms the cartesian enriched maps over H. In particular it is the largest such substructure if the maps are also required to be monic on homs. This is a universal property of the pseudo part using only H and the intrinsic terminal vertex.
* **Which diagrams classify families?** For an ordinary B with small homs take K = N(B) with its actual vertices. By [Theorem E](../../segal-families-by-modules.md#4a-the-nerve-is-fully-faithful), allowing f to vary gives an equivalence of spaces between maps B → U_H and the maps Q N(B) → H passing the test. Combine with §2 to get precisely the classified families, with their identifications. For directed comparisons one applies classification to the cylinder or product base. A path in this space of maps is only an invertible comparison. For a base with larger homs first put both diagrams in a common larger coefficient as in [the size calculation](directed-universe-oriented.md#5-size-and-the-interchange-obstruction).

### What do the other diagrams describe?

There is a positive answer for every oriented source G on Y. Fix f and put A_y = H(o,fy). Define an action on this family to be a section of the [category T of suffix diagrams](directed-universe-oriented.md#suffix-diagrams) for these heads, with its tail diagram identified with G. Concretely its edge operations are

    A_y ⊗ G(y,y′) → A_{y′}.

The section requires compatibility with substitution of strings and insertion of units, including the higher cells. This definition uses G, the family and the coefficient alone. It makes sense before constructing the oriented universe.

**Action property.** The space of such actions is naturally equivalent to Map_f(G,H). For G = Q N(B), the actions in which each displayed operation factors through the product correspond to ordinary classified families by (7).

Here are details for coherence of the first assertion. Over S_Y write H_f for the pullback diagram and form the category J of vertical arrows R → H_f(w) in M at a word w. A map over a word map u is a square whose right side is H_f(u). This is the pullback of the vertical arrow category by the given target section, using M pulled back to S_Y. The terminal comparison of §4 gives a functor T → J by dropping heads. It is an equivalence on each fibre by the product of the residual adjunctions.

For full faithfulness fix a word map u and a tail arrow v : R → S over its ordinal map. Write r and s for the vertical arrows of the endpoints. A lift in J is a path

    H_f(u) r ≃ s v

over that ordinal map. Split this path over the output edges. On each output, transpose against its starting head. On the left the result is the source chain of actions applied successively to that block, by the terminal comparison and iterated evaluation. On the right it is the target action after the corresponding block of v. The path is therefore exactly the comparison of actions in the [arrow calculation for T](directed-universe-oriented.md#fibres-and-arrows). For an empty block the left side is the identity action. Omitted edges have no comparison. This argument is over v and with space parameters, so proves equivalence on the spaces of arrows. Together with the fibre calculation it proves T ≃ J over the tail diagram. Sections of J with source G are exactly transformations G → H_f over D. The construction commutes with changing the list of labels by restriction. This proves the action property.

This gives the oriented universe a classification problem of its own. It also states the limit of that claim. An action has been defined by its compatible operations. Identifying these actions with an independently defined lifting condition for a total oriented category would need a Grothendieck construction.

### Why an ordinary source alone does not suffice

Use the full small example. Take B = ΣI, with two vertices, terminal endomorphisms, empty reverse hom and forward hom I. Send the two vertices to I and I ⊗ I. On the forward hom take the transpose of the identity of I ⊗ I. On the endomorphisms take units. This gives a map Q N(B) → H. Indeed a word with a reverse step has initial tensor, and on a word without one there is at most one forward step. The unit laws therefore check the compatibility on every output block, also for empty intervals.

For the higher coherences in this example, I and I ⊗ I have set-valued spaces of maps into them by [the cube calculation](directed-universe-rigidity.md#2-a-cube-passes-its-own-test). The same holds for the four target residuals by transposition, and for the source homs. The full category of operators on lists of these hom objects consequently has set-valued mapping spaces by the block formula. The diagrams in question land there, so the block equations suffice for a transformation, including coherence. The two vertices of the source have no extra paths. This verifies the example as a map of structures.

The displayed forward map fails (2). By (7) it cannot come from a map B → U_H with the indicated comparison. Its image vertices omit the point, so there is no contradiction with terminality above. In particular (6) is not universal for maps from **all** cartesian sources without the condition on preceding actions. Even the full small example has more oriented diagrams on an ordinary base than classified families via (6).

## 6. Which universe should come first?

For a mathematical account starting from the world of functors and lax cells, start with H, its terminal vertex and the composition test of §1. This singles out the whole oriented example at the chosen size and defines evaluation by composition. The terminal property in §5 derives the ordinary part by a requirement on substitution. In the reverse direction, from U_H with its family reconstruct the labels, take the Gray residuals and use the terminal chains. Section 1 identifies the result with H. Starting from the ordinary classifier instead, (1) and the given-family theorem recover it over the decoded family. These comparisons concern the specified class of fibres. The choice of size is still data.

For the rules of the theory I would keep the ordinary classifier as the object used for diagrams. Three facts bear on that decision.

1. The recognition and recovery just proved are **relative to the coefficient**. The present construction of the coherent Gray coefficient already uses the category of small colours and their decodings. The [relative construction](directed-universe-currying.md#5-a-relative-theorem-without-a-hierarchy) can start with a given family and closure tests. Both routes use the ordinary given-family technology. Logical priority of H as a new axiom does not follow from its mathematical characterization.
2. The comparison (7) has a real restriction. The unrestricted oriented mapping problem cannot simply replace ordinary classification. For Yoneda there is a second distinction, between arbitrary and lift-preserving maps of classified diagrams. The [walking-arrow calculation](directed-universe-tests.md#t4-construct-the-bifunctor-before-currying) shows why the latter are needed even after the objects have been classified correctly.
3. H is a structure in the present theory. Its homs are ordinary ω-categories, whereas its own interchange can be noninvertible. An oriented universe of oriented categories with the same test H(1,B) ≃ B for all B would have to recover this noninvertible interchange in an ordinary hom. The walking square precludes that. Nothing here establishes a Grothendieck theorem on general oriented bases or demands that the kernel change its objects.

So the two roles can be separated cleanly. The oriented universe has a claim to mathematical priority because it recovers the classifier by an intrinsic universal property while retaining arbitrary lax substitution. The smallness rule can continue to supply a family. The ordinary object and the coherent oriented structure are derived from that input, with no extra universe constant.


## 7. Finite checks

The [finite check](directed-universe-pseudo-check.py) enumerates transformations between all functors from I into the strict directed square with generating cell YX → XY. There are 47 lax arrows, of which 38 pass the pseudo test. The nine others choose a cut in each of YX and XY, three choices apiece including the ends. The identity square is among the nine. The test also retains a noninvertible transformation of constant functors. As a check on the count of 38, each identity path contributes one square, each of four length-one paths contributes four and each of two length-two paths contributes nine.

For the interval presentation of §3 the same script checks composition of restrictions and agreement of the surviving product projections on 812,714 intervals of composable pairs through [4]. These calculations test the finite examples and the indexing. They do not verify the higher coherence argument.
