# The pseudo part of an oriented category

S139, [question E](directed-universe.md). Let H be an [oriented category](directed-universe-oriented.md) with object groupoid X. **The pseudo part represents cartesian diagrams in H acting by products on every incoming representable H(d,−).** The representables used in this requirement are those of the original H. Equivalently one can [adjoin new sources](#7-a-universal-property-using-only-extensions-of-diagrams) to the diagram carrying all the incoming homs of H. With the homs involving the new sources specified as in §7, the space of extensions of a given diagram is empty or contractible. We need no terminal object, decoding or supply of universal arrows in H.

There is a canonical comparison

    i_H : Q Ps(H) → H

which fixes X and induces equivalences on the cores of the homs. Here Q reads cartesian composition as Gray composition by first projecting the tensor to the product. On maps preserving pseudo families, Ps is right adjoint to Q. Even allowing a different comparison, there is no such right adjoint on arbitrary maps. A three-object example proves this.

This is a paper argument relative to the coherent Gray coefficient V of ω-categories in the inductive setting. The [hom formula](#2-the-hom-formula) takes a product over X, so large object groupoids may require a larger coefficient. A [small detecting family](#5-when-fewer-objects-suffice) avoids that increase. We use the [comparison of operators](directed-universe-pseudo-part.md#3-putting-cartesian-and-gray-composition-in-the-same-category) and the [action argument](directed-universe-pseudo-part.md#what-do-the-other-diagrams-describe) from the universe calculation. We work with precategories until checking completeness. All mapping objects denoted Map are spaces.

## 1. What the diagram must do

Fix a cartesian enrichment K on Y and a map f : Y → X. Given F : QK → H over f, each d in X gives a family Aᵈ_y = H(d,fy) with an action

    H(d,fy) ⊗ K(y,y′) → H(d,fy) ⊗ H(fy,fy′) → H(d,fy′).      (1)

This is a coherent Gray action. On a string prepend d to each suffix of the string of images, use H on those strings and restrict the tail along F. On a map of suffixes retain the new first vertex and use the old ordinal map on the rest. These maps compose, including at repeated vertices.

Ask for a **cartesian action** of K on each Aᵈ together with an identification of its induced Gray action with (1), coherently in d. Concretely a cartesian action uses × in the [chains of actions](directed-universe-oriented.md#suffix-diagrams), with the same heads Aᵈ and tail K. Denote the space of these lifts for F by C(F). The universal property is

    Map_f(K,Ps(H)) ≃ ∑_{F : Map_f(QK,H)} C(F).                (2)

The map to F is postcomposition with i_H after Q. The space C(F) is a proposition. It is inhabited exactly when each (1) factors through the product. In particular a single edge test suffices for all substitution laws. We prove this below. The equivalence is natural in the source, including changes of labels. Taking the sum over f gives the result for varying object maps.

For example a diagram on a full subcategory can fail the test because of a single incoming arrow family from *outside* its set of vertices. The test with d ranging only over the image of f would give a different problem.

## 2. The hom formula

Call z : Z → H(a,b) **pseudo** if for every d the indicated composite admits the dotted factorization

    H(d,a) ⊗ Z ──1⊗z──▶ H(d,a) ⊗ H(a,b) ──comp──▶ H(d,b)
         │                                            ▲
         │ q                                          ┊
         ▼                                            ┊
    H(d,a) × Z ┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┘

The test is on the **second** input. By [(prod)](../../../spec/kernel-summary.md#products-ch-8), precomposition with q is monic on mapping spaces. It imposes inversion of the mixed cells. Thus a lift with its comparison is a property, and it is preserved by precomposition on Z.

Write L(A,B) for the residual representing Map(A ⊗ −,B) and Fun(A,B) for the one representing Map(A × −,B). Form the pullback in V

    P(a,b) ──────────▶ ∏_d Fun(H(d,a),H(d,b))
       │                         │
       │ i                       │ j
       ▼                         ▼
    H(a,b) ──────────▶ ∏_d L(H(d,a),H(d,b)).                  (3)

The bottom map transposes composition. The products are dependent products over the groupoid X, with transport on both occurrences of d. Equivalently maps into a product are sections of the family of mapping spaces. The right map is induced by q, hence monic by the two adjunctions and the test above. This proves that i is monic and represents precisely pseudo parameters, uniformly over X². Monic means monic on spaces of maps from every test. It need not mean fully faithful as a functor of ω-categories.

For groupoid Z the comparison H(d,a) ⊗ Z → H(d,a) × Z is invertible. Consequently i induces an equivalence of cores. Taking the core alone could lose noninvertible cells passing the test.

**Size.** Use a level of V closed under the indicated residuals, pullbacks and products over X. The latter are section objects of families over a groupoid, given by maps over X out of X itself. With parameters W their cone legs have source W × X. This uses the ordinary limit and [extension rules](../../extension-by-comma.md). For a large X and small homs one can use a [common larger coefficient](directed-universe-oriented.md#5-size-and-the-interchange-obstruction). The formula by itself gives no resizing to the original hom level. A small family of detecting objects suffices, as explained in §5.

## 3. Composition and all its coherences

We first form (3) as a pullback of **Gray enrichments** on X. We then prove that the resulting structure has cartesian composition. These are separate steps.

### Limits with fixed vertices

Let M → D be the Gray operators over D = Δᵒᵖ. Limits of diagrams of enrichments on X with identity object maps are computed on homs whenever V has the corresponding limits. We give the argument for the shapes J used here, a groupoid and a cospan.

Use the [relative functor object](directed-universe-operators.md#2-two-relative-function-objects) from D × J to M over D. Write M[J] for it. Over [n] it has J-diagrams in Vⁿ. The constant diagram functor Δ_J : M → M[J] has a right adjoint over D given on each fibre by componentwise limit. To verify this take B over [m] in M[J], put l = lim B in Vᵐ and take the vertical cone Δ_J l → B. For R over [n] and u : [n] → [m] in D the comparison is

    Map_M(R,l) over u  ≃  Map_{Vᵐ}(u_! R,l)
                       ≃  Map_{Fun(J,Vᵐ)}(const(u_! R),B)
                       ≃  Map_{M[J]}(Δ_J R,B) over u.

The last step factors the arrow of diagrams through the constant cocartesian lift of R. Thus the block tensors occur on the **source** side throughout. No tensor has to preserve a pullback.

For coherence take the category of these vertical limit cones, with squares over a common base arrow. It projects equivalently to M[J]. Cones exist, and over a given arrow B → B′ the arrow of apices and the square are a contractible choice by the displayed comparison at B′. Inverting the projection gives the adjoint and the counit. Applying them to diagrams out of S_X gives limits of sections over D by the same adjunction. Inert transport selects a sublist, so preserves the fibre limits. Hence the limit section satisfies the inert condition. This proves the assertion for precategories, before any completeness restriction.

### The three sides of the square

For the family a ↦ H(d,a) let Eᵈ be its Gray self-enrichment on X and Bᵈ its cartesian self-enrichment. Their homs are the individual factors on the bottom and top right of (3). The [terminal chains](directed-universe-oriented.md#3-the-self-enrichment-as-an-actual-functor) work for any family of labels, including repeated labels. They give maps of Gray enrichments

    H → Eᵈ ← Q Bᵈ.                                          (4)

The first comes from the action of H on its row H(d,−) by prepending d as in §1. The second comes from ordinary evaluation after q. More explicitly the action comparison of the [universe calculation](directed-universe-pseudo-part.md#what-do-the-other-diagrams-describe) identifies actions on any given heads with maps into their self-enrichment. The proof compares each action chain to a terminal one by transposing its edge actions. On a block the transpose of the comparison is precisely successive action on its starting head. This only uses the residual adjunction for that family, in either coefficient. It requires no completeness of the self-enrichment and works with the parameter d.

Take products of the right and middle terms of (4) over d and pull back along the resulting map from H. By the limit calculation we obtain a single Gray enrichment P with (3) on each edge. In particular the comparisons to all three corners are coherent on strings.

### Why the pullback is cartesian

Put R = P(a,b), S = P(b,c). Consider the multiplication R ⊗ S → P(a,c). After projection to H it factors through R × S. Indeed **i : S → H(b,c) is pseudo**. Test it at d = a, then restrict the first input along R → H(a,b). After projection to each Bᵈ it also factors, by cartesian composition in Bᵈ and naturality of q.

We must compare these factorizations in the bottom right corner of (3). The pullback cone gives a path there after precomposition by q : R ⊗ S → R × S. Since precomposition is monic on mapping spaces, it induces an equivalence on path spaces between any two lifts. The path therefore lifts uniquely up to contractible choice. The pullback now gives the factorization into P(a,c) itself. This argument uses both projections of (3). Monicity of i alone would not justify descent of the multiplication.

Units and unary maps pass automatically. A longer block contracts by binary steps, by factoring its ordinal map into consecutive contractions. For several outputs project to each output interval by inertness. The [subcategory M_p of operators factoring through products](directed-universe-pseudo-part.md#3-putting-cartesian-and-gray-composition-in-the-same-category) is closed under these composites and contains every comparison between retained arrows. Hence the entire functor S_X → M lands in M_p. Under M_p ≃ M_× it gives Ps(H) with Q Ps(H) ≃ P. No higher coherence is selected from binary equations.

Finally the equivalences on hom cores preserve units and composition of points. They identify the spaces of points admitting two-sided inverses. Thus the object completeness test for Ps(H) is equivalent to that for H.

## 4. Representation and adjunction

Pull back the diagram of §3 along f. This preserves its limits by the edge formula. Mapping QK into it gives the pullback of spaces

    Map_f(QK,P) ─────────▶ ∏_d Map_f(QK,Q Bᵈ)
        │                             │
        ▼                             ▼
    Map_f(QK,H) ─────────▶ ∏_d Map_f(QK,Eᵈ).

Here and below the underlying vertex map of each target comparison is the identity. Q is fully faithful on maps of enrichments. Indeed a transformation between diagrams in M_p has vertical components, which all belong to M_p. Its other arrows are composites with the diagram arrows, and all higher comparisons between the retained arrows are included. This works with space parameters. Thus the top row can be read in the cartesian coefficient. By (4) the fibre over F is precisely the space of cartesian actions lifting (1). This proves (2).

Here is the component test, also useful for arbitrary Gray sources G. The comparison

    Map_f(G,P) → Map_f(G,H)                                 (5)

is monic with image the maps whose hom maps are pseudo. At each word the comparison is monic even against arrows over any ordinal map, since each output tests i on maps out of a block tensor. A transformation through such a monic comparison lifts exactly when each component lifts. For example apply Yoneda in M and pull back the comparison along the given transformation of diagrams of representables. If every component lifts, that pullback projects by a pointwise equivalence to the source diagram. Invert and use full faithfulness of Yoneda. The prescribed triangle makes the lift vertical over D. The same argument on spaces of transformations gives uniqueness, as in the [pointwise proof](directed-universe-pseudo-part.md#5-a-universal-property-and-its-limit). Inertness reduces the components to the edges. Applying this to QK proves the assertions about C(F). It also shows that all the action identifications in (2) are properties once F is given.

**Coreflection.** Say a map H → H′ preserves pseudo families when postcomposition on homs sends every pseudo z to a pseudo family in H′. Equivalently one tests just the universal i : P(a,b) → H(a,b) on each pair. This is a property of components of the mapping space and is closed under composition and identities. Write Or_p for oriented categories with these maps, and Cart for cartesian enrichments, with the same convention on completeness and a common size bound as in §2.

Every family in a cartesian enrichment is pseudo after Q, by its composition law. Hence Ps(QK) ≃ K. The comparison i_H preserves pseudo families by construction. For F out of QK, preservation is equivalent to the edge test, since it suffices to test identity parameters on its homs. We have proved

    Map_Cart(K,Ps(H)) ≃ Map_Or_p(QK,H),       Q ⊣ Ps.

For functoriality, every allowed arrow H → H′ gives a contractible choice of arrow Ps(H) → Ps(H′) with its square over that arrow, by applying (5) to i_H followed by the given arrow. The category of universal arrows projects equivalently to Or_p by this calculation, giving the coherent right adjoint. Conversely, if such a square exists, its hom maps show that the given arrow preserves the universal pseudo families. Thus this is exactly the largest class of maps on which the indicated comparisons can be natural.

## 5. When fewer objects suffice

Call a family of objects D → X detecting if testing d in D implies the full test of §2 for every a,b,Z,z. In (3) and (4) we may then take products just over D. Indeed the resulting hom comparison from the full pullback is an equivalence by the representing property. Equivalently the restricted pullback satisfies the same test at d = a used to prove cartesian composition. This gives a small formula when D and the homs are small.

There is a useful stronger conclusion when every H(d,a) for d in D is retained in full by i_H. Then **i_H is terminal among cartesian enrichments mapping to H over X by equivalences on these rows**. For any such F : QK → H, the composition square at (d,a,b) supplies (1) through the product, using the inverse of K(d,a) → H(d,a) on the first input. Detection and (2) give the unique lift, still an equivalence on those rows. The comparison itself is an object of this problem by the retention assumption.

A row out of d is retained whenever each H(c,d) is a groupoid, since its tensor with any parameter is already a product. In particular this holds for a terminal d. For the [oriented universe](directed-universe-pseudo-part.md#2-detecting-pseudo-cells-by-substitution) the point alone is detecting by transposition of evaluation. This recovers the earlier result, including small homs. Terminality alone does not imply detection, as the next example illustrates.

## 6. No unrestricted right adjoint

Take three discrete labels 0,1,2. Give H terminal endomorphisms, empty backwards homs and

    H(0,1) = I,     H(1,2) = I,     H(0,2) = W = I ⊗ I.

Here I is the walking arrow. Composition on the two forward steps is the identity of the directed square W. The two boundary paths across W are distinct and the generating comparison between them is noninvertible. In particular id_W cannot factor through I × I.

Write E for the discrete pair of endpoints of I. Make two restrictions A and B, leaving H(0,2) intact.

| Structure | 0 → 1 | 1 → 2 | Composition on the two steps |
| --- | --- | --- | --- |
| A | I | E | Include the two horizontal sides |
| B | E | I | Include the two vertical sides |
| C | E | E | Include the four corners |

All three are cartesian, since a groupoid factor suffices. There are maps QC → QA,QB over H. To check the structures on strings, a block with a backwards step has initial tensor, and a nondecreasing block has at most two strict steps. Delete units, then use the indicated map for two steps. Every subdivision gives the same result by the unit comparisons and the restrictions of the square. Empty blocks give identities. The targets I and W have set-valued spaces of maps into them by the [cube calculation](directed-universe-rigidity.md#2-a-cube-passes-its-own-test), and the remaining targets are discrete. The block formula therefore makes all these checks equations in an ordinary category of operators, including for the indicated maps. Completeness follows since only identity points are invertible.

Here Ps(H) is A. The only nontrivial test is on z : Z → H(1,2) at d = 0. If z sends an arrow to the step of I, restriction along that arrow would factor id_W through the product. Conversely if z sends every arrow to an identity, it factors through Core(I) = E by [the core property](../../../spec/kernel-summary.md#the-groupoid-core-ch-6-69), and passes. Thus 0 detects and its row is retained. B is a cartesian substructure whose inclusion fails the test. One may even adjoin a terminal t with H(x,t) = 1 and H(t,x) empty for the old vertices. The extra composites ending at t are unique. The test at t then accepts everything while the obstruction at 0 persists.

**There is no universal cartesian arrow into this H, even with a different domain or comparison.** Suppose e : QK → H were one for all oriented maps out of cartesian sources. The maps from A and B would lift, and the lifts would agree up to equivalence over H on C by uniqueness. Identify their object images along that equivalence. In particular the middle vertex is shared, and transport has constant image on the discrete labels of H. We obtain vertices k₀,k₁,k₂ of K with maps

    I → K(k₀,k₁),      I → K(k₁,k₂)

over the identities of the two copies of I, the first from A and the second from B. Compose in K and apply e. This gives a map I × I → W whose restriction along q is id_W by the composition square for e. This is impossible. The proof works both for fixed labels and for varying labels. It also rules out a greatest cartesian substructure containing both restrictions.

The failure comes from asking two separately allowed families to compose with one another. Formula (2) resolves exactly this conflict by testing the second family against the entire preceding hom of H.

## 7. A universal property using only extensions of diagrams

There is a way to state the result without mentioning actions, pseudo families or the tensor test in the mapping problem. Given F : QK → H over f, ask whether one can **adjoin sources** to the diagram. Take a separate copy of each d in X, even if it already occurs as some fy. Require a cartesian enrichment L on X ⊔ Y and a map g : QL → H over (id,f). Its restriction to Y is identified with (K,F). Require the following on the other homs, writing d⁻ for a new vertex and y⁺ for an old one.

| Pair | Requirement |
| --- | --- |
| d⁻, e⁻ | The hom is a groupoid and g identifies it with Core H(d,e). |
| d⁻, y⁺ | The map to H(d,fy) is an equivalence. |
| y⁺, d⁻ | The hom is empty. |

All identifications of diagrams are taken in the space of structures, so in particular the old diagram is included fully faithfully. The table imposes properties on g. Let Ext(F) be the space of these extensions with the prescribed restriction.

**Extension theorem.** There is a natural equivalence over Map_f(QK,H)

    Map_f(K,Ps(H)) ≃ ∑_{F : Map_f(QK,H)} Ext(F).              (6)

In particular Ext(F) is empty or contractible. Thus over fixed X the pseudo part is terminal among cartesian diagrams admitting this extension. Even a weaker existence test suffices. One can allow any cartesian L, a factorization through L and, for each d, a vertex of L above d inducing equivalences onto all the incoming homs to the diagram. Indeed the composition square of g, with the first input identified by these equivalences, gives (1) through the product. This proves necessity for both tests. The rest of the proof constructs the extension and proves uniqueness for the displayed table.

### A single extension for H

Take two copies of X. Pull H back along the fold to obtain a Gray precategory. Inside it use the following hom subobjects, with rows denoting sources.

                         e⁻                 b⁺
          d⁻        Core H(d,e)            H(d,b)
          a⁺             ∅                 P(a,b)

Denote the resulting cartesian structure by T and its comparison to H by t. Here are the details of its construction.

All four comparisons are monic on mapping spaces. For the empty hom use strictness of the initial object, since any object mapping to ∅ is a retract of its product with ∅. On lower vertices units and composition restrict to cores since products of groupoids are groupoids. An input going from upper to lower gives initial tensor. A block passing from lower to upper has unrestricted target. The remaining case is the upper block, covered by §3. Hence the restricted inputs of every block compose into the indicated subobject.

To see why this gives the whole diagram, take the category of vertical arrows of M with target the given fold diagram, just as for [action chains](directed-universe-pseudo-part.md#what-do-the-other-diagrams-describe). Over each word keep the full locus of arrows equivalent over the target to the list of the specified subobjects. This locus is contractible by monicity. Over each word map the square with prescribed target arrow amounts to lifting its composite on the restricted inputs to the output subobjects. The block check gives existence and monicity gives contractibility. Thus projection to the word category is an equivalence. Take an inverse and read off the sources. On inert arrows the evident restrictions are lifts, so the diagram preserves inert lifts.

For cartesian composition the only new binary case with two possibly directed inputs is

    H(d,a) ⊗ P(a,b) → H(d,b).

It passes by definition of P. With a groupoid input the product comparison is invertible, and the remaining nonempty case is the upper multiplication. Now use M_p as in §3. If H is complete, T is complete since its two layers have unchanged equivalences and no equivalence crosses the layers.

The comparison from QT to the fold diagram is pointwise monic. Thus for an extension g as above there is a contractible choice of map to T over g with the indicated labels. On the upper layer this uses necessity and (5), on the lower layer the groupoid property, and on the other two blocks the table. Apply the pointwise argument of §4 and full faithfulness of Q. On the upper layer the comparison is the lift of F.

### Replacing the upper layer

We need to put K itself in the upper layer, even when the lift K → Ps(H) is far from fully faithful. For any cartesian enrichment B on Y write B⁺ for the enrichment on X ⊔ Y with upper layer B, terminal lower and forward homs, and empty backwards homs. This auxiliary construction uses precategories. Among cartesian precategories with empty backwards homs, maps into B⁺ over fixed labels are precisely maps of the upper restriction into B, as spaces.

To verify this last assertion use the [Segal diagram description](directed-universe-pseudo-part.md#4-the-comparison-on-strings). On words in which lower vertices precede upper ones, take the value of B on the upper suffix, or the terminal object if there is no upper vertex. This is right Kan extension from wholly upper words. The comma of maps to upper words has initial object the restriction to that suffix whenever it exists, since every selection of upper vertices factors through it. Otherwise the comma is empty. Extend to all words by initial values on words with a backwards step. This is left Kan extension since a subsequence of an ordered word is ordered. Both prescriptions satisfy Segal by the product formula. All diagrams under consideration already have initial values on words with a backwards step. The two Kan properties give exactly the asserted equivalence of mapping spaces, including paths.

Put B = f⁎Ps(H) on Y and let T_f be T restricted along (id,f) into the two copies of X. For a lift h : K → B of F form the pullback of cartesian precategories

    L_h = T_f ×_{B⁺} K⁺.

The maps are upper restriction followed by the preceding adjunction, using id_B and h respectively. The limit proof of §3 applies with product in place of tensor. On the upper layer the pullback is B ×_B K ≃ K. On the lower and forward homs it pulls back along the identity of 1, and on the backwards homs all three entries are empty. Projection to T_f and t therefore give the desired extension. Completeness follows for complete H and K by checking each layer separately.

Conversely any extension maps to T_f by the monic comparison above and to K⁺ by its prescribed upper identification. The comparison over B⁺ is exactly the upper triangle by the adjunction for B⁺. With the lift and its identification over F included, this is a contractible choice by (5). Thus the extension maps to L_h over H and the prescribed restriction, uniquely up to contractible choice. This map is an equivalence on each of the four blocks, hence on every word. More explicitly, with h fixed, choices of the arrow to T_f over g and its upper identification with h form the fibre of a map between contractible lift spaces. Choices of the arrow to K⁺ and of the comparison over B⁺ with these upper data are contractible by the two mapping equivalences. This proves contractibility of the space of equivalences to the constructed extension, including its markings. For naturality, given a cartesian map K′ → K over u : Y′ → Y, first restrict an extension L along (id,u). Pull it back over (u⁎K)⁺ along (K′)⁺ → (u⁎K)⁺. On the upper layer this replaces u⁎K by K′ and elsewhere it preserves the required homs. These restrictions compose by pasting pullbacks. Applied to L_h the result is the construction for the composite lift, by the same pasting law. This proves (6).

The extra vertices distinguish retaining **all incoming arrows as arguments** from retaining them as arrows of the pseudo part. In §6 the hom from the new copy of 1 to the old 2 is still I, even though the hom from the old 1 to the old 2 has become E.

## 8. Finite checks

The [finite test](directed-universe-general-pseudo-check.py) replaces both short homs in §6 by n disjoint intervals. For each pair of summands independently use a directed square or a commuting square as a summand of the long hom. Composition is the identity or the product projection on that summand. Consider restrictions keeping all endpoints and the entire long hom, choosing which interval steps to keep on either side. Compare the two mixed boundary paths to test cartesian composition. In these gaunt examples a directed square obstructs passage to the product exactly when both of its steps are present.

For n = 3 the 512 patterns give 32,768 restrictions. Of these 13,009 are cartesian and 5,832 lift to the pseudo part. In every case lifting agrees with the possibility of restoring the full first hom while keeping the chosen second hom. Only the pattern with every square commuting has a greatest cartesian restriction. As an independent count, fixing r first steps and s second steps forces rs squares to commute. For a lift, each second step can be omitted with its column arbitrary or included with its column forced. This gives 2ⁿ(2ⁿ + 1)ⁿ lifts. The computation checks the obstruction and the edge tests, leaving the coherent statements to the proofs above.
