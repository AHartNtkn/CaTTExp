# The oriented universe and its pseudo part

S139, [questions A and E](directed-universe.md#5-the-question). **Use the oriented universe for the mathematics of substitution. Use its pseudo part for classification in the ordinary theory.** There is an intrinsic test for the pseudo part, and it determines which diagrams the latter classifies. In particular the direction of the test matters. Commuting with *all subsequent* lax cells would even discard some ordinary cells out of the point.

This is a paper argument in the inductive setting of [oriented categories as structures](directed-universe-oriented.md). Sections 1–2 give the characterization and recover an ordinary classifier. Sections 3–5 check that the comparison respects the entire structure on strings. This last check uses the coherent Gray coefficient of [the currying construction](directed-universe-currying.md). It is stronger than just recovering equivalent hom objects.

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
