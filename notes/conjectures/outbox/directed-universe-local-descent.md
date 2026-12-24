# Which local presentations can be eliminated?

S139. Work with [literal raw image closure](directed-universe-mere-closure.md#one-change-to-the-closure-rule), with no temporary representatives in its two premises. Use either indexing convention of [the hierarchy note](directed-universe-hierarchy.md). The conclusions here concern admissible inferences using additional **closed** declarations.

* Both generic premises can use arbitrary covers by actual groupoids, including a tower of dependent covers. The result translates back to literal closure, even for a directed middle object.
* In the canonicity proof it suffices to realize the **decoded objects up to equivalence** along a cover. The base terms themselves need not be maps, even locally.
* [Removing dependent local presentations](directed-universe-dependent.md) proposes to realize arbitrary dependencies by induction on their derivations after unfolding. The proof here only needs its one-variable conclusion.
* Without that induction one can remove the local option from the presentation checker altogether if a separate, much narrower inference on closed propositions is retained. This last variant is an extension.

## 1. Elimination in both premises

Write M(t) for membership of a family t over a groupoid S, namely inverse data for the relative image projection onto S. Two facts will be used.

1. If u : Z → S is a cover of groupoids and M(u* t) holds then M(t) holds. By [the relative comparison](directed-universe-mere-closure.md#the-comparison), the representation image pulls back. The factorization of u through this monic image forces it to be all of S. The argument uses the image of u, with no section of u.
2. Suppose a closed groupoid Z comes with u : Z → S and a presentation of the fibre of t at u(z) in the ordinary context z : 1 → Z. Transport it across the pullback comparison. Identity closure for the actual family u* t over Z gives M(u* t). Only this last step uses the generic derivation.

Take b : B → P, q : A → B with P a groupoid and Fib(q). Suppose the first generic derivation can be made after a cover of P and the second after a cover of Core(B), with the point of B given by core inclusion. More precisely, at the generic point of each covering groupoid require an ordinary substitution for the local list over the projected point. The substitution only has to run in this direction. It can even be replaced by a fresh presentation there. The covers and maps are actual closed data.

Use 1 and 2 for b and for the restriction of q to Core(B) separately. This gives

    M(b)             M(q restricted to Core(B)).

Now check the original unmodified diagram. At the generic x : 1 → P pull back the first result to present B_x as a single external slot. At the generic y : 1 → B factor y through Core(B), using the groupoid source 1, and pull back the second result to present A_y the same way. Keep the original fibration data on q. Literal closure gives the requested M(q ; b). Thus at most three ordinary declarations suffice. A cover of the total of q or a chosen representative over B never enters the calculation. In particular applying a groupoid rule to the directed B would have been a typing error.

This eliminates a whole finite sequence of such declarations. Substitute the derived inverse terms for the new proof heads in each later diagram and premise, in order. A tower of actual groupoid covers can be replaced by its composite, since covers compose. If the next cover is given after refinement, compose with the refinement first. No uniform length bound on those finite towers is needed.

## 2. It suffices to realize the decoding

Consider a temporary parameter in the [saturated term model](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only). It asks for a point of the representation groupoid of an object T(z) in the context of a generic z : 1 → Z. Typically T(z) is the fibre of an earlier closed diagram at a term x(z). Suppose there are

* a cover v : Z′ → Z and a genuine family D → Z′,
* a comparison D_w ≃ T(vw) in the context w : 1 → Z′.

There need be no identification of x(vw) with the value of any map. In that point context the original image inverse gives mere membership of T(vw). Transport it to the external slot D_w. Apply **literal identity closure** to D → Z′. The representation projection R_F(D) → Z′ is now a cover. At its generic point the tautological representative of D_w transports to a representative of T(vw). This extends the actual cover and the substitution for the entire preceding list. The extra declaration is closed, so later steps can use it. The induction starts over the original parameter groupoid, or over 1 for readout.

Equivalently it suffices that the term giving the **completed code** agree after refinement with an actual map into the completed core. One direction uses the universal decoding. In the other, the identity instance just proved classifies D over Z′, and uniqueness with the decoding comparison identifies its code at the generic point. In this equivalence one is allowed those auxiliary literal instances.

For example, if a base has the form V × L and its family comes by pullback from V, it suffices to realize the V coordinate. An arbitrary term of type L may be left untouched. For a constant family even that coordinate disappears. Also a term built by applying a known uniformly classified operation to realized inputs can be realized by composing the maps into its parameter object and using its decoding law. An equality of the original tag terms is irrelevant.

For the more general local lists of [the local variant](directed-universe-raw.md#4-a-raw-rule-with-local-presentations), the requested point may be of an arbitrary merely inhabited groupoid. If that groupoid is the fibre of a supplied cover up to equivalence, the same substitution works directly. A supplied family of groupoids with only a generic proof of mere inhabitation needs a uniform cover argument. Section 3 supplies it.

## 3. A derived test for closed monic maps

Let m : P → S be a closed monic map of groupoids. Suppose the ordinary syntax in the declaration prefix supplies a lift of s in the context s : 1 → S. **Literal closure proves that m is invertible.** This is a consequence of the new size scheme, not a citation of a point test from the old kernel. The [current sheet](../../../spec/03-invertibility-markings.md) explicitly excludes general tests at generic points.

Here are details of the relative version of the [tree argument](directed-universe-raw.md#2-a-proposition-detected-by-smallness). Use a completed family D → C at a fixed generation with the point represented. Work with groupoids over S. Take A over S of labels (s,a) with D_a a groupoid and with inverse data for

    P_s × D_a → P_s.

Write E → A for the branch family with fibre D_a. These properties are formed over S × C by relative function objects and inverse tests. Over P the groupoid A is equivalent to the point in that slice. Indeed P ×_S P → P is an equivalence, so the labels there classify contractible groupoids with the contraction property. The point label and univalence give the contraction as a comparison of families.

For X over S let B(X) have fibre the sum over a in A_s of Fun(E_a,X_s). Use the based first signature with carrier X over S, groupoid datum, node B(X) → X over S, map c : P → X over S and a path between c on the first projection and the second projection on P ×_S X over S. These are ordinary signatures. For the source B(X) take a last carrier V with legs V → A and V ×_A E → X and the comparison of the two maps to S. The extension uses the fixed E → A. The comparison ends in the fixed S and its source is the same extension. The pullback P ×_S X is a limit with the varying X in a target. For the groupoid datum use the free-groupoid entries of [the sheet](../../../spec/kernel-summary.md#the-core-ch-6-69) over the images of the universal arrow under X → S, with the specified invertibility in S. Both the underlying inverse witnesses and their compatibility with the prescribed ones are properties. All object coefficients used here are fixed before forming the first structure. No bound on A or S is used.

Write W for this carrier and N for its node. Over P, W and B(W) are contractible by the path entry and the label calculation. Hence B(W) has the same contraction entries and N is a structure map when the node on B(W) is B(N). Uniqueness at W and the node equation give an inverse to N over S, just as in the absolute calculation.

The assumed generic lift gives W_s ≃ 1 in its point context. Identity closure on W → S therefore supplies a completed code **over S**. It gives a section a of A and an equivalence e : a* E ≃ W over S. Write n = N(a,e) for the resulting section of W. Form J over W with fibre

    Fun(Path_{W_s}(w,n_s), P_s).

Its projection j is monic and is invertible after restriction to P. To give the node on J, pull back B(j) followed by N against n over S. There the inverse of N identifies the family of children with (a,e). Thus the children into J, after identification of branch objects, give a map into J over e. Evaluate at the inverse image of n under e. This yields a point of J above n with its path. Apply its function to that path to obtain a map of this pullback into P over S. Transposing along the relative path family gives the node lift. Equip J with the contraction entries over P and use initiality to obtain W → J splitting j up to equivalence. At n this gives a section of P → S, proving the claim. All of these operations use the single based algebra W. No claim that taking a fibre preserves arbitrary initial algebras is needed.

In particular a closed map of groupoids with a generic proof of mere inhabitation of its fibres is a cover. Apply the result to its relative image. This also closes the last case of §2 when the **groupoid of choices itself** is realized by a family over a refinement.

## 4. Isolating what remains

A generic derivation can still give just

    z : 1 → Z  ⊢  x(z) : 1 → C

with C the completed core, without exhibiting a family over any cover of Z. Applying §3 to a supposed graph of x would require precisely the missing closed object over Z × C. Taking a product of the representation fibres over C would require a section of the raw cover. The [discrete presentation](directed-universe-mere-closure.md#one-change-to-the-closure-rule) rules that out in general. This is an obstruction to that proposed proof, not a proof of nonadmissibility. Reapplying §3 while z is still free also fails the closed declaration check.

There is a smaller **alternative scheme** if one wants the unrestricted raw diagrams and the relative readout proof while keeping the literal presentation checker. Allow the following additional closed proof declaration only.

    P a closed proposition, with its subterminality proof
    r₁,…,r_n a finite dependent list of points of earlier representation fibres
    in the preceding point contexts, with the pulled-back membership proofs
    r₁,…,r_n ⊢ p : 1 → P
    ─────────────────────────────────────────────────────────────────────
    append a point of P

The list is restricted to the actual representation projections of the earlier image declarations, including any seed. There is no elimination to a choice of representative or to an arbitrary groupoid. The local variant already derives this rule by the absolute tree applied to P. Conversely the single new proof rule suffices for the readout of [§1 of the raw note](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only). Take the proposition of comparisons at the old observation boundary and abstract the finite witness support as there. No tree, classifier or local presentation is needed for this final step with the new rule.

**Check of the additional proof declaration.** In the full model the finite tower has points successively by the hypotheses and the body supplies P. In the relative gluing proof interpret the earlier prefix first. Each new local parameter can be instantiated at a semantic point of its representation fibre because the earlier glued image projection is invertible. The point includes its syntactic comparison in the enlarged syntax. Interpreting the body gives a semantic point of P. Its image and the prescribed new syntactic proof agree in G(P_s), since G preserves the terminal object and the diagonal equivalence expressing subterminality. This lifts the specified proof in the comma. It is a closed head, so the old constant-cylinder argument applies. The extra proof declarations generate no further representation fibres. The usual finite-support argument therefore still applies to the enlarged system.

This locates a precise fallback. For the covered instances of §§1–3 use literal closure. For general relative canonicity one can keep either the existing local option or just the closed proposition inference. The latter suffices for readout. No implication from that inference to arbitrary local **presentations** is claimed. The separate proof by interpretation goes through §1 and bypasses this fallback.

## 5. Why detection of closed covers is insufficient

Here is a separation of proof strategies. Merely knowing that tests detect all closed covers and monic maps does not suffice to run the induction in §2 for arbitrary operations on the tested points. The example even uses two representation projections of one family. It is **not** a model of the whole syntax with a term violating the rule.

Work externally with groupoids with an action of G of order two, equivalently families over BG. Write A for the free orbit, D for the group of order two acting by transposition on a pair, and BD for its one-object groupoid with trivial G action. Use test objects 1 and T = A × BD and, for this test, require compatibility only along T → 1 and the identities. Points of X at U are equivariant maps U → X, with invertible comparisons. Every underlying point x of X gives a T-point by sending the free orbit to the orbit of x and ignoring BD. Thus:

* If a map lifts every test point up to equivalence, it covers. Evaluate a lift of the preceding T-point at the identity of G and the object of BD. A monic map passing the test is consequently invertible.
* More generally if a relative image contains all test points, it is the whole target. This conclusion tests actual images and does not assert that a cover induces a surjection on the two spaces of test points.

Use raw labels A ⊔ 1. Decode each free label as the point and the last label as the discrete pair, with trivial action on the pair. The representation projection for the point over 1 is A → 1. The representation projection for the pair with its universal monodromy over BD is equivalent to 1 → BD. Indeed its fibre is the two bijections of the pair, interchanged by the loop. The total is contractible. Both projections are covers.

Now take a first representative r. At 1 there is none since A has no fixed point. At T there are representatives. Define an operation on these test points sending **every** such r to the projection T → BD. This respects the stated restriction T → 1 because there are no first representatives at 1. It respects comparisons of r because it is constant at T. A second representative above the resulting point would trivialize the transposition loop. There is none. Thus the list of two choices has empty test space at both tests. A proof into the empty proposition on that list would be vacuous, although the empty proposition is false.

No actual cover W → A can realize this operation, even up to equivalence on the decoded objects. Choose an underlying point of W and the resulting T-point constant in BD. Every genuine family over W restricts there with trivial monodromy around BD. The required pair has nontrivial monodromy. In particular adding more actual refinements will not fix this example.

The [finite calculation](directed-universe-review-check.py) includes a useful diagnostic. Add the endomorphism of T which is the identity on A and sends the loop of BD to the identity. It fixes every T-point of A but changes the prescribed output. The operation immediately fails this naturality test. The example therefore rules out extrapolating from closed image detection alone. A positive proof for the actual syntax can exploit substitution or the bodies of terms. Treating an arbitrary operation on test points as an old term would give a spurious negative answer to question 1.

## Scope of the Rocq work

The [cover factorization proof](../../../rocq/Core/UniverseCoverFactor.v)
constructs inverse data for the projection of a relative image test
through which a cover factors. It uses the ordinary image lift and the
inverse data of the image projection to construct the section. The
diagonal of the test gives the other inverse law. This is the
factorization step in §1. Right cancellation follows in Rocq by applying
the step to the factorization of a covering composite through the image
of its second map. The [composition of covers](../../../rocq/Core/CoverComposition.v)
uses its two applications to the image of the composite and the
restriction of that image along the second map. The [restriction of the image unit](../../../rocq/Core/UniverseImageBaseChange.v)
gives a map from the pullback of the original source into the pullback
of its relative image, with comparisons at both projections.
[Monic cancellation](../../../rocq/Core/MonicCancellation.v) computes
the prescribed projection of the cancellation path. The
[pullback calculation for cones](../../../rocq/Core/PullbackMonic.v)
uses that computation when two cones into a monic leg agree over the new
base. Reconstruction of arbitrary maps into the pullback gives
[stability of monicity under base change](../../../rocq/Core/PullbackMonicMaps.v).
The [composition proof](../../../rocq/Core/MonicComposition.v) computes
the diagonal and projected law of a composite of monic maps.
The [forward image comparison](../../../rocq/Core/UniverseImageRestriction.v)
maps the image formed after pulling back the representation projection
into the pullback of the original image, with its law over the new base.
The [descent derivation for covers](../../../rocq/Core/ImageCoverDescent.v)
uses this forward map. The [triangle form](../../../rocq/Core/ImageCoverDescentTriangle.v)
only requires a map from a covering source to the pulled-back source,
with its triangle over the new base. [Descent for declared representation
projections](../../../rocq/Core/UniverseDeclaredCoverDescent.v) derives both
membership entries given that comparison. Constructing the comparison
from reindexed presentations is still needed for step 1. [Transport back to the original evaluations](../../../rocq/Core/FamilyEvaluationUnrestriction.v)
gives the maps in both evaluation directions and their label triangles.
The corresponding round-trip laws of the representation signature remain to be transported. The inverse comparison for
relative images uses [stability of covers under base change over a
groupoid](../../../rocq/Core/CoverBaseChange.v). With groupoid data on the original relative image, the
[reverse comparison](../../../rocq/Core/RelativeImageReverse.v) applies
this to the original image unit.
[Image change of base](../../../rocq/Core/RelativeImageOverGroupoid.v)
then gives inverse maps and the prescribed paths over the new base.
[Monicity over a groupoid](../../../rocq/Core/MonicGroupoid.v)
supplies the two groupoid witnesses of the original image. The
[relative image unit covers](../../../rocq/Core/RelativeImageCover.v),
as required for that argument. A [finite tower of already realized
covering refinements](../../../rocq/Core/CoverTelescope.v) has a typed
cover as its composite.

The [section signature](../../../rocq/Core/ExtensionSections.v) types
the ordinary last object of sections over a comma extension. Its
universal evaluation and the triangle with the test-domain projection
are typed from the generator substitution. [Restriction of section evaluations](../../../rocq/Core/ExtensionSectionMaps.v)
then gives the evaluation on a test comma and its triangle. Two such
evaluations from the same test map are joined over the family when the
section leg is monic. The last-structure unit also reconstructs the
section map from a full cone. [Evaluating an ordinary section lift](../../../rocq/Core/SectionLiftEvaluationBeta.v)
returns the given evaluation together with its comparison over the fixed
family. For a fixed test map, a path of
evaluations with a compatible comparison of their triangles induces a
[path of section lifts](../../../rocq/Core/SectionConeEvaluationPath.v).
[Monic section legs](../../../rocq/Core/SectionMonicCones.v)
supply this compatibility for any two cones over the same test map.
Their lift comparison has the prescribed path over the base given by
the two lift triangles. Monicity of the section projection uses the [reconstruction of an arbitrary map](../../../rocq/Core/SectionConeReconstruction.v)
from its evaluated lift. The [projected unit law](../../../rocq/Core/SectionReconstructionProjection.v)
computes both paths over the base for a full section cone. Its
application to the specified test triangle gives the
[monic diagonal of the section projection](../../../rocq/Core/SectionProjectionMonic.v).
For cover stability the original cover factors through this projection.
The resulting section evaluates to a section of the restricted image
projection, which gives its inverse by monicity. The
[comma–pullback equivalence](../../../rocq/Core/CommaPullbackEquivalence.v)
is proved over a groupoid. Both round trips have prescribed paths over
each projection, for the [comma](../../../rocq/Core/CommaRoundTripProjection.v)
and the [pullback](../../../rocq/Core/PullbackRoundTripProjection.v). The [map of comma extensions](../../../rocq/Core/CommaMaps.v)
induced by a map of spans specializes to comparing the comma of a
restricted source family with the original comma over the composed
test map.

The tree proof in §3 uses completion to contract the label groupoid over
the monic map and to turn membership of the tree into a code over the
base. Raw labels may have several representatives of the point. The
closed monic test therefore needs a separate raw derivation in a port
that postpones completion. For visible lifts, the simultaneous
interpretation would give a section by translating both the lift and its
triangle. That route depends on proving the interpretation first.
See the [independent reading of the indexed argument](directed-universe-dependent.md#rocq-prerequisites-from-the-independent-reading).

The [identity diagram](../../../rocq/Core/UniverseIdentityDiagram.v)
is typed for a family over a groupoid, and a closed instance with
available names passes the diagram checker at sufficient fuel. A
[pullback of the identity](../../../rocq/Core/IdentityPullback.v) has
inverse data over its base. The [membership transport proof](../../../rocq/Core/UniverseMembershipTransport.v)
transports both witnesses along a path between displayed arrows into
the same base, with the induction comparison used to type the second
witness. The [identity membership proof](../../../rocq/Core/UniverseIdentityMembership.v)
uses this at the right unitor. The
[terminal presentation](../../../rocq/Core/IdentityFibrePresentation.v)
supplies the first fibre premise with an empty slot list. Its comparison
uses the [direct inverse of the pullback projection](../../../rocq/Core/IdentityPullbackDirect.v)
and the two cone triangles. With a literal presentation of the second
fibre, [the identity closure theorem](../../../rocq/Core/UniverseIdentityClosure.v)
derives the two membership witnesses for the original family arrow in
the registry extended by one literal declaration. Their names are
available there when the family arguments have available names.

The three-instance calculation in §1 is a paper reduction with explicit
cover and change-of-base hypotheses. Its formalization must construct the
cover premises, their membership descent, and the resulting finite
extension of the declaration program.
