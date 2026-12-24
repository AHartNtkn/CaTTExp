# First and last structures indexed by a groupoid

S139. This note treats the signature step of an admissibility argument. It concerns fixed external finite derivations, with no syntax object in the theory. Use the [signature grammar](../../../spec/kernel-summary.md#signatures), the [determination and composition lemmas](../../../spec/kernel-summary.md#the-rule) and the [extension calculation](../../extension-by-comma.md). No size assumption is needed in this step.

## 1. Statement of the step

Work over an arbitrary old prefix. For a groupoid S use families X → S, with maps and cells over S. All such notation abbreviates old telescopes. For example a map has a commuting triangle of type ≡. For a cell attach the comparison of its projection with the prescribed base cell with the earlier triangles inserted. Work with paths between these data, including the comparisons, at every dimension needed. Write u* for pullback along a map of groupoids u : R → S.

The inductive input is a signature with its **earlier terms** already interpreted on families. Require comparisons carrying those terms to the interpretation on pullback, with their boundaries, also on the prefix of the signature where a term occurs. Include the comparisons for substitutions there. Thus far we make no hypothesis about formation of a universal structure for this signature.

The assertion is that its first or last structure can be made by the old rule on totals, that the result is preserved by u*, and that the same holds for the lift and unit with their comparisons. For a covariant expression in surrounding sorts the resulting total is again a covariant expression. The assertion includes first carriers over a varying base B → S which is fixed relative to the signature being formed. At a point it compares to the ordinary signature with all data restricted. The point may be a variable in the prefix. Uniformity in u is essential here.

Throughout, an equivalence of telescopes means substitutions both ways and identifications of their composites with the identities, in dependency order. Such a calculation transports cells at fixed boundaries. One first transports the boundary, then the new entry. This is [cylinder induction](../../../spec/kernel-summary.md#invertible-cells) on finite contexts. A comparison of spaces below uses the corresponding maps in variable contexts, including their identifications, never an inference that a bijection on closed terms produces a rule.

## 2. Writing the entries

For a list of families put

    T_S(X₁,…,X_n) = S ×_{Sⁿ} (X₁ ⊗ … ⊗ X_n).

Use projection to each label by deletion, and the diagonal on the left. For the empty list take S. Repeated application of [Lemma 1 about pullback of a tensor](../../fibrewise-tensor.md#1-pulling-a-tensor-back-along-one-factor) and its mirror gives the base change comparison and the substitution comparisons. Indeed changing a single base in a tensor uses a pullback of a map between groupoids, hence a fibration with groupoid fibres of both variances. For a simultaneous change first use independent copies of the new base and then restrict along its diagonal. Nested blocks are treated the same way. The marked triangles are obtained by projecting to each factor of the label product. A fixed disk at a gap is a constant family, so a cell with its prescribed faces can be treated by inserting that disk before making the operation calculation, by [(shape)](../../../spec/kernel-summary.md#the-rule).

**First.** Use a carrier over S, or a carrier over the total B for a sort originally over B in the family. An operation starts from the displayed T_S and ends in that carrier over the specified map. For a based carrier use the map into B. Its triangle over S is already part of the given label map and the composite triangle. Duplicating it with its identification adds a contractible pair. This applies also at cells with their prescribed projections. The source is covariant, made by a tensor in open positions and a limit with fixed label objects. The projections to S in the pullback are terms, as permitted in the ends. For a general signature used by (nat), give each carrier its projection and write both source and target as totals, with the comparison over S.

**Last.** Give the carrier X a leg to S. In the distinguished position the total Y is X or its indicated extension. If the extension uses an earlier X → P over S and fixed N → P, use the ordinary comma of totals. Test with W. The two legs give maps to S and the comma arrow gives a path ρ between them, since S is a groupoid. In the order N to X write the two maps as n and x. The extra data for the indexed comma are

    s : W → S,    b : x ≡ s,    a : n ≡ s,    a ≡ ρ ; b.

Contract s,b and then a with its comparison. Reverse ρ for the other order. These calculations have parameters and keep the projected arrow with its comparison. They apply at either gap. This identifies the total with the indexed comma. For the earlier unary operation use the actual leg X → P as entry, followed by its label triangle, so the extension is literally available.

One cannot use a general pullback of a tensor as a last source. Here is an expansion avoiding that problem. Write the list as K⃗,Y,K⃗′ with every K fixed. Put D = Sⁿ, δ : S → D the diagonal, and for the total target F over S form δ_* F over D. It is the last object of legs

    W → D,      W ×_D S → F over S.

The second leg uses an extension by a fixed groupoid, and the comparison ends in S. F occurs only in a target. Now a map from T_S to F over S is equivalently an ordinary multimap

    (K⃗, Y, K⃗′ ▸ δ_* F)

over the map to D. Include its comparison to the D projection. This is the displayed last universal property at the ordinary tensor of the whole list, followed by tensor transposition. It is linear in the distinguished slot. With a cell use the additional shape input at its original gap and keep the faces. The projection to D ignores the shape. Equivalently take the fibre of the transposition on the diagrams of a disk over the already translated boundary. For a path take paths of the transposition on the earlier data, keeping their faces. The face comparisons are entries with the same distinguished slot and fixed inputs. Transposition is natural under precomposition in Y and postcomposition in F, by applying evaluation, with parameters, to both routes. The inverse law is uniqueness with that specified evaluation. This handles a variable fixed factor K → S even when it is far from a constant family.

**Caution about changing S.** Keep this transposition local to the construction of a signature. To restrict a last entry first evaluate it on T_S, pull back the evaluated map over S, identify the new source with T_R and transpose afresh. The same applies to its squares. In general

    (uⁿ)* δ_{S*} F  ≄  δ_{R*} u* F.

For S a point, R a discrete pair, n = 2 and F a discrete pair, the left side is a pair off the diagonal and the right side is terminal there. No comparison of these two objects is needed. The [finite test](directed-universe-review-check.py) detects this failure and checks the evaluation procedure on composable changes, including empty bases, empty fibres and nullary operations.

These expansions preserve the outside variance test under nesting. In a nested first signature an outer carrier occurs in a source, including inside the tensor and its pullback. In a nested last signature it can occur in the target F of the displayed last object. The factors beside Y and the objects of its extension were fixed for the enclosing signatures, so their totals are fixed too. Maps selecting projections and comparisons in boundaries need no extra variance test. The only new indexing objects are products of S. Thus the recursion on nested signatures still produces legal expressions.

## 3. Morphisms and determination

The expansions must compute the right *morphisms*. Fix source structure σ. Induct down the entries. At a carrier take a map over S, and over B when based. At an operation the compatibility in the expanded signature is the square of total maps with the path comparing projections. This is the square over S. In the last case use the transposition of §2 on the two sides and the comparison. At a cell take the same construction with its earlier boundary fixed.

Here is the justification for the boundary moves in that induction. The action of a covariant expression on h is characterized by its value at the identity in the telescope of the target and a morphism out of σ. To compare a proposed action or a naturality path with the one in the expanded signature, precompose with the source expression at σ. Its domain is now fixed, and the total target is covariant. Apply (nat) to the comparison, with (nat-β) and the unit paths at the centre. For a comparison over S apply (nat) again at the target S, with the previous paths inserted. Repeat on each higher prescribed face. For last transposition one can do this after evaluation into F with the original **source at σ**. This proves compatibility with the action on sources, targets and terms in ends. In particular the cells at entries retain the chosen squares of h. Replacing them by independently chosen naturality paths would not give the induction. This is the [determination argument for compound ends](../../morphisms-by-contraction.md#2-the-rule).

The same calculation compares restriction of an action with the action on the restricted morphism. Introduce u before the variable target and morphism. Run determination in the **original expanded morphism context over S**. For a last entry compare after evaluation, with fixed domain T_R of the restricted sources at σ and target u*F(τ). Projection comparisons use fixed S, R, the fixed base of a based carrier or the fixed product of labels. Interpret every fixed coefficient in the shorter context and weaken it. This keeps the fixed-source test literal. On the R side the fixed sources are pulled-back fixed objects. The total target is the pullback of a covariant total along u, hence is covariant by the limit grammar. The specified comparison on the underlying expression at each endpoint comes from the induction on its formation. Include in the prefix induction an identification u*(1_σ) ≡ 1_(u*σ). On carriers this is the pullback identity triangle. At the next entry choose the comparison by determination with centre the path from the transported old (nat-β) and unit comparisons to the new ones, using that prefix identification. The β of this determination gives exactly the next component of the identity identification. In detail, the new preservation path is the old one with the two endpoint moves. At identity prescribe the move on the carried side by solving for it in the equation that this composite be the new β path. Composition with the other moves is invertible. At a cell that equation has the earlier equations as its faces. This avoids assuming that two arbitrary choices of naturality at the centre agree. Any higher compatibility with an earlier comparison follows by another determination with precisely that boundary. Thus restriction acts on structure morphisms, with its prescribed comparison to restriction at every preceding entry. This calculation only uses (nat) on the expanded signatures, never a requirement that arbitrary terms commute with a map of their noncovariant intermediate objects.

## 4. The change of base proof

One must still show that the *solution* commutes with restriction. This is a statement about the whole structure, independent of whether pullback preserves a particular construction of the underlying carrier.

At a first carrier over B, restriction is pullback along B_R → B, with B_R = R ×_S B. This map is a fibration with groupoid fibres by base change from u. Its right adjoint Π on carriers is the last object with legs to B and out of the indicated extension over B_R, as in §2, now using (ext). Alternatively give W → B, w : W → S, the path identifying w with the composite and W ×_S R → Y over B_R. The extension is then by u over S, using the earlier entry w. The extra leg and its path contract. At an unbased sort put B = S. At a last carrier the left adjoint Σ is composition of the projection with u. Categorical adjunction here means the two explicit, inverse transpositions of maps with their triangles. In particular

    Map_B(V,ΠY) ≃ Map_{B_R}(u*V,Y),
    Map_S(ΣY,V) ≃ Map_R(Y,u*V).

These are comparisons with parameters, natural in both hands. The first includes transposition on tests out of any object over B. The second pairs a map with the given R coordinate. They induce equivalences on paths. For a directed cell apply the map calculation to its disk and take the fibre at the given boundary. Restriction commutes with adding a fixed disk by the tensor lemma. Composition of the projection also commutes with adding a fixed disk. This gives the same transpositions at higher entries.

**First structures.** Given an R-structure Y, construct an S-structure on ΠY and a counit ε : u*ΠY → Y simultaneously. The carrier counit is evaluation. At an entry with source expression L and target a carrier, transpose the composite

    u* L(ΠY) ≃ L_R(u*ΠY) → L_R(Y) → Y_i.

The middle map is the action on the preceding counit and the last map is the given operation. For a based target use the prescribed label on L(ΠY). The compatibility of this label after restriction is the comparison for the label term on the preceding ε. The transposition triangle is exactly the new counit square. At a cell the earlier counit squares and naturality on its terms give the required ends, so the fixed-boundary transposition applies. Equivalently the space of the new entry together with the new counit square is the fibre of this transposition at the displayed composite, hence contractible.

For an S-structure V the map from morphisms V → ΠY to morphisms u*V → Y restricts and composes with ε. On carriers it is the first adjunction. Once earlier components are matched, the two paths required at the next component correspond by the same transposition on L(V). On one side this evaluates the operation of V after the carrier map. On the other, the defining counit square replaces the operation of ΠY by that of Y after L_R(ε). The composite action on L is that of the transposed carrier map by §3 and composition of morphisms. Hence there is an equivalence on the two square types with the earlier components fixed. This includes the higher equations attached to a based cell, since the comparison was over B. Induction gives the equivalence on morphism telescopes.

**Last structures.** For an R-structure Y construct a structure on ΣY and a unit η : Y → u*ΣY. Now one needs

    L_S(ΣY) ≃ Σ L_R(Y)

for the *linear source*, with fixed parameters restricted from S. For X itself this is immediate. For a comma extension pull the fixed end to R along the label of the variable end. A point on the fixed end together with a lift of that label and its path is precisely a point in this pullback. Equivalently use the comma projection to the variable end, which is unchanged by pulling the other data back along u. For the surrounding fixed tensor factors, write down the diagonal formula of §2. The R label is supplied once by Y. The other R labels and their identifications to this one contract, leaving just the S comparisons. This calculation uses the tensor pullback lemma on each fixed input. Two variable inputs would leave a genuine equality of independent R labels and the calculation would fail.

At the next entry transpose

    L_R(Y) → F_R(Y) → F_R(u*ΣY) ≃ u*F_S(ΣY)

using the action on η for the middle map. The triangle gives the new unit square. At a cell fix the endpoints using the earlier squares. The map from morphisms ΣY → V to morphisms Y → u*V is restriction followed by precomposition with η. At each entry the two square types correspond by transposition on L_R(Y), replacing the operation of ΣY by the displayed composite. Functoriality of F identifies the second target action with the one for the transposed map. Induction proves the second equivalence of morphism telescopes.

Consequently the restriction of a first object is first by testing against ΠY, and the restriction of a last object is last by testing from ΣY. The tests are in variable structure contexts. They transport the contraction to the lift, including at each comparison entry. In particular the unique comparison to the solution formed after restriction is an equivalence of structures with the specified unit comparisons. This proves the formation, lift and unit claims. Compatibility for two base changes follows by comparing the two morphisms of universal structures using these same contractions. For the lift after changing a given structure, use the contraction at that structure. For any specified further boundary of comparisons repeat at its dimension using [uniqueness at all levels](../../../spec/kernel-summary.md#the-rule).

The induction uses §3 for expressions and terms **in the entries** before using §4 for the new first or last object. When this object is subsequently used as a covariant expression, its action comparison is the one of §3 using the just constructed restriction equivalence. This order avoids assuming stability of the very lift to which the proof is being applied.

## Rocq status

The [occurrence specification](../../../rocq/Core/UniverseSlotSpecification.v)
verifies dependency reading for the supported ordinary signatures. The
indexed interpretation and its morphism comparisons in this note remain
paper derivations. The ordinary pullback transposition types
the map with its two projection triangles. The round trip back to a
[pullback map](../../../rocq/Core/PullbackTransposition.v) has the prescribed
path over the new base. The other round trip restores the
[old-base triangle](../../../rocq/Core/PullbackTransposeAgreement.v) after
moving its left endpoint by the projection comparison.
[Dependent product evaluation and lifting](../../../rocq/Core/DependentProductPullback.v)
also type using an ordinary pullback over a groupoid in place of the
comma. The two maps use the determined section action, with its
triangle over the family. This is the action used in the ordinary
[section reconstruction](../../../rocq/Core/SectionConeReconstruction.v). The [section lift calculation](../../../rocq/Core/SectionLiftEvaluation.v)
reads the evaluation and last triangle from the raw lift components and
compares the raw base component with its reconstruction from the usual
base triangle. [Evaluation of the section lift](../../../rocq/Core/SectionLiftEvaluationBeta.v)
recovers the given evaluation and the prescribed family triangle.
[Precomposition](../../../rocq/Core/SectionEvaluationPrecompose.v)
preserves such comparisons, and [successive precomposition](../../../rocq/Core/SectionPrecompositionAssociativity.v)
has the expected associator with its triangle. A comparison of two
restrictions with a specified projection law gives a [round trip on
the restricted evaluation and its triangle](../../../rocq/Core/SectionPrecompositionRoundTrip.v).
A [comparison of section lifts](../../../rocq/Core/SectionConeFromComparison.v)
then computes the path over the test map. The [left-leg change of
projection readings](../../../rocq/Core/CommaPullbackFamilyRoundTrips.v)
allows the comma–pullback round trips to use the usual family triangles.
For dependent products over an ordinary pullback, the
[evaluation round trip](../../../rocq/Core/DependentProductEvaluationRoundTrip.v)
recovers the evaluation and its family triangle, and the
[lift round trip](../../../rocq/Core/DependentProductLiftRoundTrip.v)
recovers the section and its test-map triangle. When a path between
section maps relates their chosen test triangles, the
[evaluation comparison](../../../rocq/Core/DependentProductEvaluationComparison.v)
carries that path together with the prescribed family triangles.
Reindexing the indexed
signature interpretation still requires the general signature induction.
For the based case, [postcomposition of sections](../../../rocq/Core/SectionMapPostcomposition.v)
gives the map on the two section objects and the evaluation comparison.
The [pullback of those section objects](../../../rocq/Core/BasedSectionObject.v)
has a checked projection to the based carrier. Its
[ambient evaluation](../../../rocq/Core/BasedSectionAmbientEvaluation.v)
has the triangle over the fixed family base. The
[ambient test comparison](../../../rocq/Core/BasedSectionAmbientTestComparison.v)
computes the label triangle around the pullback of section objects.
[Evaluating both paths of that square in the base sections](../../../rocq/Core/BasedSectionBaseEvaluation.v)
gives a comparison with its triangle over the fixed family.
[Evaluation under change of test](../../../rocq/Core/DependentProductTestFamily.v)
keeps its specified projection to the fixed family. The
[input comparison](../../../rocq/Core/BasedSectionInput.v)
maps its domain to the original family domain with triangles over both
projections. The [composite restriction comparison](../../../rocq/Core/PullbackTestCompositeRestriction.v)
identifies the change of test for the literal composite label with the
consecutive restriction map and computes both projected paths.
The evaluation comparison over the full based carrier and
the universal property of the based section object remain open. The
[independent reading](directed-universe-dependent.md#rocq-prerequisites-from-the-independent-reading)
identifies relative grades on based carriers and the restriction of
iterated pullback targets as separate typing prerequisites.


The [consecutive-pullback calculation](../../../rocq/Core/PullbackComposition.v)
constructs the two ordinary cone maps for composite restriction and
their projection triangles. The [cone calculation](../../../rocq/Core/PullbackCompositionCoherence.v)
compares the direct and transported cone paths from the two inner lift
compatibilities. The [composite-pullback round trip](../../../rocq/Core/PullbackCompositeRoundTrip.v)
identifies the composite pullback through the consecutive pullback and
back with the identity. Its
[projected law](../../../rocq/Core/PullbackCompositeProjection.v)
uses the two comparison triangles over the final base.
For the other round trip, the
[inner comparison](../../../rocq/Core/ConsecutiveInnerRoundTrip.v)
identifies the composite into the intermediate pullback with the
original projection. Its
[projected law](../../../rocq/Core/ConsecutiveInnerProjection.v)
uses the right leg over the intermediate base. The
[reconstruction law](../../../rocq/Core/PullbackBridgeProjection.v)
gives the path of pullback reconstruction at its right leg. The
[consecutive-pullback round trip](../../../rocq/Core/ConsecutiveOuterRoundTrip.v)
uses these comparisons to identify the round trip on the consecutive
pullback with the identity. Its
[projected law](../../../rocq/Core/ConsecutiveOuterProjection.v)
is the corresponding comparison over the final base.
The [comparison of maps into a pullback](../../../rocq/Core/PullbackMapsFromCones.v)
uses the compatibility of reconstructed cones and proves its law at the
base projection. The [map of comma extensions](../../../rocq/Core/CommaMaps.v)
constructs the comparison from the comma of a restricted source family
to the original comma, with its triangle over the test object. The
[reverse map](../../../rocq/Core/CommaRestrictionReverse.v) uses groupoid
data on the original base. For an equivalence of these comma objects,
the new base also needs to be a groupoid. For example, take the original
base, original family and test object terminal. Change base to a
directed interval, with the test map selecting its terminal vertex.
The restricted comma is the slice at that vertex, which is again a
directed interval, while the original comma is terminal.
The [comparison through pullbacks](../../../rocq/Core/CommaConsecutiveRestriction.v)
supplies an ordinary inverse pair when both bases are groupoids, with
a triangle over the test object for each direction. Its comparison
with the direct cone maps and the projected laws of the two composite
round trips remain to be checked.

[Pullbacks of groupoids](../../../rocq/Core/GroupoidPullbackData.v)
carry ordinary groupoid data. The proof first extends the two
projections through the free groupoid. The
[map comparison for free groupoids](../../../rocq/Core/FreeGroupoidMaps.v)
extends their cone path with its prescribed comparison along the
unit. The pullback lift then exhibits the original pullback as a
retract of the free groupoid.

The [comma unit calculation](../../../rocq/Core/CommaReconstruction.v)
compares any map into a comma object with a compatible cone lift. The
[comma and pullback lifts](../../../rocq/Core/GroupoidPullback.v) have
typed comparisons at the directed arrow and path entries. The
[comparison for comma morphisms](../../../rocq/Core/CommaMorphismComparison.v)
expresses the converted arrow as the precomposed target path carried
along the two projection comparisons. It applies to the
[ordinary comma lift](../../../rocq/Core/CommaLiftComparison.v).
The [leg comparison proof](../../../rocq/Core/ConeLegReadings.v)
identifies the two ordinary readings of each projection path for
comma and pullback lifts. The
[comma calculation](../../../rocq/Core/CommaLegReadings.v) identifies
the paths in the carried-arrow proof with the ordinary lift paths.
[Comma cone fusion](../../../rocq/Core/CommaRawMorphism.v)
uses compatible carried arrows to compare a composite of a carrier
map and a lift with the lift of the source cone. It also gives the
projected comparison at the right leg. The
[pullback round trip](../../../rocq/Core/CommaPullbackInverse.v)
and [comma round trip](../../../rocq/Core/CommaPullbackOtherInverse.v)
give the two inverse laws. Their
[equivalence](../../../rocq/Core/CommaPullbackEquivalence.v)
has the comma-to-pullback comparison as its underlying arrow up to a
specified path. Both inverse laws also have versions with a prescribed
projection to the test object, for the
[comma](../../../rocq/Core/CommaRoundTripProjection.v) and the
[pullback](../../../rocq/Core/PullbackRoundTripProjection.v).
These comparisons are for a single span. The two-base restriction
comparison still needs derivations. The
[arrow inverse property](../../../rocq/Core/KernelCells.v) compares the
arrow witnesses together with their underlying paths. The
[family evaluation](../../../rocq/Core/UniverseFamilyRestriction.v)
restricts along changes of both label bases. The restriction comparisons
on indexed signatures still need derivations.
