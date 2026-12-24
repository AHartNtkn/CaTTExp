# Removing dependent local presentations

S139. Here is a proposed admissibility proof for the [literal image rule](directed-universe-mere-closure.md#one-change-to-the-closure-rule). It is a paper argument for review. The two independent readings of the earlier proposal predate this result. Both reviewers also checked portions of this argument in draft. The changes from those checks include evaluating before reindexing, the one-strand pasting comparisons and treating inverse data in the original gap. This is not a formal verification.

**Claim.** In the finite syntax of the [question](directed-universe.md#2-the-theory-𝕋), with earlier closed universe declarations, every instance of the [local rule](directed-universe-raw.md#4-a-raw-rule-with-local-presentations) can be replaced by literal instances. The lists may depend on all earlier choices by arbitrary terms of that syntax. The conclusion concerns derivability allowing additional closed declarations. It gives neither a section of the generator nor a comparison in the identical finite prefix.

Use the [usual convention for opaque definitions](../../canonicity-algorithm.md) (B4). Expand them in the finite derivation, declarations and observation before applying the claim. This is the admissible substitution of [chapter 1](../../../spec/01-core-syntax.md), in declaration order. In particular an opaque body cannot be a single variable. A fixed coefficient stays in the shorter context, and an expanded term in an end is still allowed there. Keep the closed raw heads themselves. For the cover argument the **choice types and their groupoid proofs** need visible dependence, as do the image witnesses for the three-instance bound. If the image witnesses alone use opaque operations, use the closed monic test in §1. If the required derivations are already visible one can leave opaque names elsewhere, including in the final presentation. There is no assertion comparing a parameterized opaque application with its hidden body inside the theory.

## 1. Reduction to one variable

Here is the only abstraction needed. Suppose in a closed prefix we have a groupoid S and

    z : 1 → S  ⊢  H(z) an object.

Construct a closed p : D → S and in the same point context an equivalence

    z*D ≃ H(z).                                                (1)

If the derivation gives groupoid data, D should be a groupoid. A proof that H(z) is merely inhabited will make p a cover. In fact the latter follows already by [detection of closed monic maps](directed-universe-local-descent.md#3-a-derived-test-for-closed-monic-maps) on its relative image. Below it also follows by translating the proof of mere inhabitation.

Start either at P with its generic point, or at Core(B) with that point followed by the inclusion into B. Suppose the first j local variables have been instantiated at the generic point of a closed groupoid S covering this starting object. Substitute these **ordinary terms** in the next choice type and apply (1). Replace S by D. At the new generic point d take the previous terms at p(d) and use (1) at p(d) on the tautological point (d,refl) for the new term. This is a genuine substitution into the old telescope. In particular the next dependent type is read at these very terms. We require no equality of families independently constructed for two presentations of the same type.

Induction gives the two covers of [local descent §1](directed-universe-local-descent.md#1-elimination-in-both-premises). Apply identity closure separately to the two pulled-back families, descend membership along the covers and use the external slots for the literal instance on the original diagram. This uses at most three instances when the cover proofs are translated. Replace proof entries in later declarations in dependency order. The original directed middle object and its fibration are unchanged.

For readout start at 1 and run the identical construction on the finite support in [raw closure §1](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only). At the end the comparison holds under a single point variable in a groupoid covering 1. Apply [the single-variable argument](directed-universe-raw.md#3-what-the-literal-raw-rule-already-proves). Thus the proposed proof would give relative canonicity for literal closure under exactly the gluing and smallness inputs of the [local proof](directed-universe-canonicity-review.md). The declaration used to discharge the last comparison comes after gluing.

## 2. A simultaneous interpretation

To prove (1), work externally by induction on a **given typing derivation**. We need the induction under binders, even for one free point. Translate over a groupoid S into the following old data.

* At an object take a total X with a projection to S. At a multimap take a map over S from T_S of the input list, the ordered tensor with all labels identified. For the empty list the source is S. At a directed cell use the disk of its dimension in its gap, with its full boundary fixed. The disk is constant over S. At ≡ take an identification of the previous data. For object identifications this means an equivalence of totals with its triangle. See [the expansions](directed-universe-indexed-signatures.md#2-writing-the-entries).
* At a telescope use consecutive blocks of these data. A variable picks out its block. Substitution gives the blocks in order. Include the comparison of the interpreted substitution with interpreting the substituted expression. At a change u : R → S of groupoids give the comparison of the pullback of each block with the result on the restricted environment. At S = 1 give the comparison to the original operation under the unit identifications. Require these comparisons on the displayed types, as well as on the terms.
* A fixed surrounding context can always be weakened in. In particular a closed raw head is a constant family. Use the comparison from 1 for the earlier expressions of its type. A binder's fixed places are interpreted **before** extending by its varying entries. Every displayed shorter prefix is respected.

Here and below a block comparison is successive paths after moving earlier entries. A map comparison includes the path of its triangle. For a comparison between cells it includes the boundary moves and the comparison of the projection. To move along an environment comparison apply cylinder induction, pairing each fresh endpoint with its path, then specialize. This also compares successive moves with a single move, by reducing the free pairs to identities. At a directed disk, keeping its whole boundary means taking the fibre of the diagram restriction with its boundary identification. In a comparison of such fibres retain the identification, including its higher faces.

The following describes the substitution bookkeeping in the induction. Induct on the uninstantiated expression with arbitrary already interpreted substitutions, including their comparisons. Recurse on its body and earlier prefixes. There is no recursive call on the result of substituting a potentially larger term. Use a head on variables for its arity and substitute the interpreted arguments. Under a binder extend the substitution by the generic block, moved across the comparison of its type. Compare two orders of doing this by cylinder induction on the argument identifications. At identities the applications have the same data. For a binder whose displayed expression itself changes by substitution, compare the two constructions **relative to those data** by the appropriate row below. For instance the comparison of two solutions of a signature is a structure map with all generator squares, and that of two induction terms is determined with its prescribed β. This gives the comparison used on the next dependent argument. For a further subdivision of a substitution the same row compares the two comparisons with the already compared arguments fixed. In this procedure one needs only finitely many faces for any derivation. One never infers a path between two terms just from their having the same type.

The rows are given next. The induction on an expression uses its displayed constituents and the earlier entries inside a binder. Computed morphism types use the separate prefix induction of the signature row. Thus the appeal to rules of the old syntax in constructing a row does not ask for another interpretation of the derivation just constructed.

## 3. Pasting, universal objects and induction

**Pasting.** Use [pasting with one groupoid parameter](directed-universe-indexed-pasting.md). In particular a pure tree operation on the restriction of a diagram with independent input labels agrees with the restriction of its ordinary value, including its faces. This supplies the comparison needed for substituting a pattern. Contract the free pairs for general (coh′), retaining (coh-β) at the centre.

**Disk comparison in any gap.** Here is a useful consequence of the independent diagram calculation. For a list with n labelled inputs and any fixed shapes interspersed, set D = Sⁿ and let δ : S → D be the diagonal. Regard a shape as having label 1. The [last transposition](directed-universe-indexed-signatures.md#2-writing-the-entries) gives

    operations on the total inputs into δ_*F over D
        ≃ operations on the indexed inputs into F over S.       (2)

The forward map restricts to the diagonal and postcomposes by evaluation δ*δ_*F → F. This works also for a disk and all its faces. It commutes with inserting a generator of a fixed shape and taking its **total cell** with a neighbouring cell. Indeed the tree for this insertion consists of the outside operation over D, the shape diagram over 1 and the remaining inputs over their individual labels. Apply [restriction of independent diagrams](directed-universe-indexed-pasting.md#3-arbitrary-vertex-operations) to this tree and then naturality in the output for evaluation. A leaf with label 1 uses S → 1 in that calculation. Apply the comparison first on the lower faces of the displayed total cell. This explains why an equivalence of map sets alone would be insufficient here.

This comparison also preserves identities and vertical composition of cells in a fixed gap. Use a single vertex with a globular string, restrict its ordinary operation and postcompose by evaluation. Inverting the comparison on disk data therefore transports an inverse cell with both of its laws. This uses only ordinary transposition and the pure pasting calculation, before the indexed (arrow) or product rows.

**(eqv).** For a middle gap a cell with source list A,B is represented using T_S(A,disk,B). It need not be an outside cell on T_S(A,B). Transfer the cell, the two inverses and the two laws by (2) to the ordinary list in the original gap with target δ_*F over D. Apply ordinary (eqv) there. The relative Inv data are the fibre of the projection on Inv data at the prescribed witness over D, after the given projection comparison on the arrow. This fibre contracts because both Inv data are properties and the total witness has been constructed. Return by (2), including the path on the underlying arrow. The same calculation detects invertibility over a prescribed invertible projection on ordinary totals. At objects use (eqv) on the total map and its triangle. In every case the comparison for (eqv°) is part of the comparison of Inv data by (DES).

**Signatures.** Use [the signature calculation](directed-universe-indexed-signatures.md) on the earlier interpretations. This supplies the signature, structures, morphism telescope, comparison of identities, first and last solutions, and lifts. The map between two solutions is the unique such structure morphism up to the unit contraction. Apply that contraction also for (unit) itself, component by component with earlier β paths inserted. The motive here has no variance test. At 1 the transpositions reduce to the ordinary entries by the unit comparisons. The extra projections into 1 and their comparisons contract. Thus the equivalence on morphism telescopes compares these solutions and lifts to the original ones.

**(nat).** Work in the expanded signature with the source structure fixed. The interpretation of the motive has fixed source T_S of its given list, including any disk, and covariant total target. First apply old (nat) to the map on the whole disk. Next supply its boundary identifications in face order by (nat) into the same covariant target, inserting the β paths already obtained. At the identity use the given centre moved by the identity comparison for the expanded morphism. For its triangle use (nat) into S with the preceding β inserted. At a further face repeat this operation for the new comparison with its specified ends. This gives all components of the β path, since each application is made with the earlier β already in its centre. At ≡ apply the same argument to paths of the earlier blocks. The motive cannot be an object.

For restriction fix u before introducing the variable target and morphism. Regard both candidates over R as terms in this old morphism context over S. Their common fixed source is now the restricted source. Their target is the total pulled back along u, a limit with the old covariant target in an open place. For the comparison of projections the target is R. Apply (nat) to their identification with centre given by the two β paths, the comparison on the given centre and the identity comparison for restriction. Its β supplies compatibility on that face. This same determination, with the prescribed centre, compares subdivisions and the specialization at 1. In particular the argument never does induction on the target of a morphism in a contravariant place.

## 4. The two rules with inputs beside a carrier

For (arrow) transpose the data of the two faces and the connecting cell by (2), relative to the already transposed lower data. The preceding insertion comparison identifies precisely the displayed boundary ∂ᵢ. On totals the arrow rule gives an equivalence between the cylinder data and those three data. Apply it also to the projection to D and take the fibre over the prescribed projection ignoring I. Thus it holds over D. Return by (2). The fibre of the comparison at the specified triple contracts **including** all three restriction paths. This gives the lift, unit and β in every dimension. Under further restriction compare in that fibre on the new base, where the restricting operation still has the prescribed triple by pasting. No change of base law for δ_* is used.

For the residual, the indexed last leg represents maps out of T_S(A,W) over S. Put W equal to T_S of the remaining inputs. The block comparison identifies the resulting source with the required ordered list, also for the empty block. Evaluation in the indexed pasting convention is this substitution. To check that statement, map the free diagram for the graft to the given diagram. Its outgoing map on the generators is exactly tensor substitution followed by the last leg. The comparison on the free diagram is ordinary grafting restricted to the diagonal. The other residual uses the other end. Again the fibre includes the evaluation path and contracts by the last structure property. This proves the remaining unit and β comparisons.

## 5. The four operation symbols

In each case the conclusion is a property. Hence after constructing it in the required context, the comparisons at 1, under substitution and under change of base follow by uniqueness **in the identified conclusion**. This uses (DES) and the property of Fib with its base and projection fixed. We still have to construct it. In particular we cannot infer a property on a family by checking it at an arbitrary point.

Here are three conventions for the calculations.

1. A pullback over a common total H → S is computed on totals. On a test object the common label and one triangle contract, then the remaining triangle contracts with its comparison on the pullback path. Similarly the iterated slice over H is the ordinary slice over H. In particular the based monic image Im over H is the ordinary one, by identifying its factorization and diagonal data and their morphisms.
2. The constant input K beside X has indexed tensor with total X ⊗ K, by the tensor lemma. The corresponding product has total X × K. For the arrow object of X at either side the indexed total is the ordinary arrow object. Indeed the further condition on a test arrow is a choice of label and an identification of its projection with the constant arrow there. This contracts since S → [I,S] is invertible by evaluation at the source and invertibility of the universal arrow of S. This calculation keeps the triangle on the other endpoint. It applies to cells of arrows too. Thus the universal vertical arrow and its labels detect invertibility of the whole universal arrow on the total, by §3.
3. Consequently groupoid data over S are equivalent to groupoid data on the total. For the last presentation of Core, the comparison with I of convention 2 is the ordinary comparison X ⊗ I → X × I on totals. Its inverse data over S are equivalent to ordinary inverse data. Thus the indexed Core of Y is the ordinary Core of Y with its composite projection. Indeed a triangle into Y forces the common projection with its comparison. These facts use the old groupoid results in the ambient theory. There is no induction on the proof of those results in this row.

### Products

The nullary case uses S over S for both objects. For the binary case consider the operation m on A,B over S into a variable X over S. In (2) put D = S × S. We claim that m has the mixed square condition precisely when the corresponding ordinary operation into δ_*X has it.

Use the entire universal-arrow inputs of A and B in the two indicated gaps. By convention 2 these are the ordinary universal arrows with projection comparisons. Their input labels are independent. Under (2) the ordinary square over D goes to the indexed square by inserting these arrows and taking the total cell, as in §3.

To compare with the definition by currying, put P = A/I and V = I∖B, using the respective arrow objects. Write w = m(ev_A,ev_B) on (P,I,I,V). The prescribed square uncurries to w evaluated on the two adjacent generators in that order. Indeed replace w by iterated evaluation of its curried representative using the residual β paths. In the resulting tree with the evaluating vertices, taking the total cell directly and taking the Gray cell of the curried arrow against the universal arrow and evaluating at V have the same Gray value. Compare the four sides first and then the cells by pure SC, on totals and by its indexed interpretation. Thus apply (2) to w and these generators. There is no need to commute δ_* with currying by V.

To see this also for the inverse test, keep both arrow parameters and treat the square as a cell in the intervening gap. Equation (2) applies to cells with these parameters and fixed ends. It preserves identities and vertical pasting by the same restriction of diagrams, here with a globular string at a single vertex. Hence it transports the inverse cell and the two inverse paths in both directions. Equivalently uncurry the inverse test in that gap first. Invertibility over D is detected on totals by §3. Testing just the squares of closed arrows would not prove the claim.

Now the ordinary binary product law identifies these marked operations with maps A × B → δ_*X. Take the fibre at the prescribed projection to D. Both projections ignore the opposite input. The projection to D has the marking since D is a groupoid. A generator comparison suffices for the morphism test here. Postcomposition preserves the uncurried square, so both marking witnesses lie over the same square after the generator comparison. Their identification follows by (DES). Transpose back to get maps A ×_S B → X over S. The correspondence is precomposition by the two projections taken together, by the evaluation formula for (2). It works in the generic X context, including the comparison with the operation. This is exactly initiality for the marked generator. Comparing the two initial structures gives the required inverse. For higher arity use the [derivation from the binary and nullary cases](../../what-could-still-go.md), after the other three rows. This is a fixed earlier proof of the desired property at each arity. It avoids identifying an indexed block tensor with the ordinary tensor of that block.

### Full image

For a map X → L over S the source of the fullness comparison has total the ordinary arrow object of X. The target has total the ordinary object of two X ends and an L arrow between their images. In detail the extra identification between the labels of the two X ends comes with the requirement that it is the label path of the specified L arrow. First contract its common label with the triangle at one end, then the other triangle with this requirement. This is the comma calculation with fixed endpoints. The comparison on totals is just the ordinary one. Inverse data for it correspond by §3.

It follows that the first presentation of Img over L has the ordinary total. Equivalently both presentations have as tests factorizations over L through a fully faithful map. The comparison on the generator is the same and preservation of the fullness entry is automatic since the inverse is unique with its laws. Apply ordinary (img) using conventions 1 and 3. Its map is the interpreted map since the generator comparison and core factorization have been kept.

### Filling

For the variable cube family Q over ℕ one has

    ℕ × S → [Q,S]

invertible over ℕ by constant cubes. Here [Q,S] includes the dimension. One proof uses the locus of dimensions where this map is invertible, as in [the cube induction](../../cubes-in-place-of-disks.md#3-cubes-gives-cells). Use the relative inverse test over ℕ before deducing anything about [Q,S]. For a test W → ℕ take the two inverse maps of the pulled-back comparison and their two laws over W. These are last legs with sources extended along the two fixed families over ℕ, followed by the two comparison entries. Take the core of the resulting parameter object. On groupoid tests over ℕ this represents the indicated property by (DES), so the projection is monic. It contains zero.

Over that locus the successor cube is the old cube tensored on the right with I. Here is the calculation on arbitrary tests W over that locus. For V the preceding cube family there, projection V ⊗ I → V has a section at zero and a directed homotopy from the composite of projection then section to the identity, over the dimension. Use the identity of V tensored with min on I ⊗ I, with corners 0,0,0,1 and the identity comparison of the two paths, by (arrow). Pull this homotopy back along the test by pairing its component on V ⊗ I with the constant W component. The comparison over the dimension is the given one whiskered by deletion of the homotopy input. This does not interchange tensor and pullback along an arbitrary directed W. Mapping into S turns the homotopy into an identification. Hence the old and successor map tests into S agree, with their constant maps. Applying these inverse comparisons at the universal tests gives the required equivalence over the whole locus. Now ℕ induction applies. It is important that this is a single proof in variable dimension.

The translated Q and sphere families are constant in S by the preceding syntax rows for their closed definitions. In computing [Q,X], the choice of common label with comparison on the whole projected cube therefore contracts by the displayed equivalence. Convention 3 gives the ordinary Cube on totals. For g : G → H over S, Lifts(g) also has its ordinary total. Its y determines the label and the path from the composite of the sphere with g to constant y determines the triangle of the sphere, with the equality to that triangle. Contract both pairs. This argument works for the empty sphere and uses no assertion that spheres are contractible. The constant-sphere map is the ordinary gap map with these triangles. By convention 1 its image is the ordinary image. Thus the interpreted premise supplies the premise of ordinary (fill), whose inverse lifts over S.

### Effective descent

Use the definitions of [families and the two gluings](../../../spec/kernel-summary.md#7-fibrations-and-descent-ch-9-92). For a map E → H over S, T E has the ordinary total by conventions 1 and 2. In the lifting datum the base triangle of α is forced by o, with its projection comparison. That of ℓ is forced by c after the substitution of o. For the cocartesian test L(v) the common label is given by t and the triangle at e is determined by w. For R(a) take it from m. The projected factorization r then determines the required projection comparison for k by cancellation of the given label path of a. In each case the determined entry comes with the equation just used to determine it. These contractions identify χ with the ordinary comparison on totals. Hence Fib and the test for maps of fibrations correspond, including for the other gap with all the arrow objects at that side.

A pseudo pushout over S has ordinary pushout as total with the induced projection. A map out over S is the fibre of the comparison on cocones over the given S cocone. The cylinder has ordinary cylinder as total by convention 2. Its ends and generating cell agree by the insertion calculation in §3. All pullbacks in the two gluing formulas are over common targets. Thus the glued projection and each comparison into an end restriction are the ordinary ones. In particular the β triangles for the comparison maps are those of the pushout lift with its given generator comparisons. Apply ordinary (effective) to these totals and return along the preceding identifications.

## 6. The generic point

This finishes the rows. Interpret the derivation of H over S, using the constant family S × S → S for its point's target and the diagonal section for z. The output is D → S. Restrict along the **variable** map z : 1 → S in the old point context. The restricted diagonal is z under the unit identification. The restriction comparison followed by the interpretation at 1 gives (1), with its actual term on the right. The groupoid assertion follows by convention 3 of §5. Interpreting the image witness gives a section of the relative image over S by convention 1, hence a cover.

As a check, the same argument for a point term z ⊢ x(z) : 1 → C gives a section of S × C over S and hence a map S → C agreeing at z. This gives the visible-body form of the old [(G-abs) admissibility question](../../g-abs-uses.md). For a section premise include its projection comparison in the interpretation. The [countermodel for arbitrary semantic operations](../../g-abs-one-type-fibres.md) explicitly distinguishes that problem from admissibility. The [separation example](directed-universe-local-descent.md#5-why-detection-of-closed-covers-is-insufficient) fails the restriction comparison and so cannot be substituted for such a body. No inference from a test on all global points is being used.

The parts most in need of an independent check are the pure substitution comparisons, determination with the expanded prefix, and the transport of the whole mixed square by (2). Failure in any of these rows would leave §1 as a reduction for the expressions whose rows do work. No new operation symbol or change of kernel equality is proposed.

## Rocq prerequisites from the independent reading

The [declaration insertion calculation](../../../rocq/Core/UniverseProgramRelabel.v)
proves that relabeling preserves the availability and lookup of declared
fields and commutes with ordinary variable substitution. To use insertion
in a derivation, the ordinary rule rows still need to commute with this
relabelling. The [closed-body substitution theorem](../../../rocq/Core/UniverseBodySubstitution.v)
replaces earlier opaque fields throughout ordinary derivations once their
closed bodies have been supplied at the translated types. It also
preserves name availability if the supplied bodies have available
names. The translation of complete declaration programs still has to
construct those bodies and transport the presentation checks.

The [point reindexing proof](../../../rocq/Core/UniversePointReindexing.v)
composes a realized dependent substitution with the point map of a
closed refinement. Its composite and identity comparisons are ordinary
associators and unitors. An ordinary object term sends paths of points
to paths of its evaluations by induction. Constructing the refinement
and the first realization of a choice still requires the indexed
interpretation.

[The section action preserves the comma arrow](../../../rocq/Core/SectionExtensionActionArrow.v)
with the specified label and leg comparisons. Over a groupoid, its
[converted path gives a compatible pullback cone](../../../rocq/Core/SectionActionPullbackCone.v).
The [pullback lift comparison](../../../rocq/Core/SectionActionPullbackComparison.v)
computes the projected path on both legs. A
[displayed test triangle](../../../rocq/Core/SectionPrefixFromTestTriangle.v)
supplies the raw prefix morphism and is recovered by reading it back.
The section evaluation and the action on arbitrary tests use this same
prefix construction.
[The action for that triangle agrees with the ordinary pullback map](../../../rocq/Core/SectionActionFromTestTriangle.v).
[Ordinary pullback maps for successive changes of test compose](../../../rocq/Core/PullbackTestCompositionPath.v)
using the pasted label triangle. [Changing the label triangle along a path](../../../rocq/Core/PullbackTestTriangleChange.v)
also keeps the specified comparison over the family. The [evaluation
map is natural under that change of test](../../../rocq/Core/DependentProductTestNaturality.v).
The [composition path for the test maps has its specified family
projection](../../../rocq/Core/PullbackTestCompositionFamily.v). The
[comparison for a displayed test triangle](../../../rocq/Core/SectionActionTestFamily.v)
likewise computes at the fixed family. The ordinary evaluation calculation
[inserts a round trip](../../../rocq/Core/SectionEvaluationInsertRoundTrip.v)
between restrictions, [compares through a common test](../../../rocq/Core/SectionEvaluationCompareTestMaps.v),
and [pastes the projected comparisons](../../../rocq/Core/SectionEvaluationCompleteTestComparison.v)
with the chosen triangles at both ends. The
[dependent-product comparison](../../../rocq/Core/DependentProductTestFamily.v)
instantiates this calculation with the comma and pullback maps at both tests.
Its family triangle uses the usual projections of the evaluation and the
change-of-test map.

The argument above remains at paper level. The independent reading against
the Rocq table identified three places where the proposed derivations need
additional work.

- Restriction of a naturality motive may introduce an iterated pullback
  whose varying input is itself a pullback. The current covariance test
  recognizes a literal carrier at that input. A candidate derivation
  determines the two projections and their compared triangle separately,
  then assembles the comparison by the last-structure unit. The comparison
  and its β law still need a proof. [Covariance test](../../../rocq/Core/Structures.v)
- The indexed expansion bases its first carriers. The displayed grade
  format in Rocq only supports unbased first carriers. The expansion
  needs relative grade entries and proofs for the lift and unit.
  [Grade format](../../../rocq/Core/StructuresGrpd.v)
- The binary product and arbitrary-gap arrow arguments invoke ordinary
  rules and comparisons from the paper kernel that are only partly ported.
  The [binary mixed square](../../../rocq/Core/MixedSquareMark.v) has
  checked marking and inverse data in both directions, transport along
  a parallel comparison, and comparison of marks with their arrow
  readings. Comparing the indexed square with its ordinary expansion
  still requires the pasting calculation. The [binary product proof](../../../rocq/Core/BinaryProductMaps.v)
  supplies the projected paths and the projection laws of the unit.
  The [product groupoid proof](../../../rocq/Core/BinaryProductGroupoid.v)
  now gives groupoid data on ordered finite products.
  [Product rows](../../../rocq/Core/Products.v) ·
  [Planar trees](../../../rocq/Core/PlanarTree.v)

Rocq derives [cover stability over a groupoid](../../../rocq/Core/CoverBaseChange.v)
from the monic section projection. The
[relative image comparison](../../../rocq/Core/RelativeImageOverGroupoid.v)
uses groupoid data on the original base and gives the two projected
inverse laws. Its monic projection supplies the groupoid data on the image.
[Descent for declared representation projections](../../../rocq/Core/UniverseDeclaredCoverDescent.v)
derives the two membership entries from the covering comparison triangle.
The generic-point interpretation and the construction of that triangle
from reindexed presentations are still needed.

At the program level a translation must also transport references to
earlier declaration fields after inserting auxiliary instances. The
existing append lemma preserves a fixed reference when extending the
prefix. Inserting instances before a later declaration requires renaming
the references in that declaration's types and terms. [Declaration checker](../../../rocq/Core/UniverseClosureChecking.v)
