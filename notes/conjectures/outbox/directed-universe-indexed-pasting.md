# Pasting with one groupoid parameter

S139. This is the planar part of the proposed translation of finite derivations into families. The [indexing convention](directed-universe-indexed-signatures.md#2-writing-the-entries) uses T_S, the external ordered tensor pulled back along the diagonal of a groupoid S. We need each instance of [planar coherence](../../../spec/kernel-summary.md#5-multimaps-and-planar-trees-ch-8), including its value, comparisons on its ends, and compatibility with change of S. Different instances of the external rule may use different finite constructions.

A map over S out of T_S(A,B) need not be an ordinary multimap on the totals A,B. Consequently pasting the maps of totals directly would be a mistake. We first work with **independent** labels at the leaves. The diagrams on which we use the old rule on totals will be free on those leaves. Restrict to the diagonal before mapping to the given diagram.

## 1. The label calculation

For a planar tree put one object Y_i at each input leaf. Label each edge by the product of the Y_i below it, in order. At a nullary branch this is 1. Give vertices the tuple of deletions and product projections, with the cells of the vertex diagram degenerate. Use a product with no bracketing change at one factor. A cut from a row of edges to an edge partitions its leaf list into the corresponding consecutive blocks, possibly empty. The canonical map of labels for a cut collects their coordinates. A shape slot contributes no coordinate. One can check the cut assertion by induction. A variable uses its vertex, an identity uses a single edge and composition grafts the cuts. Parallel faces use the same cut since the bare tree has distinct edge names. This section works with arbitrary leaf objects, which matters when applying determination. We use groupoids for restriction in §2.

Here is the finite coherence convention for this diagram. The value of a pure pasting term at a cut carries the comparison with the canonical map, with a comparison to the constant cell for positive dimensions. Use those comparisons also for pastes of the terms, including substitution of one pure pasting into another. We need their compatibility on the finite list of faces in the given derivation. The following details explain how to make these comparisons. A product of groupoids need not be discrete, so it would not suffice to identify the point functions of the two maps.

**Projection.** Work separately on each output coordinate i. Map the label diagram to the one in which every edge off the path of i is the point and the edges on the path are Y_i. Use projection or deletion on the edges. At a vertex the square is the defining projection comparison, and at the higher entries it is its degeneracy. Here and below apply (nat) to a **bare** tree. A pattern with object identifications need not be a signature. For such a pattern first use its contraction, as in §4. Apply [naturality on a signature](../../../spec/kernel-summary.md#the-rule) to the pure term on the tree. This compares the projection of its value to its value on this smaller tree after the corresponding input projections. For a composite use composition of the squares. For a substituted tree the naturality cells computed on the substituted variables and those computed on the whole original tree agree after the variable squares are identified. Indeed, in the generic morphism of the original tree both are terms with fixed sources and final target a carrier. At identity use the unit comparisons of (nat-β). Determination applies also to a further comparison, relative to the earlier faces. Specialize to the projection morphism last.

**One strand.** Insert the nullary unit in each remaining external unit slot. This is an equivalence on multimaps and on their cells relative to already inserted ends by the unit row. What remains is a unary expression on the distinguished path. There are two stages to its contraction.

1. Before specialization, replace the bottom multimap of each vertex by a *fresh* multimap and specialize its entire globular diagram to identities there. Use fresh nullary variables at the inserted units. A pure expression, with the insertions, is now a pasted expression on this enlarged bare tree. Its value is the composite of this tree or an iterated identity on that composite. This follows by substituting identity diagrams in the shape word. In particular the top cell of a positive dimensional shape goes to an identity. Compare the expression to a fixed bottom-up composite, or to its degeneracy with the already compared ends. Make the comparisons on the ends first. For a face move here use ordinary (coh) on the pattern with fresh ends and identifications contracting to that face, then substitute the actual comparison. This keeps the expression pure. A derived path induction using general (coh′) would not be a legal subterm in SC. The two readings have the same bare tree and use every vertex, including the inserted nullaries. Thus the coherence case applies. When a lower comparison was formed on a subtree, whisker it into the common tree. Both the new and the whiskered comparison are again pure expressions of the same value and support. Another use of the coherence case compares them. Iterating this argument fills any specified finite boundary **of such formal comparisons**. In particular it applies to the comparisons made by first substituting a whole subtree and then contracting. The argument is on terms of patterns, before putting product projections or any other binding former at the vertices.
2. Now specialize the bottom-up composite. Any completed branch away from the strand has target 1, so its comparison with the unit and all subsequent comparisons there are contractible. At a vertex on the strand, after inserting these units, the resulting unary map is the identity up to the unitor for deletion. Choose this path once at that occurrence. To check compatibility of reductions higher up, first leave the resulting unary maps as variables with paths to identities. Contract those pairs by path induction. What is left on the path is ordinary coherence on a string of identities, with the [singleton tree](../../one-pasting-rule.md) in the empty case. The same argument with the paths uncontracted then compares the composites. No principle contracting an arbitrary loop on Y_i is invoked.

Use one order at a cut. Graft first, insert all external units, group each maximal hanging branch at a surviving vertex as a single nullary input **retaining its whole expression**, and compose the resulting unary operations in a fixed order. This regrouping belongs to step 1. Only now replace hanging composites by the unit and use the primitive vertex paths of step 2. To compare a replacement made earlier with this one, take independent nullary variables z,z′ and a path between them. At reflexivity the required comparison is the pure regrouping comparison with that variable. Extend by path induction and specialize to the actual branch and unit. Repeat at the next replacement. For higher comparisons do this with the already constructed moves on the boundary, so at reflexivity the boundary is again made of pure regroupings. On the surviving strand define the path for a composite by concatenating the primitive paths in this order. Choosing a new unitor path at each composite would leave an uncontrolled loop.

Undo insertion using the unit row with its prescribed restriction and pair the results by the product comparison. For no coordinates the target is terminal. This constructs the label comparison. The same procedure respects changes of the leaf groupoids. One can run it with a map of leaf labels at each input. Projections and deletion commute with those maps by their specified comparisons. On the surviving strand the unitor for deletion is natural by planar coherence after inserting the nullary variables. For composable changes project to one target coordinate with fixed source. Fix the first change, use determination in the signature of the varying leaves for the second change at the identity, and then determine in the first change. This includes changes from independent leaf groupoids to copies of one groupoid and the projections of a larger block to its factors.

## 2. Independent diagrams and restriction

Allow any ordinary diagram on this tree with an arrow of diagrams to the label diagram. Thus each edge has its projection and each vertex operation has its specified comparisons with the label operation, including the comparisons on cells. Apply (nat-c) on the tree to that arrow and then §1. This gives the value of a pure term on the totals **over the cut map of labels**. At successive cuts use the pasted comparisons. Compatibility with the direct comparison follows from determination for substitution as in §1 and the label calculation. This also describes the operation on maps of such diagrams preserving the projections. The relevant triangle is naturality at a composite of diagram maps, not a claim that a choice of lift through a projection is unique.

Now take all leaf labels to be S. Restrict each edge along S → S raised to its leaf list. At an empty list this is pullback from 1. A cut operation restricts to a map over S on the indexed tensor of the restricted inputs. Indeed first change the label of each block by the diagonal, using [the tensor pullback lemma](../../fibrewise-tensor.md#1-pulling-a-tensor-back-along-one-factor) independently, then restrict the resulting list along the common diagonal. Their composite on labels takes one copy of the argument for each original leaf. The triangle with the output projection just constructed supplies exactly the required lift into the output pullback. Faces and maps of diagrams restrict by the same triangles. These constructions use paths over the label maps, including for higher cells. Formation of a pullback with its displayed comparisons is functorial by the universal property. It supplies the comparisons for a further map R → S.

## 3. Arbitrary vertex operations

Let X be the given indexed diagram on a tree T. Construct an independent diagram D as follows. At an input take the given total object over S. At a vertex take as new outgoing object the ordinary tensor of the incoming objects with the free globular shape of that vertex in its assigned gap. A vertex without cells just uses the tensor of the inputs. For the generating maps and cells use the universal diagram. Project to the product of the underlying labels by deleting the shape and using the incoming projections. The indicated label comparisons on the generators are the restriction of this very map, by the free-shape and tensor rows.

The diagram D is free with the leaves fixed, also over its labels. To give its map to another independent diagram with prescribed maps at its leaves, extend up the tree. At each step the map of the outgoing tensor with its comparison on the entire vertex diagram has contractible choice by [diagrams as inputs](../../../spec/kernel-summary.md#6-objects-with-a-universal-property-ch-9-93-ch-6) and the pair and unit rows. For the projection triangle apply the same rows to its boundary in the label product. Its value on the generators is part of the supplied vertex squares. This proves the relative assertion. After restriction to S the diagram is still free as an indexed diagram, since the tensor at each vertex restricts to the indexed tensor with that fixed shape. In particular it has an evaluation to X with the identities on the leaves.

To evaluate a pure operation with the outside leaves as inputs, take the restricted operation of §2 on D and postcompose with this evaluation on the output. A face is treated at its own cut. Here is the substitution verification, which is necessary for this recipe to give the types of the actual rule.

* For an independent diagram E, evaluation of this recipe on its restriction agrees with restriction of ordinary evaluation on E. Map the free independent diagram on the **restricted** input objects to E on totals by the pullback projections on the inputs. If the input labels of E are products, the label maps repeat S in the corresponding blocks. Extend on generators as above, using the product comparisons. The restricted extension is the indexed evaluation, by agreement on generators. Apply §2 to this map. This proves the comparison with its boundary, also for a diagram of maps. A cut whose external edges are internal edges of E uses precisely this version with product labels.
* The recipe respects a morphism of indexed diagrams. First map the free diagrams by the given maps on the leaves. The two resulting evaluations to the target diagram agree **with their generator comparisons**, since those are the prescribed vertex squares of the morphism. Use §2 on the free diagrams and this comparison of evaluations. For a composite of morphisms the two ways of comparing evaluations agree by uniqueness relative to the same generator data. Induct through the vertices to obtain the corresponding higher comparisons.
* In a substituted occurrence c[ρ], the earlier terms ρ form a diagram on the smaller pattern. On the free independent diagram of the whole occurrence take ρ on totals, with the label comparisons of §2. By the first bullet and induction on the earlier terms this restricts to their indexed values. Evaluate c there by the first bullet. Apply the second bullet to the map from this diagram to ρ evaluated in X induced by the evaluation to X. This identifies the recipe for the whole occurrence with the one on the substituted inputs. For a variable it is exactly the generator comparison. The identifications on earlier faces are the same calculations on their subexpressions. Where a route is subdivided, use the composite comparison of the second bullet and the substitution comparison of §2, with those faces fixed. This is induction on the finite derivation of the substituted tree, with all term arguments and their displayed types.

In particular, for a primitive coherence the recipe on its free diagram gives a cell with the required two ends after these face identifications. It applies in the gap of the original cell. No cell is moved across an independent noninvertible input. All the constructions compare under a further restriction: on free diagrams use the map of totals from the new leaf pullbacks, then the comparison on generators. At S = 1 the first bullet recovers the original coherence with its boundary. This last comparison matters because an arbitrary operation of the correct type on families would not be enough for point evaluation.

## 4. Contractions

A contracted pair y,c in (coh′) is interpreted by a pair of data of the expanded telescope with an identification to the prescribed data. For objects this uses equivalences over S and (eqv) on the total map. The triangle identifies the transported projection. For cells it includes the path on the projection comparison. These are contractible pairs by cylinder induction, including the extra comparisons, in dependency order. For an ordinary (coh) on a pattern Θ keep its specialization coh_Θ[κ] at the centre. It is pure over the contracted bare tree, with identity substitutions. It need not be literally the head for the smaller pattern. Use §§1–3 there, then transport out along the free pairs before substituting any actual arguments. In particular the substituted identifications need never be reflexivities. For general (coh′) use the ordinary pattern term with its displayed substitution at the centre. The centre comparison is (coh-β) with the comparisons of the contractions. Any two comparisons under restriction having this value at the centre agree by the very same contraction. This treats patterns with equivalences between object variables as well. In particular at an object identification the contracted pure case is on a singleton object, since the tree has distinct edge variables and the coherence case requires full support. Use the reflexive identification of the family there. The comparison with the specialized ordinary term at 1 is pure coherence on that singleton. A cell with two previously fixed ends has nowhere been contracted as a free pair.

## Rocq status

The [arrow comparisons](../../../rocq/Core/ArrowOfPath.v) give ordinary
derivations for the compatibility of the directed arrow of a path with
whiskering on each side and with composition. The
[whiskering](../../../rocq/Core/GroupoidArrowWhiskering.v) and
[composition](../../../rocq/Core/GroupoidArrowComposition.v) proofs
show the corresponding compatibility for conversion from arrows to
paths over groupoids.

The [binary product proof](../../../rocq/Core/BinaryProductMaps.v)
compares maps from paths of their two projections. It types the
projection law of the last-structure unit at both legs. The
[product groupoid proof](../../../rocq/Core/BinaryProductGroupoid.v)
factors the product projections through the free groupoid to give a
retraction. Its [retract lemma](../../../rocq/Core/GroupoidRetract.v)
produces both the path and its comparison with the original arrow.
The finite ordered product of groupoid labels carries these data,
with a terminal object at the empty list and the given object at a
singleton. Ordinary [pullbacks of groupoid labels](../../../rocq/Core/GroupoidPullbackData.v)
also carry the two groupoid witnesses.

[Ordered product diagonals](../../../rocq/Core/OrderedProductDiagonals.v)
are typed for every finite arity, with the path to the identity at each
coordinate. [Tensor label projections](../../../rocq/Core/TensorLabelProjection.v)
delete either input of a binary tensor by using the corresponding residual.
[Indexed tensor formation](../../../rocq/Core/IndexedTensorFormation.v)
iterates the binary construction with independent labels and pulls back
along the diagonal. Its empty source is the base and its singleton
source is the given family. [Indexed tensor projections](../../../rocq/Core/IndexedTensorProjections.v)
give the map into a factor at any position and its specified triangle over
the base. The proof [reads the labels of the independent tensor](../../../rocq/Core/IndependentTensorCoordinates.v)
in order and projects the pullback square to that coordinate.
[Finite indexed tensor maps](../../../rocq/Core/IndexedTensorMaps.v) combine
maps of the inputs with their label triangles over a common map of
groupoid bases. Their proof uses
[naturality of the ordered diagonal](../../../rocq/Core/OrderedPowerMaps.v)
and the ordinary diagonal pullback. The
[forward restriction comparison](../../../rocq/Core/IndexedTensorRestriction.v)
maps the tensor of the restricted inputs into the restriction of the
tensor and computes its two projection paths. Its inverse and the
indexed pasting construction remain paper derivations.
[Binary tensor maps](../../../rocq/Core/TensorMaps.v) act on two input maps
with a path at their generator. The ordinary first-structure unit compares
an arbitrary map to the recursor from its value at the generator, and
gives postcomposition of recursors. [Planar multimap comparisons](../../../rocq/Core/PlanarMultimapComparisons.v)
compare substitution into the two slots with planar postcomposition,
with a path of the outer operation, and with successive input substitutions.
The [composition comparison](../../../rocq/Core/MultimapPostcomposeBridge.v)
relates the ordinary composite at a list source to explicit planar
postcomposition. The proof determines both at the identity using the
unit calculation. [Binary tensor maps preserve identity and composition](../../../rocq/Core/TensorFunctoriality.v)
by comparisons at the generators. They [preserve paths and equivalences](../../../rocq/Core/TensorMapPaths.v),
with both inverse laws and a comparison identifying the directed map of
the resulting equivalence with the tensor of the given maps.
[The binary label projections commute with tensor maps](../../../rocq/Core/TensorProjectionNaturality.v).
The recursor comparison uses the original deletion operations at the generators.
Precomposition and postcomposition in the binary residual identify the two
identity points with the retained map, and substitution in the discarded
input preserves the terminal constant. The
[dependent-elimination review](directed-universe-dependent.md#rocq-prerequisites-from-the-independent-reading)
identifies the comparison of cells across vertices as a prerequisite for
replaying the indexed mixed-square proof in the ordinary kernel.
