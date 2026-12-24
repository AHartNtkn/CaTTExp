# CaTTExp in Rocq

The plan and status of the formalization are in [port-scope.md](../notes/port-scope.md). `Design/` holds the
prototype of the kernel with formers ([rocq-kernel-design.md](../notes/rocq-kernel-design.md)); it only computes,
and nothing may depend on it. The project pins
Rocq 9.3.1 and its standard library 9.2.0 in `cattexp.opam`:

```sh
cd rocq
opam install --deps-only .
rocq makefile -f _RocqProject -o Makefile.rocq
make -f Makefile.rocq
```

**Before merging a pull request that touches `rocq/`**, run `./premerge.sh` right before the merge, with the
branch checked out and committed. Two pull requests that each build alone can break `main` together. The script
merges current `main` into the branch, rebuilds the files that depend on a change on either side, starts again if
`main` moved in the meantime, and pushes the branch only if the build passes. Then merge the pull request at once, if
its review has passed. Whoever merges runs it, an author or a reviewer.
A build with `make vos` is not enough, because it skips proofs.

In a container without Rocq, `sh rocq/setup.sh` installs it, and `. rocq/env.sh`
puts it on `PATH`.

The S139 universe port starts with the literal mere-closure proposal and its
closed declaration order. The development is on `rocq/directed-universes`. See the [universe proposal](../notes/conjectures/outbox/directed-universe-mere-closure.md)
and the [hierarchy](../notes/conjectures/outbox/directed-universe-hierarchy.md).

- `Core/UniverseRepresentations.v` gives the generating-family entries and
  the equivalence data for two pullbacks over a test object.
- `Core/UniverseFamilyMaps.v` constructs the last structure for a pair of
  labels and a map of the corresponding families. Its evaluation lifts to
  the target comma with a checked comparison over the label.
- `Core/UniverseEquivalences.v` adds two one-sided inverses and their
  round-trip laws, including the comparisons on the comma arrows. It
  uses the ordinary core entries on the representing carrier.
- `Core/UniverseRepresentationLift.v` checks the ordinary lift comparison
  at the projection entry and proves its typing at any test cone. It also
  proves that the complete generating data form a typed substitution.
  `Core/StructuresGenerated.v` supplies that theorem for ordinary first
  and last signatures, including based first signatures.
- `Core/UniverseRepresentationUnit.v` proves formation of the generic
  test-morphism context and types the ordinary last unit comparing a test
  morphism with the canonical lift. The comparison specializes along any
  typed substitution. The formation proof uses the prefix derivations
  certified by `Core/ContextCheckCache.v`.
  `Core/UniverseRepresentationArguments.v` types the full canonical lift
  substitution, including all operation and cell entries, and specializes
  it at any representation test cone.
- `Core/UniverseClosure.v` gives the diagram with its fibration data, the
  two generic fibres, and their specialization at a closed diagram.
  `Core/UniverseIdentityDiagram.v` forms a diagram with an identity middle
  leg for any typed family over a groupoid. Closed instances with
  available names eventually pass the diagram checker.
- `Core/UniverseMembership.v` gives membership as inverse data for the
  ordinary relative image projection.
- `Core/UniverseDeclarationTypes.v` assembles the generator and closure
  conclusions from that image and the representing last signature.
- `Core/UniverseDeclarations.v` checks generation in declaration order.
  Each generation takes one closed seed and appends the generating
  family and seed membership. Its rows use the ordinary kernel table
  and the two fill operations. The checker is sound and accepts every
  derivable generation given enough fuel. Later declarations preserve
  earlier rows and their typings.
- `Core/UniverseClosureChecking.v` checks a mixed list of generations and
  literal closure declarations. It checks the closed diagram and reads
  external object slots from each presentation, then checks both image
  fields before committing the declaration. The soundness theorem records
  the typing of all those premises and of the admitted fields.
- `Core/UniverseSlotSpecification.v` specifies external occurrences in
  signature order, with separate rules for object parameters, operation
  and cell endpoints, and recursive descent. The soundness and
  completeness proofs cover plain, based and graded signatures, nested
  open parameters, fixed coefficients, comma extensions and pullbacks.
  The ordinary formation row still checks the whole graded telescope.
- `Core/UniverseProgramSpecification.v` gives fuel-free typing and
  occurrence judgments for both generic presentations and for whole
  literal declaration programs, with soundness and eventual completeness.
  A checked program can be split at a declaration boundary. Each
  declaration appends one field block, and any admitted suffix preserves
  earlier typing. A fuel-free literal program also supplies a checked
  typing registry by constructive search for sufficient fuel.
  `Core/UniverseFamilyFields.v` locates and types earlier
  generated families. `Core/UniverseDeclaredRepresentations.v` types their
  representation projections for actual closed diagrams.
  `Core/UniverseMembershipFields.v` and `Core/UniverseClosureFields.v`
  type both appended fields of literal closure from those premises.
  `Core/UniverseMembershipTransport.v` transports these two witnesses
  along a path between family arrows with the same endpoints.
  `Core/UniverseIdentityMembership.v` applies the transport at the right
  unitor of an admitted literal closure whose middle leg is an identity.
  `Core/IdentityFibrePresentation.v` uses the direct identity pullback
  comparison to supply the terminal presentation of the first fibre with
  an empty slot list. `Core/UniverseIdentityClosure.v` takes the ordinary
  presentation of the second fibre and derives both membership witnesses
  in the registry extended by one literal declaration.
  `Core/UniversePresentationExtension.v` weakens literal presentations,
  memberships and diagrams under inclusion of declaration fields.
  `Core/UniverseIdentityClosurePair.v` checks two independently
  presented identity closures in sequence and types both pairs of
  membership witnesses in the final registry.
  `Core/CommaMorphismComparison.v` compares the converted comma arrow
  with the precomposed target path moved along both leg comparisons.
  `Core/CommaRawMorphism.v` derives comma-lift fusion from the
  compatible displayed arrows and proves the law at both legs.
  `Core/ConeLegReadings.v` and `Core/CommaLegReadings.v` identify the
  projection paths used by the carried-cone proofs and the ordinary
  lift rows.
  `Core/CommaPullbackInverse.v` and `Core/CommaPullbackOtherInverse.v`
  derive the two round trips over a groupoid. Their equivalence in
  `Core/CommaPullbackEquivalence.v` compares its underlying arrow with
  the ordinary map from the comma to the pullback.
  `Core/ConeUnitProjection.v` proves the projected unit laws for
  comma and pullback lifts. `Core/CommaRoundTripProjection.v` and
  `Core/PullbackRoundTripProjection.v` give both round trips with
  prescribed paths over both projections.
  `Core/PullbackCompositionCoherence.v` compares the cone paths for
  direct and consecutive restriction using the ordinary associator
  and the two lift compatibilities.
  `Core/PullbackCompositeRoundTrip.v` derives the round trip on the
  composite pullback. `Core/PullbackCompositeProjection.v` gives
  the prescribed comparison over the final base.
  `Core/PullbackBridgeProjection.v` proves the right-leg law of an
  arbitrary pullback map's reconstruction. `Core/ConsecutiveInnerRoundTrip.v`
  identifies the inner component of the other round trip and
  `Core/ConsecutiveInnerProjection.v` gives its path over the
  intermediate base. `Core/ConsecutiveOuterRoundTrip.v` derives the
  round trip on the consecutive pullback and
  `Core/ConsecutiveOuterProjection.v` gives its prescribed path over
  the final base.
  `Core/CommaConsecutiveRestriction.v` composes these comparisons
  with the comma–pullback comparisons to give inverse maps for
  comma restriction across two groupoid bases, with their triangles
  over the test object.
  `Core/SectionConeEvaluationPath.v` compares the lifts of two section
  cones with the same test map when their evaluations and triangles
  agree by compatible paths.
  `Core/SectionMonicCones.v` constructs this path for any two cones
  over a fixed test map into a monic section leg and computes its
  projection over the base.
  `Core/SectionConeReconstruction.v` turns an arbitrary section map
  over a test map into a full cone and recovers the map from its lift.
  `Core/SectionLiftEvaluation.v` reads the evaluation and last triangle
  of an ordinary section lift from its raw components. It compares the
  raw base component with the one obtained from the usual base triangle.
  `Core/SectionLiftEvaluationBeta.v` proves that evaluation of this lift
  recovers the supplied evaluation with its prescribed family triangle.
  `Core/SectionEvaluationPrecompose.v` preserves this comparison when
  restricting a section. `Core/SectionPrecompositionAssociativity.v`
  compares two successive restrictions with restriction along the
  composite, including the triangle. `Core/SectionPrecompositionRoundTrip.v`
  cancels two restrictions from a path of the composite to the identity
  with its specified projection. `Core/SectionConeFromComparison.v`
  lifts a comparison of evaluations and triangles and computes its
  projection over the test map.
  `Core/SectionMapPostcomposition.v` gives the induced map of section
  objects and its evaluation comparison with the family triangle.
  `Core/BasedSectionObject.v` forms the pullback of section objects
  used for based carriers. `Core/BasedSectionAmbientEvaluation.v`
  gives the evaluation over the ambient groupoid and its projection
  to the fixed family base. `Core/BasedSectionAmbientTestComparison.v`
  computes the label comparison between the two paths around the
  section pullback square. `Core/BasedSectionBaseEvaluation.v` compares
  the evaluations of those two paths in the base sections with their
  triangles over the fixed family. `Core/BasedSectionInput.v` maps the evaluation
  domain to the original based family domain with both projection
  triangles. `Core/PullbackTestCompositeRestriction.v` compares consecutive
  restriction with the change of test that uses the reflexive label
  triangle. It computes the comparison at both pullback projections.
  The comparison over the full based carrier
  and its universal property remain to be proved.
  `Core/SectionReconstructionProjection.v` gives both projected laws
  of the reconstruction in the full cone context.
  `Core/SectionProjectionMonic.v` proves the diagonal and projected
  law of the section projection for a monic section leg.
  `Core/CoverBaseChange.v` uses it to prove pullback stability of
  covers over a groupoid in the ordinary kernel.
  `Core/RelativeImageChangeOfBase.v` proves the comparison of the
  two relative images over the new base when given groupoid data on
  the original image, with both projected inverse laws.
  `Core/PullbackMapsFromCones.v` compares maps into an ordinary
  pullback from compatible reconstructed cones and proves that the
  comparison projects to the supplied path over the base.
  `Core/UniverseProgramRelabel.v` proves that inserting
  field blocks preserves declared field lookup under renumbering, that
  renumbering commutes with local substitution, and that references
  available in the earlier prefix are unchanged. The same file proves
  preservation of raw equality tests, variable lookup and the ordinary
  pasting and coherence inputs. Typing preservation
  for pure renumbering of the ordinary rows still needs a proof.
  `Core/UniverseBodySubstitution.v` proves that replacing opaque fields by
  closed bodies of their translated types preserves ordinary derivations
  and the checker’s name guard when the replacement bodies are available.
- `Core/UniverseClosureExamples.v` exercises the two fibres of a closed
  fibration diagram, reuses the seed membership in both contexts and checks
  a second generation seeded by the first label groupoid. It rejects
  missing membership, circular evidence and use of a family before its
  declaration. It also checks open parameters and fixed bases of pullback
  targets. `Core/UniverseSlotExamples.v` covers nullary sources, covariant
  targets in based prefixes, nested last structures, graded signatures,
  fixed pullback legs, escapes across binders, and the fibre of a point
  inclusion into a discrete pair. `Core/UniverseCoverExamples.v` checks
  the ordinary identity cover and its triangle on the label groupoid
  of a checked seed generation.
- `Core/GroupoidRetract.v`, `Core/BinaryProductGroupoid.v` and
  `Core/GroupoidPullbackData.v` construct the two witnesses for
  groupoid retracts, ordered finite products and pullbacks.
  `Core/FreeGroupoidMaps.v` compares maps out of a free groupoid
  using their prescribed comparison along the unit.
- `Core/RelativeImage.v` constructs the relative image as an ordinary
  based first structure. `Core/UniverseImageSignature.v` proves that the
  generating data are typed and checks the factor and diagonal comparisons
  against the generated projection. The examples
  check formation, the generating data, the lift with its cells, and the
  comparison of a test morphism with the lift. They also check the map
  induced on pullbacks by a pair of maps over a fixed base.
  `Core/UniverseImageBaseChange.v` applies that map to the relative image
  unit and proves its comparisons at both projections. It also
  instantiates `Core/MonicCancellation.v`, which cancels against a monic map
  and identifies the projected path with the given comparison.
  `Core/UniverseCoverFactor.v` proves right cancellation for covers by
  factoring the composite through the relative image of its second map.
  `Core/CoverTriangles.v` extends cancellation to composites identified
  with the covering map by a specified triangle.
  `Core/CoverComposition.v` proves that covers compose.
  `Core/RelativeImageCover.v` proves that the map into the relative
  image is itself a cover. `Core/ImageCoverDescent.v` proves cover descent
  from the pulled-back map along a covering change of base.
  `Core/ImageCoverDescentTriangle.v` also accepts a covering source
  mapping into that pullback along a specified triangle.
  `Core/OrdinaryDeclaredTyping.v` embeds all six ordinary typing
  judgments into an arbitrary declaration registry. The row comparison
  also covers the plain and graded structure rules.
  `Core/UniverseDeclaredCoverDescent.v` derives both membership entries
  for a declared representation projection from the covering comparison
  triangle. Constructing that triangle from reindexed local presentations
  remains open.
  `Core/CoverTelescope.v` types the composite of any finite succession
  of already realized covering refinements.
  `Core/PullbackComposition.v` constructs maps in both directions between
  consecutive pullbacks and pullback along the composite, with their
  projection triangles. The inverse laws require a further comparison
  of the pullback cells. `Core/CommaMaps.v` gives the map of comma
  extensions induced by a map of spans with their triangles. It
  specializes this construction to restricting a source family.
  `Core/CommaRestrictionReverse.v` constructs the reverse map over a
  groupoid base and types its comparison at the test projection.
  `Core/CommaReconstruction.v` compares a map into an ordinary comma
  object with the lift of its compatible cone, including its arrow entry.
  `Core/ArrowOfPath.v` compares directed arrows of paths with whiskering
  on both sides and with composition.
  `Core/UniverseFamilyRestriction.v` restricts the evaluation of a family
  map along changes of both label bases, with its target triangle.
  `Core/FamilyEvaluationUnrestriction.v` types evaluations back in both
  directions after re-expanding a pulled-back source along a groupoid
  base change. The representation round-trip laws are still needed.
  `Core/IndexedTensorFormation.v` forms a finite ordered tensor over a
  groupoid. It uses deletion from tensors and
  `Core/OrderedProductDiagonals.v`, which checks the diagonal at every
  coordinate. `Core/IndexedTensorMaps.v` combines maps of the input
  families, carrying their label triangles to a triangle over the map of
  groupoid bases. `Core/IndexedTensorRestriction.v` constructs the
  comparison from the tensor of the restricted inputs to the restriction
  of the tensor, with its two projection paths. The inverse comparison
  and the indexed pasting rule remain open.
  `Core/PullbackFusion.v` types the composition of pullback lifts and
  computes its path at either projection. `Core/PullbackCones.v` uses
  that calculation to compare lifts of compatible cones.
  `Core/PullbackReconstruction.v` compares a map into a pullback with
  the lift of its cone. `Core/PullbackMonic.v` uses monicity to compare
  lifts of cones that agree on the base leg.
  `Core/PullbackMonicMaps.v` gives the pullback diagonal and its law over
  the new base for any monic map. `Core/MonicComposition.v` gives both
  witnesses for a composite of monic maps. `Core/MonicSection.v` obtains
  inverse data from the section of a monic map. `Core/IdentityPullback.v`
  verifies monicity of identity maps and gives inverse data for the
  projection of a pullback of an identity.
  `Core/UniverseImageRestriction.v` constructs the map from the image
  formed after restriction to the restriction of the original image.
  `Core/ExtensionSections.v` verifies the last signature for sections
  over a fixed comma extension and types its generators and lift.
  `Core/DependentProductPullback.v` types the two transposition maps
  for dependent products over a groupoid using the determined section
  action and comparing its evaluations over the family.
  `Core/DependentProductEvaluationRoundTrip.v` recovers a supplied
  evaluation and its family triangle. `Core/DependentProductLiftRoundTrip.v`
  recovers the original section with its triangle over the test map.
  `Core/DependentProductEvaluationComparison.v` compares evaluations
  of two section maps joined by a path with a specified compatibility
  between their test triangles. `Core/CommaPullbackFamilyRoundTrips.v`
  compares the displayed
  round-trip paths with those using the usual projection triangles.
  `Core/SectionExtensionActionArrow.v` derives the action on the comma
  arrow from the test label and both leg comparisons.
  `Core/SectionActionPullbackComparison.v` identifies the converted
  action with its ordinary pullback lift and computes both projected
  paths. `Core/SectionActionFromTestTriangle.v` compares the action
  for a supplied test triangle with the corresponding pullback map.
  `Core/PullbackTestCompositionPath.v` checks composition of the
  pullback maps with the pasted label triangle, and
  `Core/PullbackTestCompositionFamily.v` computes the path over
  the family. `Core/DependentProductTestNaturality.v` proves
  naturality of the evaluation map under a change of test domain.
  `Core/SectionActionTestFamily.v` computes the family projection
  of the underlying comparison of test maps.
  `Core/SectionEvaluationInsertRoundTrip.v` computes the family triangle
  after inserting a round trip between two restriction maps.
  `Core/SectionEvaluationCompareTestMaps.v` compares restrictions through
  a common evaluation using projected paths of test maps.
  `Core/SectionEvaluationCompleteTestComparison.v` pastes these ordinary
  comparisons and restores the chosen family triangles at both ends.
  `Core/DependentProductEvaluationRestriction.v` applies the calculation
  to one test using its comma and pullback maps.
  `Core/DependentProductTestFamily.v` compares evaluation under a change
  of test domain with its specified family triangle.
  `Core/MixedSquareMark.v` types the ordinary mixed square of a binary
  multimap. It derives the path and arrow reading from the inverse data
  and derives inverse data from the path and reading. It transports the
  mark along a parallel comparison and compares two marks with their
  arrow readings.
  `Core/GroupoidPullback.v` types the maps between the comma extension
  and the pullback over a groupoid, and proves the path comparison
  for converting the arrow of a path back to a path.
- `Core/PullbackShape.v` shares the pullback signature with `Core/Desc.v`
  and checks the dependencies of pullback sources over a fixed base.
  The naturality prefix in `Core/Structures.v` retains both map legs.
  The dependency test supplies both naturality rows at the free-variable
  prefix. Unfolding definitions preserves that prefix and the dependency
  test. Appending grade data preserves recognition of sources that use
  carrier maps. Duality interchanges the two directions of the pullback
  comparison cell and preserves recognition. The image tests check the
  generated source action in both directions and its identity comparison
  in the relative image signature. The ordinary first-signature checker
  accepts the diagonal entry and selects that action and comparison.

The fill and membership code use the ordinary relative image. The universe
checker uses the same fuel interface as the ordinary checker. Unique
classification and the oriented universe belong to the subsequent derived
development. The OCaml extraction entry point is `ExtractUniverses.v`.
Run it from a separate output directory after building the Rocq library.

```sh
# From rocq/
rocq_dir=$PWD
ocaml_dir=$(mktemp -d)
cd "$ocaml_dir"
rocq compile -Q "$rocq_dir" CaTTExp "$rocq_dir/ExtractUniverses.v"
ocamlopt -c $(ocamldep -sort *.mli *.ml)
```

The generated `UniverseClosureChecking` module provides declaration admission
and shared term checking against the admitted table.

`TypingWith.v` defines syntax-directed judgments relative to a signature and
a Boolean coherence side condition. `CheckWith.v` proves soundness and
completeness for the raw checker. `Pure.v` specializes it to the empty
signature and the variable form of the Gray rule. `GrayMarks.v` computes the
cell mark verdicts for terms without formers. `GrayMarksSubst.v` proves
that both verdicts are preserved by substitutions respecting annotations.

The metatheory includes weakening, substitution, type uniqueness,
presupposition, identity substitutions, and suspension. Generic suspension takes
preservation of the side condition as a premise. `CattSuspension.v`
discharges that premise for Finster–Mimram CaTT. The generic substitution
theorem takes closed constant types, presupposition also takes well-formed
constant types, and generic checker completeness takes reflexive constant
equality and complete constant-validity decisions. These are theorem premises.
`Print Assumptions` reports no global axioms for the main proofs.

`Duality.v` defines the total duality D = D_{2,3,…} of `notes/kernel-duality.md` on raw syntax: dual_ty, dual_tm, dual_ctx, dual_sub and dual_data. D reverses cells of dimension ≥ 2 and keeps variables and the order of entries. Formers map their kind by a parameter dk; for DESC this is v = + ↔ v = −. A coherence is dualized through a coherence duality (cd, ct, cq): the dual pasting context, the dual type, and the reordering of the arguments. The proved laws are:
- `dual_subst` (`dual_subst_ty`, `dual_subst_tm`, `dual_compose`): D commutes with substitution;
- `dual_invol`: D is involutive on terms whose coherences are over pasting contexts and have as many arguments as their contexts have entries, given that (cd, ct, cq) and dk are involutive at pasting contexts, and that cd preserves pasting (`cd_pasting`);
- `dual_wf_ctx`, `dual_wf_ty`, `dual_wf_tm`, `dual_wf_sub`: D preserves the typing of TypingWith.v for any signature and side condition, given `dk_ty`, `dk_valid` for constants and `coh_dual` for coherences. `coh_dual` is the whole coherence case and asks five things of a valid coherence: cd D is a pasting context, the dual type is well formed in it, the side condition holds of it, the reordered dual arguments are a well-formed substitution, and its type is the dual of the original type.

TypingWith.v has typing rules for variables, coherences and constants only. So `dual_wf_*` says nothing about the formers BREP, FULL, SUB or DESC: for them only the raw map (through dk and dual_data) and its substitution law are proved. Typing for formers under D is open.

`ct D X` acts on the already dualized coherence type X and moves it along the variable correspondence to `cd D`; its laws are `ct_invol` and `ct_dual` (it commutes with D).

`PasteTree.v` and `PasteDual.v` instantiate (cd, ct, cq) for Finster–Mimram pasting contexts:
- `PasteTree.v`: Batanin trees as binary forests; `ctx_of_pasting` (the context of a forest is a pasting context); `pasting_tree` (every pasting context is the context of a forest: the pasting rules run as a balanced word of pse/psd moves); `parse` and `parse_ctx_of`, `pasting_parse` (the forest is computed back from the dimensions of the context).
- `PasteDual.v`: forests labelled by the variables; `ldual_root`, the dual, which reverses each chain of cells of dimension ≥ 2 (on unlabelled forests it is the reversal of the children of every node of depth ≥ 1, `erase_ldual_root`); `ldual_root_invol`; `dual_perm`: the dual context is the original context with D applied to each entry, up to the order of entries and with the same variables. The instance is `pcd` (the dual pasting context), `pcq` (entry j of `pcd G` comes from entry `pcq G j` of G) and `pct` (substitution along the inverse correspondence). All the premises of `dual_invol` are proved (`pasting_dual_invol`). `pasting_coh_dual` proves `coh_dual` from one premise, `side_dual`: at well-formed coherences (pasting D, `wf_ctx D`, `wf_ty D (arr A t u)`), the side condition holds of the dual coherence. So `pasting_dual_wf_tm` and `pasting_dual_wf_ty` say that D preserves typing for any side condition that is symmetric at well-formed coherences. The premises are needed: for raw types `side_dual` fails for the Gray side condition, because reordering a coherence with too few arguments loses entries (the 7-of-9-argument example in `GrayDualExamples.v`). They assume that constant types are closed and well formed (as in `DerivedWithBase.v`).
- `PasteOrder.v`: `pasting_order`, the order of a pasting context computed from its entries listed in any order (`pasting_order_found`). `canonical` is that order if there is one, and the given order otherwise (`canonical_found`). The coherence rule lists what is left after a contraction with it (`Core/Contract.v`).

`GrayDual.v` proves `side_dual` for the Gray side condition (Theorem D2): `gray_side_dual`. D keeps the objects and the order of the hom factors and reverses the cells of hom dimension ≥ 1. So:
- the cells of the dual context are the renamed cells of the original, with source and target exchanged (`cells_pcd`, `homs_pcd`);
- pieces and chains below the top swap sign (`piece_dual`, `chain_dual`);
- maximal chains, lower chains and face closure do not depend on the sign (`maximal_chain_dual`, `lower_chains_dual`, `close_faces_dual`);
- the supports of dual terms are the renamed supports (`supports_dual`);
- `coherence_case`, `variable_full` and `ends_ok` are invariant, with the two ends exchanged.

Hence `gray_dual_wf_tm` and `gray_dual_wf_ty`: D preserves Gray typing, meaning typing of variables, coherences and constants (TypingWith has no rule for formers, so this is not yet duality for the full kernel; that is ledger item (R-form)), for any signature whose constants have closed, well-formed types with well-formed coherences and a dual constant (`dk_ty`, `dk_valid`). `pure_gray_dual` is the case with no constants, where no premises are left. `Print Assumptions` reports no axioms. `GrayDualExamples.v` (from the honesty review) runs `infer_pure` on whiskered composites, the interchanger, the vertical associator and their duals, and refutes the raw `side_dual`.

The duality D on the earlier kernel, with formers and marks (`Kernel/Dual*.v`), was removed on 2026-12-23. D on the kernel without marks is in `Core/` (`Core/DualCoh.v`, `Core/ContractDual*.v`).

`Kernel/Ind.v` has (CYL-ind), induction on invertible cylinders (spec 03 §3.9), at one entry of the parameter telescope: `ind` and its computation cell, for an entry of any dimension, with or without the marks inv and ps on the entry. It is a former of `Kernel/Names.v`, so substitution, conservativity of definitions and the decision of typing cover it. A is a type of cells only; the uses at mark judgments, (S-conj) among them, are not covered, and an entry marked by a user scheme is refused. That the rule at one entry gives the rule for every telescope without entries marked by a user scheme is argued on paper (`notes/cylinder-induction.md` §1.1). `Kernel/IndExamples.v` derives from it, without (DES), the inverse of an inv cell with both cancellation cells, the inv cell f⁻ ⇒ g⁻ for an inv cell f ⇒ g between inv 1-cells, and the action of W ⊗ Dᵏ.

`CylinderMoves.v` checks the argument that the rule at one entry gives the rule for every telescope (`notes/cylinder-induction.md` §1.1, Lemma 0 and Proposition 0). It takes the rule and its computation cell as an interface over arbitrary Rocq types and does not use Rocq's equality. It also derives the rule at a type with two entries and the rule for goals with variables that depend on the entry (`notes/ind-without-marks.md` §§1.2–1.3). It is not a derivation in the syntax of `Kernel/`, and marks are not in it. No axioms.


`Density/CounitUnique.v` proves that in a strict 2-category the counit of an adjunction is determined by the two adjoints and the unit. It uses one triangle identity for each of the two counits. It is a port of `archive/agda/src/CaTTExp/Density/CounitUnique.agda`, and `notes/groupoid-core.md` §1.12 uses it. The 2-category is a record of words in i and p with whiskering and interchange, and is not tied to the kernel. The (∞,ω) form of the statement and the step from it to the epimorphism C → R are not formalised. No axioms.

## Parity export

`checker/cross-check-rocq.sh` runs everything in this section on the current
vignettes: it exports the claims, translates them and checks them in Rocq. The
single steps follow.

Produce `checker/agda/KcheckCross.agda` with the `kcheck --agda` command in
`checker/cross-check.sh`. From the repository root, translate the exported
claims and check them in Rocq:

```sh
python3 rocq/cross_check.py checker/agda/KcheckCross.agda > rocq/KcheckCross.v
(cd rocq && rocq compile -Q . CaTTExp KcheckCross.v)
```

The run of 2026-12-22 checked 1,303 side conditions, 1,303 typing verdicts and
996 cell mark verdicts.

`cross_des.py` reads the integrated `KernelCross.agda` export and replays
claims whose complete dependencies are in CaTT and DES. The same run agreed on
82 accepted terms, 1,080 invertibility verdicts and 20 rejections.

```sh
python3 rocq/cross_des.py checker/agda/KernelCross.agda > rocq/DesCross.v
(cd rocq && rocq compile -Q . CaTTExp DesCross.v)
```

For compiled parity, pass `--extract` to `cross_check.py` and compile the
resulting Rocq module. The flag is also available with `cross_des.py`.
Extraction emits `cross_runner.ml` and its interface.
A driver can use `List.for_all Fun.id Cross_runner.parity_verdicts` to check
the exported verdicts. The native OCaml build of the full export used
`ulimit -s unlimited` and `OCAMLRUNPARAM=l=134217728`.

## Compiled certificate checker

`DagSchedule.v` validates typing claims in dependency order. Coherence
applications can compare their instantiated types directly on table
references. `DagMarks.v` validates cell mark claims against the same table.
`DagQueryEq.v` compares independently numbered root queries using a
checked alignment. Each procedure has a Rocq soundness theorem.

Build and run with OCaml from the `rocq/` directory:

```sh
rocq compile -Q . CaTTExp ExtractReference.v
ocamlopt -o cattexp-reference reference_checker.mli reference_checker.ml reference_main.ml
python3 dag_query.py --scheduled \
  --query-table ../archive/agda/src/CaTTExp/Generated/DagSmallQTable.agda \
  ../archive/agda/src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.txt
./cattexp-reference --catt DagReferenceCheck.txt
```

Use `--catt` for Finster–Mimram CaTT certificates, including DagSmall, DagMid
and Horiz3 query 2. This mode caches head free-variable sets. The default
uses the direct directed Gray rule and caches term supports by table ID.
`--symbolic` uses the verified cache for small supports and keeps larger
products factored. All three modes use a short reference comparison before
starting the memoized comparison for a larger instantiation.
Convert native mark claims with `dag_query.py --marks` and pass the result
with `cattexp-reference --marks MARKS FILE`.

To check a certificate in Rocq against a separately encoded query, emit
packed primitive strings. The generated module contains a Boolean check
and a theorem asserting the existence of a derivation at the independent
query's type:

```sh
python3 dag_query.py --rocq --packed --scheduled \
  --query-table ../archive/agda/src/CaTTExp/Generated/DagSmallQTable.agda \
  ../archive/agda/src/CaTTExp/Generated/DagSmallData.agda > DagReferenceCheck.v
rocq compile -Q . CaTTExp DagReferenceCheck.v
```

`--theory gray` selects the two-tier rule for an Agda export. Include
`--with-marks` when its data includes mark claims. `--native` selects Rocq's
native evaluator on installations built with native evaluation. In an
opam switch, install `coq-native` to enable that evaluator.

`kcheck --dagjson` exports can go directly to the Rocq checker. JSON
defaults to Gray and includes any exported mark claims. `--problem`
selects the zero-based item from the export:

```sh
python3 dag_query.py --rocq --packed --problem 20 examples.json > Examples.v
rocq compile -Q . CaTTExp Examples.v
```

The program exits with 0 for acceptance, 1 for a rejected certificate, or 2
for malformed input. The Python adapter and OCaml reader are trusted to
transport the intended data. The executable also relies on Rocq extraction,
the OCaml compiler, and the runtime. Rocq certifies the decoded input.
The producer's claimed typing, mark values, ordering, and query alignment
are all checked.
Packed Rocq proofs also trust Rocq's primitive strings, primitive integers,
primitive arrays, and the selected evaluation backend. The decoder uses a
shared array for the binary reference values. The theorem concerns the decoded
certificate and the independent query, and the decoder's success alone
proves no typing judgment.

The full Horiz3 theorem audit lists `PrimString`'s `string`, `length` and
`get`, `PrimArray`'s `array`, `make`, `get`, `set` and `length`, and
`PrimInt63`'s `int`, `add`, `sub`, `mul`, `lsr`, `land`, `eqb`, `ltb` and
`leb`. The checker soundness theorem over decoded inputs is closed under
the global context.

The compiled checker accepted DagSmall and the 18,794-item DagMid against
their separate query tables and accepted all 66 typed mark exports from
the numbered vignettes. Both certificates also passed inside Rocq with
the same optimized CaTT checker.
It rejected mutations to the root type, a typing claim, the query alignment,
and a mark verdict.

The repository's two deliberately bad cone claims can also be replayed.
The adapter reads the wrong node-type claim and the wrong oracle-answer
claim from the committed data and supplies their correctly typed controls:

```sh
python3 verify_negatives.py --exe ./cattexp-reference
python3 verify_negatives.py --rocq > ConeNegatives.v
rocq compile -Q . CaTTExp ConeNegatives.v
```

`cattexp-reference --shared FILE` checks a kernel certificate of `kcheck --rocq-ops DIR --rocq-shared`: the operations rows, then a line `schedule` and one action per line (`0 b n c` a context, `1 h` a head, `2 kind value` a former's premises, `3 b n c t s₀ t₀ …` a claim; zero-based ids), with `check_shared` (`Kernel/Shared.v`). The format is described in the project folder's `rocq-handoff/kernel-certificates.md`. With `SHARED_TRACE` set, it also prints how many actions were accepted.

## Theorems and remaining scope

`GraySupport.v` defines the direct variable-form Gray rule.
`GraySymbolicRule.v` proves that the symbolic rule gives the same verdict,
and `GrayFast.v` proves soundness and completeness of the symbolic typing
checker. Factored supports avoid materializing products of tuple sets.
Use `cross_check.py --symbolic` to evaluate this checker on the parity
export. The direct implementation ran faster on that export.

### The kernel with formers

*Removed 2026-12-23:* the files of `Kernel/` that nothing current needs, with `Equiv/` and `Descent/`, which encode rules that have left the spec (FULL, SUB, (G-abs), marks and certificates, fibration types and descent, the former rules refl, (ind) and (path)). The last commit that has them is 8151b0a9a2f667587a59fb17e05ebc3fe95bfe01. Statements among them that still make sense in the current spec, and have no counterpart in `Core/`, are rows of `notes/open-issues.md` (S116). What is left of `Kernel/` is used by `Naturality/`, `Closing/`, `Surface/` and the reference checker, and goes with them.

Every former is a closed head `former k I σ`: a name, a closed index, and a
substitution for its arity. `Kernel/` has one typing judgment and one checker
for all of them. A former is a value of `rule_of k I`, a record with its
premises, arity, required marks, result type and declared marks (`Rules.v`).

| File | Content |
|---|---|
| `Rules.v` | the record, scoping, and what a coherence may mention |
| `Worlds.v` | the instance at which marks are read, moving between instances, and the record of a kernel: rules, hook and evidence |
| `Marks.v` | the mark judgment, read in a world, and its growth with the world and the kernel |
| `Typing.v` | the judgment `ok_tm`, and the checker with soundness, completeness and refutation |
| `Substitution.v` | derivations in a larger kernel or a stronger world, substitution, weakening |
| `Presupposition.v` | a typed term has a well-formed type |
| `Definitions.v`, `Registry.v` | opaque definitions. Unfolding them keeps types and at least the marks, for every table that `define` builds |
| `Names.v` | the names the kernel has now, (DES), multimaps, (SLOT-coh), BREP and opaque definitions, and the theorems above for them; a pure CaTT derivation, and a verdict of CaTT's checker, is one of the kernel along the inclusion of the empty set of names (`pure_kernel_typed`, `pure_kernel_infer`, with `Embed.v`) |
| `Shared.v` | the shared checker for kernel certificates: each row is checked once, in an untrusted order, against claims recorded per world (`check_shared_sound`). A former's premises are checked once at its generic world, where only the parameters' declared marks hold, and hold at every use by monotonicity (`premises_from_generic`); premises that need the arguments' marks are checked at the use. The arity marks of a former, the root's verdict and opaque bodies are still read on the unfolded term |
| `Multimap.v` | chapter 8 (R8): the list former ⟪S₁ … Sₙ⟫ for n ≥ 2, so a singleton is never formed, the empty list ⟪⟫ (`mm_nil`), and planar substitution, as heads with no premises. A multimap (L ▸ Z) is a term of type ⟪L⟫ → Z, also for L empty; the list objects are an encoding of the judgment and occur only as sources of multimap types (closed trees with nullary vertices: `PlanarTreeExamples.v`). The substituted list Φ is nonempty until ⊤ exists. Marks of multimaps are not encoded yet |
| `SlotCoh.v` | chapter 8's (SLOT-coh), bare form: a head over a planar context Π (objects and nodes ⟪L⟫ → Z) at a cell type s ⇒ t between multimaps built from nodes, planar substitution and L's composites of chains. The side condition compares the faces' planar trees (preorder token lists) and asks that every node occur in both faces and every object in a type. Premises check Π and the type, which are pieces of the index, so its rank is 0. Each substituted tree must have as many leaves as its typed list has entries. Examples: interchange of disjoint slots, and planar substitution against L's composite, accepted; distinct nodes, a list object read as several leaves, a type of maps between objects (the X₁ → X₀ reversal), and an unused node refused. Not yet: cells in Π, higher dimensions, other heads inside faces, (SLOT-coh⊗) |
| `Fuel.v` | fuel computed from the term: if each former has a rank that bounds its premises (`ranked`), `fuel_for G t` bounds the premise nesting of every derivation, so that fuel decides typing (`fuel_decides`) |
| `Brep.v` | spec 09 §9.3, BREP at Φ = X_i (R2): names and records for ∀, the leg, Λ, β, the generic model's operations and their β (also at an entry X_j → T into a fixed object T, such as a structure map: `b_op_fix`, `b_op_fix_beta`), Λ on cells (a lift) and its comparison, at level 1 and at every level (an L-cell between maps W → ∀, with its whiskering coherence `whisk` built from variables; defined at every level, exercised by the kernel examples up to level 4 (Λ) and 3 (β), and that `whisk` is a valid coherence at every level is not proved, which matters for completeness only); instantiation, the generic model, and positivity for unbased sorts, operations and cells into a sort from a sort or a sort-free object, with `inv` on cells and on operations out of a sort; based sorts (a sort X followed by its structure map p : X → B, B a parameter), operations into a based sort with their companion c;p ≅ S(!);d♭ marked `inv` (the base part d♭ is read off the companion, and the context premise checks it), operations into a fixed object (a parameter) with such a companion (accepted by positivity; their generic-model operation is built for a sort source, `b_op_fix`), and `inv` on an operation from a based sort into a based sort or a fixed object, whose formation rule then requires an `inv` base part; 2-cells r : a ⇒ b between two such operations into a based sort or a fixed object, out of a sort-free source or a based sort, with their companion r° written as the square (r ▹ T(!)) ∗ b° ≅ a° ∗ (S(!) ◃ β♭) (spec §9.3's r° : r ▹ T(!) ≅ β with β := a° ∗ (S(!) ◃ β♭) ∗ b°⁻¹, without the inverse), and `inv` on such a cell when β♭ is `inv` (a formation premise read by the mark judgment, with no evidence route and no shortcut for `grpd_k` or `trunc n` bases; the spec's form, not the refusal of every such cell). β♭ ranges over terms in the parameters only. The generic model's constructor at these cells into a based sort, from a sort-free or a based source, is BrepDerived's `cell_ctor` (typed, and inv, in examples); at cells into a fixed object and at r° it is not built. Fixed objects and bases are parameter variables; that loses nothing, by instantiation. Every rule ends with the premise that its result is well formed, so `result_typed` holds by construction; that this premise follows from the others is not proved, which matters for completeness only. Not yet: the generic model's constructor at a cell entry whose boundaries are not entries (cells between entries, of every level, are derived in `BrepDerived.v`), cells into a based sort or a fixed object of level above 1, or between boundaries that are not operations, the constructor at a companion r° and at a 2-cell into a fixed object, the generic model's operation at an entry into a fixed object from a source that is not a sort, `acc` sources, multimap entries, `ps`/`grpd` marks |
| `BrepNatural.v`, `BrepResults.v`, `BrepFuel.v` | BREP's two obligations and its ranks |
| `ObjectGrades.v` | the kernel's object hook for `grpd_k` (R7): one recursion over object terms, whose BREP case gives initial algebras the grades of their source parameters (at least 1, as in (O-init-g)/(T-init) in Brep.v's positive fragment); stability under substitution and unfolding, given the same for the extra (FULL) cases; examples (ℕ over A, nested, ℤ-like with an `inv` successor, and an `inv` zero that is refused). No axioms |
| `ObjectHook.v` | the kernel's one hook: object grades with FULL's object case as `extra`, and FULL's and SUB's cell verdicts joined; `kernel_stable` (hook_stable) and the two halves of hook_natural, for any kernel whose names include BREP, FULL and SUB. No axioms |

To add a former, add its name and its record, and prove two things about it:
that its rule commutes with unfolding definitions (`natural`), and that its
result is a well-formed type when its premises hold, in every kernel that
contains it (`result_typed`). `Names.v` does both for (DES), using
`DesInterfaces.v`. Nothing else has to be proved again. If the result is well
formed under the arity's own marks, `result_typed_top` gives the second proof.

A kernel is a value of `formers`: the rules, an optional hook that gives marks
to terms because of a former inside them, and evidence, a function that gives
inv and ps marks which a derivation supplies for terms of a context. With
`no_evidence` the kernel uses only the marks it finds itself. The hook reads
the instance of a term at the occurrence, so in a premise it sees the arguments
in place of the parameters. It owes `hook_stable` and `hook_natural`: its marks
survive substitution and unfolding. Evidence may change under these operations:
the theorems go from one kernel to a larger one, and ask that a mark given by
the first one's evidence holds for the resulting term in the second.
`HookExamples.v` proves the obligations of the hook for a small kernel, which
has no evidence. Its example with evidence only runs the checker. The
obligations about evidence are proved only for kernels without evidence
(`plain_good`); no kernel with evidence has been shown to satisfy
`evidence_good` yet. The present kernel has no hook and no evidence.

The general theorems are about a world w. `top ms (len G)` is the world of a
context G whose variables have the marks ms, and the definitions in `Names.v`
use it.

The checker takes fuel, which bounds how deeply premises are nested.
`kernel_typed_decided` proves that `kernel_fuel G t`, computed from the
context and the term by `Fuel.v`, decides typing. A new former with premises
gives its name a rank and proves that its premises are bounded by the rank plus
the bound of its index.

The extracted checker accepts formers and opaque definitions in its operation
certificate mode:

```sh
./cattexp-reference --operations fixtures/nested-operations.txt
```

The file starts with the ordinary query line, an optional pair of expected
mark flags on the next line, and the number of ambient annotations followed
by their rows. An empty line in place of the mark flags asks for typing
alone. Item rows start at ID zero. `5 KIND NAME ARGS...` applies a head.
Kinds 0 through 3 are left inverse, right inverse, left cancellation, and
right cancellation. `NAME` is one less than the dimension of their input cell.
Kind 4 names an opaque definition by ID. A row `6 NAME HEAD BODY INV PS
ANNOTATIONS...` makes a definition from an earlier interface and body. Each
annotation is a triple of level, mark kind and grade. Application arguments
are listed by decreasing level, as for coherence rows.

### The kernel without marks, with formers

`Core/` is the kernel that replaces `Kernel/` (`notes/port-scope.md`, "Kernel without marks"). It has the type t ≡ u and no judgment on marks. No axioms.

| File | Content |
|---|---|
| `Syntax.v` | types ⋆, t → u and t ≡ u, and no table adds a type; terms are variables, coherences and formers with closed indexes; the laws of substitution |
| `Typing.v` | the judgment for any table. A row is premises (closed judgments about the index), an arity and a result. Its own arity and result are premises too, so a row that is not typed makes no term. The checker, with soundness; completeness is not proved |
| `Subst.v` | substitution for every table, with no condition on its rows, and that the type of a typed term is a type |
| `SurfaceTheory.v` | T_≈ of `notes/surface-faithfulness.md` §1 over any table: the rules of `Typing.v` and conversion along ≈. The clauses are a parameter: any relation between terms in context, closed under substitution (`instances`). So is the condition on two indexes of a former that are related argument by argument. Substitution preserves typing in T_≈ (`sf_tm_subst`), the type of a typed term is a type, a context may be changed along a step, and ≈ is stable under substitution on both sides. The clauses are in `SurfaceClauses.v`. Conservativity over T is not proved |
| `Words.v`, `WordsExamples.v` | Composites and identities of cells of → types in the core's own syntax, in every dimension, and words of them. The composite of two typed cells that meet literally is typed (`comp_ok`), a word of typed atoms is typed exactly when its composites meet literally (`words_ok`), and words equal by (A), (U) and (D₀) through typed words have the same normal form (`equal_words`), for every table with the side conditions of `Side.v`. The proofs are those of `Surface/`: the core's raw syntax is read inside that of `Syntax.v`, injectively and compatibly with substitution (`in_injective`, `in_subst`), and the core's composite is read as the composite there (`in_comp`). The equality of words is that of `Surface/Words.v`, on the readings. The atoms are cells of → types that are no composites and no identities, with words as faces. The examples have the formers \|c\|, \|d\| and \|c ; d\| as atoms: \|c\| ; \|d\| is typed, and no chain of (A), (U) and (D₀) joins it to \|c ; d\|. Composites of cells of type ≡, and mixed whiskers, are not here |
| `SortedWords.v`, `SortedWordsExamples.v` | Composites of cells of both sorts, arrows and cells of type ≡, and mixed whiskers, as terms of the kernel in every dimension. A composite of sort m has the glued disks of `Surface/Words.v` with ≡ at the levels from m on, and is a term of the coherence rule. The kernel accepts them in every dimension (`SortedTyped.v`), and joins \|c · d\| to \|c\| ; \|d\| for all cases up to dimension 3. Also the words of both sorts over the variables of a context, with refl and \|·\|, and their equality by (A), (U), (D₀), (u) and (i≡). `SortedForms.v` has the normal form for them |
| `PairContexts.v`, `Raise.v`, `SortedComposites.v`, `SortedTyped.v`, `KernelComposites.v` | The composites of `SortedWords.v` are typed in every dimension: the generic one of each sort at any typed arguments (`composite_typed`), and so the composite of two typed cells that meet literally (`join_typed`), if both have the levels of the sort of the longer one. For every table that has the rows of the coherence rule at deep indexes, reads its coherences as the rule does (`plain_reads`), and has the side conditions of `Side.v`. `KernelComposites.v` has both theorems, over a context whose cells are in the first or the last gap, for the kernel's table with definitions. `PairContexts.v` computes the contraction of every context that is built from pairs y, a → y or a ≡ y (`contraction_pairs`). `Raise.v` puts ≡ for → at the levels from m on in any pure term. A raised pasting context is built from pairs, so a raised coherence is typed as soon as a computed side condition holds (`raised_coh`). `SortedComposites.v` proves that condition for the composites |
| `SortedForms.v` | Words of both sorts as kernel terms, over the variables of a context whose faces are words: words that are equal by the laws of `SortedWords.v`, through typed words, have the same normal form (`equal_forms`; `equal_words` for the words of `Surface/TwoSorts.v`). The proof reads ≡ as → and \|c\| as c, and uses `Surface/WordTerms.v`. `KernelComposites.v` has it for the kernel's table with definitions (`kernel_equal_words`). In `SortedWordsExamples.v`, c · d and d · c are typed and not equal for c, d : x ≡ x. The converse is in `SortedSurface.v` |
| `SortedSurface.v` | Words of both sorts in T_≈, over the clauses of `SurfaceClauses.v`: a word is typed in T_≈ when its composites meet up to equality of words (`read_typed`), and two such words of one sort with the same normal form are related by ≈, and so are their types (`read_equal`). The context is a context of T_≈, and the atoms are typed cells that are words, and whose ends are equal to words. `KernelComposites.v` has both for the kernel's table with definitions (`kernel_read_typed`, `kernel_read_equal`). In `SortedWordsExamples.v`, t · t is typed in T_≈ for t : (c · d) · c ≡ c · (d · c), where the two factors meet only by associativity (`twice_typed`). The converse is in `SurfaceFaithful.v` |
| `Surface/Values.v`, `Surface/RenameAtoms.v`, `SurfaceValue.v`, `SurfaceSound.v`, `SurfaceComposites.v`, `SurfaceWords.v`, `SurfaceLinear.v`, `SurfaceArrows.v`, `SurfaceFaithful.v`, `FreeValue.v`, `KernelFaithful.v`, `KernelWordsExample.v` | Words that are ≈ in T_≈ have one normal form (`notes/drafts/surface-normal-form-converse.md`). `Values.v`: normal forms with a written-out boundary, their identities and composites, and the laws. `SurfaceValue.v`: the value of a raw term in an environment, where every former other than the coherence rule is a filler, and Lemma 2, that it commutes with substitution. `SurfaceSound.v`: if every clause relates only terms with one value, then so does ≈, and typed terms are at home. `SurfaceComposites.v`, `SurfaceWords.v`: a composite in the kernel has the composite value, and words that are equal by the laws have one value. `SurfaceLinear.v`: a coherence over a linear pasting context has the value of its word of binary composites (`linear_value`). `SurfaceArrows.v`: the same as `SurfaceWords.v` for the clause about words of arrows, which is stated in the syntax of `Surface/Words.v`. `SurfaceFaithful.v`: every clause of `SurfaceClauses.v` keeps the value (`clauses_sound`), so terms that are ≈ have one value (`surface_sound`), and typed words over the variables of a context of T_≈ that are ≈ have one normal form (`surface_words`). `KernelFaithful.v`: this for the kernel's table with definitions, also as an equivalence for words typed as in `Surface/TwoSorts.v` (`kernel_words_iff`), and c · d is not ≈ d · c for c, d : x ≡ x (`exchange_fails`). The equivalence needs both words of one sort, and a context whose cells are in the first or the last gap and in which the ends of each variable are, up to ≈, typed words over the variables. `KernelWordsExample.v` meets all its hypotheses for these c and d. These take the relation `same_value` of clause (i′) as a parameter that relates terms over contexts of T with one value (`respects_values`). `FreeValue.v` defines the equality of V_∞ as the least typed congruence on the terms of CaTT over a computad with (A), (U), (D₀), (ii) and unbiased composites over linear pasting contexts as words (`free_value`). It has the property (`free_respects`), so with it nothing is assumed (`kernel_words_free`). Terms that it relates are ≈ without clause (i′) (`free_related`). Not covered: larger theories for the pure part, with further equations. |
| `PastingTree.v`, `SurfaceClauses.v`, `SurfaceExamples.v`, `SortedClausesExamples.v`, `UnbiasedExamples.v` | The clauses of ≈: (i) words over a context that are equal through words typed in T_≈, for arrows and for words of both sorts, with (u) and (i≡), a coherence over a linear pasting context, for arrows or cells of type ≡, and its word of binary composites, when that word has the type of the coherence in T_≈ (`clause_linear`; `PastingTree.v` reads a context as a tree of composites off the dimensions of its entries), (ii) a coherence u → v or u ≡ v with u ≈ v and 1 or refl at u, over contexts with entries of type ≡ as well and with the condition on the pattern (that \|coh\| ≈ 1 follows for a coherence u ≡ v is on paper), and (i′) pure terms with the same value in V_∞, where "the same value" is a parameter. Clause (ii) uses ≈ in its condition, so ≈ is built in levels. It satisfies its own definition (`surface_fixed`), and is contained in every relation that has the clauses (`surface_least`). It is stable under substitution, so substitution preserves typing in this T_≈ (`surface_tm_subst`). The examples: 1ₓ ; f ≈ f, the coherence 1ₓ ; f → f is the identity by (ii), 1_f has the type 1ₓ ; f → f in T_≈ and not in T, refl · c ≈ c, \|refl\| ≈ 1, \|c · d\| ≈ \|c\| ; \|d\|, and the coherence refl · c ≡ c is refl. `UnbiasedExamples.v`: comp(f, g, h) ≈ (f · g) · h, the same for cells of type ≡, and f · α · h for a 2-cell α, whose word has the unbiased boundary only in T_≈. The unbiased composite of two 3-cells side by side along an arrow is not linear and has a filler as value, and that of two 2-cells side by side along an object is refused by the kernel. This ≈ may be larger than the note's, which matters for conservativity: each clause is taken with every substitution of the right length and not only those typed in T_≈, (i) does not ask for a context, and the ends in (ii) are any terms and not only words |
| `Collapse.v` | The collapse lemma of §3.1.3. A substitution of a pure context factors through a finite pure context G whose variables stand for the atoms, that is the formers and variables that occur (`list_exists`, `computad_ok`, `atoms_ok`, `put_back`). So a pure cell k with the value of an identity, whose ends agree after a substitution σ, has k[σ] ≡ 1 (`collapse`). Two hypotheses: a pure substitution acts on values, and over a pure context such a cell is joined to the identity by a cell of type ≡, which is (P) with Lemma 3′. V_∞ is a parameter |
| `IndexNormal.v` | Lemma N of §1.1, from the existence of typed lifts as a hypothesis (`lift_typed`). For pure contexts this is (P). For others it also contains the note's step on boundaries that are not pure. The normal form of an index is an index context with the same boundary values (`nf_ok`), and indexes with the same boundary values have the same normal form (`nf_unique`). |
| `Cells.v`, `CellsTyped.v`, `CellsNatural.v` | the shapes that the rules for ≡ are stated with: the generic cell of a type and its poles, composites and units, the context of a varying cell, the context of inverse data. They are typed, over any table whose side conditions accept composites and units, and a map of tables commutes with them |
| `MiddleGaps.v` | cells in a middle gap (S127 (i)): the generic type keeps the map's list former at the inputs X⃗ (`Cells.v`, `sphere_at`), and it is typed in every gap at the kernel (`kernel_wide`, `kernel_sphere_ok`), with an example between the two inputs of a binary map; `MiddleGapsJ.v` checks refl, J, and the forms of \|c\|, composites and units at a gap g (`arrow_at`, `then_at`, `unit_at`) at gaps 0, 1 and 2 of a binary map |
| `Side.v` | the pasting check and the Gray side condition, read through the pure syntax of `Syntax.v`, and that composites and units pass them in every dimension. No side condition or mark judgment that reads marks is among its dependencies: the shapes of composition and identity are in `DesArity.v`, not `DesHeads.v`. The old `Syntax.v` is there, and defines `mark`, but at `Empty_set` there is no former whose index holds marks |
| `Pure.v` | a typed coherence is pure all the way down |
| `Maps.v` | maps between tables: every former goes to a term over its arity, a coherence to a term, and arrows may change direction from a given dimension on. If each image has the announced type, derivations go to derivations |
| `Definitions.v`, `Registry.v` | opaque definitions, and lists of them that are checked one after another: the arity is a context and the body has its type, over the ones before. Unfolding all of them is a map of tables, so they are conservative (`registry_conservative`). The table has to satisfy `natural`: its rules do not see definitions |
| `Abbreviations.v`, `AbbreviationsExamples.v` | a statement about expansion, not the kernel's form of definitions, which is the opaque one of `Definitions.v`: a judgment about terms with names, read as the judgment about the terms written out. It needs nothing from the table, the names or the bodies. A name can occur wherever its expansion can, inside a coherence as well. Terms without names are typed as before (`abbr_free`); substitution (`abbr_subst`), one type per term (`abbr_unique`), and checked lists (`library_ok`). Its cost grows with the expansion, and a new body can break a use. Opaque definitions refuse some of these terms and have neither problem |
| `DualCoh.v` | the duality D (every cell of dimension ≥ 2 reversed) on coherences, for any table with the Gray side condition, from `GrayDual.v`. It is the coherence half of D as a map of tables. The images of the coherence rule for ≡ are the next row |
| `ContractDuality.v` | D sends every typed term of the table with the coherence rule for ≡ to a typed term (`kernel_dual_ok`), with nothing assumed. For a table with more formers it asks for their images, and that every source has one input (`narrow`, S127 (i)) (`dual_ok_tm`; `dual_ok_ctx`, `dual_ok_ty` and `dual_ok_sub` for contexts, types and substitutions). Both t → u and t ≡ u are reversed between cells of dimension ≥ 1. `ContractDual.v` defines the images: refl to refl and \|c\| to \|D c\| literally (`dual_refl`, `dual_arrow`), any other coherence to the coherence over the same Δ with what is left in the order of the dual pasting context, and inverse data to inverse data with the two inverses exchanged. The parts of the proof: `GrayDualRaw.v` and `ContractDualSide.v` (the side condition holds for the dual), `ContractDualRow.v` (the first form), `ContractDualCells.v` with `DualShapes.v` (composites and units), `ContractDualImages.v` (the second form, (coh-β) and (eqv)). In (coh-β) and \|eqv\| ≡ t the image is the comparison cell turned round by induction, so D(D t) is not literally t there. That D is an involution up to ≡ is not proved |
| `ContractStrict.v` | terms whose formers are coherences, at a lax test (`wm_*` at `false`, which is `mixed_*`, `wm_lax`) or a strict one that also asks the Δ of every coherence's index to hold variables only, with every cell in the last gap, and looks into its A. Both are kept by substitution, contraction and refl (`wm_subst`, `wm_contraction`, `wm_refl`). `ContractDualSide.v` reads a typed term as `good_tm` (`typed_wm_*`) from any table whose plain rows are the globular ones at the indices that pass the test (`reads`); the old `typed_good_*` are the lax case at `rows` |
| `ContractDualDeep.v` | D keeps the patterns that hold coherences only, at every depth (`dual_pdeep`, for `pdeep_*` of `ContractDeep.v`), so the image of a coherence with a deep index has a deep index (`deep_dual`). `ContractDualRow.v` proves the first form at any table whose plain rows are read back as the globular ones (`reads`) and whose globular rows are rows of the table at deep indices and at any indices that D keeps (`writes`, `wide`): `plain_image_w`; `plain_image` is the case of a table whose rows are the globular ones. `ContractDualImages.v` does the same for the second form and (eqv) (`via_image_w`, `eqv_image_w`) |
| `ContractDualWord.v` | D and the input word (`word_case`), S129 step (3), in progress: D keeps the node, the gap and the kind of every typed type over a node (`frame_dual`), and, on a context of objects and types over nodes, the parts, the shapes' places, the columns, the one-node test and the layout that `word_reading` reads (`wparts_kept`, `wcolumns_kept`, `word_frame_kept`); every context with parts is of that kind (`kinds_of`). Left: the chain's types and terms. `ContractDualWordExamples.v`: the reading of D Γ₀ equals the dual of the reading, put in pasting order again, at 6 of the 9 read patterns; at the 3 with nested coherences (H, Sq, RL) it fails, by an exchange of entries inside the nested patterns (observed, not stated in Rocq) |
| `KernelDual.v` | the duality D at the kernel's coherence rows: from the claim (H) of S129, proved there (`kernel_reads`: on patterns with coherence heads only in the last gap the planar rule defers to the globular one, `PlanarTree.v` `classic`), the images of the first form (at a deep index that passes the strict test), of the second form and of (eqv) are typed at the kernel (`kernel_plain_image`, `kernel_via_image`, `kernel_eqv_image`). The other hypotheses of those theorems hold at the kernel: `kernel_globular`, `kernel_row_parts`, `kernel_shapes`, `kernel_wide_dual`. `KernelDualExamples.v` tests (H): a pattern that the planar rule reads and the globular one does not (a cell in the first gap), which the strict test refuses, a coherence inside a type of Δ, now refused by both (`inside_refused`), and eight where it passes and the rules agree. It also has `parallel_tails_refused`, the defect S136 of the planar rule (f ; g ⇒ f′ ; g′ from α : f ⇒ f′), which made (H) false at the kernel; since the repair in `PlanarTree.v` it is refused (`parallel_tails_verdict`: no planar row, no globular row) |
| `ContractOrder.v`, `ContractArrange.v` | A context has at most one coherence of each type: two accepted indexes of the first form over the same Δ and A are equal, with any condition on Γ₀ (`contraction_unique`), because the rule computes Γ₀ and its order. If what is left is a pasting context in some order, that is the order the rule finds (`arranged_found`) |
| `Variables.v`, `ContractRun.v`, `ContractSteps.v` | Lemmas on the variables of a term; computing a contraction; eliminations, the steps of a contraction in any order, of which the computation makes one (`reduce_steps`) |
| `Eliminate.v`, `ContractComplete.v` | The contraction needs no search. If some order of steps leaves no cell of type ≡, then taking a cell of the highest dimension first is never stuck (`never_stuck`), and the rule accepts a coherence over Δ at A with a given pasting context Γ₀ and κ exactly when some order of steps contracts Δ to them (`accepts_iff`). With any other condition on Γ₀ it accepts only contractions (`accepts_only_contractions`), and what an order of steps leaves is accepted when it is listed in one order (`accepts_in_some_order`) |
| `CheckerComplete.v`, `RuleDecidable.v` | the checker of `Typing.v` accepts exactly the typed terms, for every table whose test of heads is reflexive (`checks_iff`). If heads have a rank that falls from each row to its premises, its arity and its result, the fuel is computed from the term and typing is decided by one run (`decide_iff`). The rows of the coherence rule fall, for any condition on the pattern, in every table that bounds the rank of the lists of inputs under a cell in a middle gap (`rule_falls`), so typing in the table with the rule alone is decidable (`typing_decided`). Not yet: structures, shapes, products and descent |
| `DefinitionsDecidable.v` | checking a list of definitions (`Registry.v`) is decidable (`definitions_decided`), and so is typing over a checked list (`defined_typing_decided`), for the table with the coherence rule. The general form is `list_dec_iff` and `defined_dec_iff`: it holds over every table whose own rows fall when names that are not the table's own get any bonus |
| `MultimapDecidable.v`, `ConeListsDecidable.v` | the same for the part of `Kernel.v` that has the coherence rule, with patterns over planar contexts, the list former, planar substitution, and the cones of operations of `ConeLists.v` (whose rows fall by `ConeListsDecidable.v`): checking a list of definitions and typing over it are decidable (`planar_lists_decided`, `planar_typing_decided`), and a list checked over the part, and what is typed over it, are so in the kernel's table (`part_list`, `part_tm`). Cells in middle gaps are included |
| `ContractChosen.v` | The same for any set of cells to contract, as the second form displays one: the computation finds a contraction when some order gives one (`chosen_contracts_iff`), all orders that end give the same κ (`runs_agree`), and if one order takes every cell of the set, no order is ever stuck (`never_blocked`, `every_order`) |
| `ContractTyped.v` | κ is always a substitution: every state of every elimination is typed over the variables that are left (`elim_typed`), so a computed contraction is one from its Γ₀ to Δ (`kappa_typed`), for any set of cells to contract |
| `ContractPremise.v` | the premise of the first form, that κ is a substitution, holds for an accepted index exactly when Γ₀ is a context (`premise_iff`), so the rule can be read without it. A pasting context is a context (`pasting_ok`), so there the premise always holds (`globular_premise`) |
| `ContractPaths.v` | \|c\| ≡ coh t → u for the cell c = coh t ≡ u of every pure coherence in the coherence case (`path_ok`), and \|refl_x\| ≡ 1_x between objects (`path_object`) |
| `ContractDualityExamples.v` | D computed on the examples of `ContractExamples.v`, and typed again by the checker; what is refused in the old order or the old direction |
| `ContractDualPlanar.v`, `ContractDualPlanarExamples.v` | D at the coherence rule with multimap heads (the planar cases of `PlanarTree.v`): the image of a planar coherence is the coherence over Δ*, the mapped Δ permuted by the dual pasting order of the pattern's reading Θ′, since `arranged` reorders only pure contexts. Checked: all 20 accepted patterns of `PlanarTreeExamples.v` go to typed terms at the dual type, and without the permutation 3 of the 9 that are read as a CaTT context are refused. Not yet proved for every pattern (S129) |
| `ContractDualPlanarCases.v` | The general proof for D at the planar cases that read no order, for any table whose multimap rows are `mm_rows`, whose multimap heads go to themselves at the index `d_nil`, and whose coherence rows are `coh_rows_with` with any extra heads and condition: D keeps a typed tree context and node type (`dual_op`), so the operation case; D of a plain coherence over a tree is a plain coherence over the same tree (`dual_plain_op`), so D keeps the value of a typed map term (`value_dual`) and the coherence case with its sides swapped (`dual_coh_case`, `dual_coh_side`). D reverses the chain of the cell case (`dual_cell_case`; with the gap of the cells, which D keeps (`cell_gap_dual`), `dual_cell_side`, with `PlanarChain.v`). `ContractDualPlanarExamples.v` instantiates it at `tree_table`, and checks that a pure Δ out of pasting order still gives a pasting Γ₀ (`arranged`), with D sending the terms to accepted ones. The globular half of `tree_accept` at these rows, and `word_case`, are open (S129) |
| `PlanarChain.v` | The chains of `cell_case` read backwards: a full chain with no node the target of two cells, whose start is the target of none, visits no node twice, is read in reverse along the swapped cells (`chain_back`), and its end is the one start there (`swapped_starts`) |
| `PlanarCellCheck.v` | The check of `cell_case` that no node is the target of two cells refuses nothing that `cell_case` accepted without it, on any typed context (`cell_case_same`): a second cell into a node makes the chain end on an earlier node (`targets_once` of `PlanarChain.v`), and then the trees of the two ends cannot have the same leaves (`trees_differ`) |
| `Cones.v`, `Fillers.v`, `FillersExamples.v` | the context of cones over a pure diagram, and the premise (FIL) of spec §5.4.2 for composite boundaries: `table_ok` (purity, and exactly the heads that occur, each once) with `table_premises` (each entry typed over its own cone), and that unfolding definitions keeps them (`premises_kept`). The diagram has no labels yet. No theorem says that a cone context is typed; a rule has it as a premise, and the examples check it |
| `Shared.v` | a checker for certificates in which each context, type, term and head is written once and checked once in each context where it is used. An accepted certificate gives a derivation, for any table (`accept_sound`), and with definitions a checked list as in `Registry.v` (`check_certificate_sound`). Comparing two types still walks the unfolded terms |
| `SharedProduce.v`, `SharedExamples.v` | a producer of certificates, not trusted and with no theorem, and accepted and refused certificates. No program outside Rocq writes this format yet; `kcheck` writes that of `Kernel/Shared.v` |
| `Dag.v` | certificates for (coh): a certificate accepted by the pure-CaTT checker of `DagGray.v` is a derivation in every table with the side conditions of `Side.v` (`check_scheduled_gray_core`). No mark table is read. It certifies pure terms over pure contexts; a coherence with another former in its substitution follows from the generic instance by `Subst.v` |
| `Contract.v` | the coherence rule over contexts with cells of type ≡ (`notes/invertible-cells-by-coherence.md`): its two forms with (coh-β), and (eqv), as rows. These are the only rules for ≡. In the first form every cell of type ≡ is contracted, one of the highest dimension first, so the index has no list of them. It stores Γ₀, A[κ] and the order of Γ₀, which the row computes from Δ and A and compares. The second form lists the cells to contract, in increasing order and only cells of type ≡ (`listed`), at a type in any gap. That κ is a substitution is a premise. The Gray side condition is read on the contracted type |
| `ContractInduction.v` | induction on ≡ as one instance: over any context, for a : B and any type of cells A with any formers in it (`ind_ok`). At refl it is joined to the pattern at d, the composite of the one cell d, not yet to d itself (`ind_at_base`). It asks two closed facts about the shapes of A and B |
| `ContractInverse.v` | t ≡ u for every pure coherence in the coherence case (`pure_eqv_ok`), the arrow \|c\| : a → b of c : a ≡ b (`arrow_ok`), the cell eqv(t; …) : a ≡ b from a left and a right inverse (`eqv_of_ok`), and \|eqv(t; …)\| ≡ t (`eqv_arrow_ok`), for every type of cells in every context. The two about \|c\| ask for refl at the generic cell of the shape. `ContractEvery.v` supplies it |
| `ContractNatural.v`, `ContractTable.v`, `RegistryExamples.v` | the coherence rule does not see definitions: contraction commutes with every map of tables that keeps directions (`contraction_map`), and a row computed from unfolded data is the unfolded row (`coh_natural`). So `natural` holds for the table with these rows and any names for definitions, and lists of definitions are conservative over it; a checked list, with refused ones |
| `ContractExamples.v` | the examples and refusals of the note, both forms, interchange with one invertible factor in both directions, and the two closed facts for all shapes up to dimension 6. `induction` and `arrow_of_cell` use them, so they are for types of dimension ≤ 6 over tables whose other formers are heads without premises (`table_with`). For every dimension and every table with the rows: `InductionEvery.v` |
| `ContractShapes.v` | the two closed facts for every type of cells, in every dimension (`refl_every`, `pattern_every`): the general shape has m levels of → and then k levels of ≡, and its context contracts to the disk of dimension m. Also the composite of one cell is joined to the cell (`unit_every`) |
| `InductionEvery.v` | spec Proposition 3.3.1 with no bound: induction at any type of cells over any context, for every table with the rows of the rule (`J_ok`), and its comparison cell ind[a, refl] ≡ d (`J_comp_ok`) |
| `ContractLater.v` | induction on c : a ≡ y with any later variables that depend on y and c, as one instance of the rule (`later_ok`) |
| `ArrowLaws.v` | operations on cells of type ≡ and their arrows that commute with every substitution, and the unit laws f ; \|refl\| ≡ f, \|refl\| ; f ≡ f and \|refl\| ≡ 1 in every dimension. Their Gray side condition is in `DesUnitLaws.v` |
| `SameArrow.v` | Lemma E: for c, c′ : a ≡ b, a cell \|c\| ≡ \|c′\| gives c ≡ c′ (`same_arrow`), over any type of cells that arrows live over. It uses (eqv). That the cell c ≡ c′ lies over the given one is in `ArrowProperty.v` |
| `ContractPair.v` | Induction on c : a ≡ y with later variables for two goals, the second over the first (`later_pair`). The kernel has no pair types, so it uses the value of the induction at refl |
| `ArrowProperty.v` | Lemma E⁺: every q : \|c\| ≡ \|c′\| is the image of some p : c ≡ c′ up to a cell (`arrow_cell_onto`), and so any two elements (c, h) and (c′, h′) of Inv(t) are joined (`inverse_property`). The image of p under \|·\| is `arrow_cell`, by induction on p. Any type of cells that arrows live over, any context |
| `ArrowInverse.v` | The map \|·\| from the type c ≡ c′ to the type \|c\| ≡ \|c′\| has an inverse on both sides (`arrow_cell_inverse`), by terms over a variable c′, so naturally. |
| `PropertyEvery.v` | Inv(t) is a property at every level (`arrow_property`): any two elements (c, h : \|c\| ≡ t) are joined, any two joins are joined, and so on for n levels, in every larger context. There are no pair types, so the levels are written out (`joined`): the joins of two elements over z of an operation f are again the elements over a term of an operation, p ↦ \|f p\|⁻¹ ; h. If f has an inverse on both sides, so has its action on cells of type ≡ (`act_inverse`) |
| `ContractEvery.v` | all of this for the kernel's own table, for any type of names of definitions, with no hypothesis left: refl, induction with its comparison cell, \|c\|, (eqv) and \|eqv(t)\| ≡ t, Lemma E. Induction and Lemma E also in the table with a list of definitions none of which has the name of a rule |
| `DagExamples.v` | a certificate for 1_f carried into a derivation |
| `Multimap.v`, `MultimapExamples.v` | chapter 8, first part (port N9): the list former ⟪S₁ … Sₙ⟫ (with the empty list `mm_nil`) and planar substitution at a slot, as rows; planar substitution in any context (`psub_ok`), and `slot_side`, the planar-tree check that `PlanarRule.v` uses; (SLOT-coh) is no longer a row of its own, its cases are coherences of `PlanarTree.v`. Not yet: labelled cells, directed cells on the spine, higher dimensions, gaps, \|c\| at a gap, mix |
| `ShapeInputs.v` | the sheet's first line for inputs beside the carrier, (shape) with other inputs: a k-cell α between multimaps (X⃗, Y⃗ ▸ A) gives [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A) with one cell for each cell of Dᵏ (the restriction read by tree coherences with the cell's globe at one vertex, moved along the boundary cells by one coherence `move j`), and (unit), (unit-β) by contraction of a generic (f, κ). Rows at every k; checked at k = 0, 1, 2, and at k = 3 with no other inputs (`disk3_formed`, `shape3_cells`: the lift and its cells). Examples in `MultimapStructuresExamples.v`. Not yet: α of type ≡, gaps, the cone-on-a-list line. Naturality under definitions is `ShapeNatural.v` |
| `Products.v` | (prod) of the sheet at n = 0, (A1): e : I ≡ ⊤ for the unit I := μ(X, x : ( ▸ X)), and d : \|e\| ≡ !, the lift of ⊤ at I. The head `product` of `Kernel.v`; natural under definitions in `ProductsNatural.v`; examples in `ProductsExamples.v`, in the kernel's table. Not yet: (C1′) at n = 2, which needs P(A, B) as a first structure with mix(A\|B) |
| `Arrow.v` | (arrow) of the sheet's §6 at j = 1, in the sheet's gaps: for s, t : (X⃗, I, Y⃗ ▸ A) with I the free arrow, p : s[0] → t[0], q : s[1] → t[1] in the gap after X⃗ and r : D, the lift [p, q, r] : s → t in the gap before I and its cells [p, q, r][0] ≡ p, [p, q, r][1] ≡ q and mv([p, q, r][i]) ≡ r (c[i] the interchanger over the tree with c at the root and the arrow of I at a leaf; mv by J along the first two cells), and (unit), (unit-β) by contraction of a generic (γ, κ₀, κ₁, κᵢ). [p, q, r] displays ∂ᵢ as D; only D = the sheet's square s[i] ; q → p ; t[i] is accepted, and the transposed square is refused. j = 1 at c = 0, and at a = 0 (I the first input) for every c; the move is one (coh′) with both cells contracted, and the composites are coherences over the maps' n objects. With a, c ≥ 1 the cells of ∂ᵢ are in a middle gap, and the rows are accepted there too, the move's refl being typed by the middle-gap reading (S127 (i)). j = 0: the rows of `ShapeInputs.v` at k = 1 and every c, under the names `ar_zero b`, with (unit) and (unit-β). Examples in `ArrowExamples.v`, in a table of their own. Not yet: j ≥ 2, D other than the square, joining `Kernel.v` |
| `LimitsExamples.v` | the pullback of a cospan, and its partially lax limit, as last structures: one rule, where marking an arrow of the diagram writes ≡ for →. Formation, the lift of a cone with its cells, and for the pullback the legs and (unit). A cone over the lax limit is refused over the partially lax one |
| `ConeLists.v`, `ConeListsExamples.v` | the sheet's second line for inputs beside the carrier: a cone of operations d : (L⃗, W, R⃗ ▸ T) with L⃗, R⃗, T over Γ, its limit U with υ_d : (L⃗, U, R⃗ ▸ T), the lift on a list W₁ … Wₙ, [σ] : (W⃗ ▸ U) with υ_d ∘ ⟪L⃗, [σ], R⃗⟫ ≡ σ_d (a tree coherence), and (unit), (unit-β) by contraction. Examples (in a table of their own with the tree rule and the list heads): C/A and A\C with evaluation, currying on a list of two and of none, ⊤ with its point, uniqueness of the curried map; refusals (order, the carrier twice, carrier as target). In the kernel's table as `cone_list` (`Kernel.v`), natural under definitions (`ConeListsNatural.v` `cone_natural`, a premise of `kernel_natural`), with I/I, its evaluation and [1_I] : ( ▸ I/I) checked there (`ConeListsKernelExamples.v`). Not yet: cells in the cone, (nat) for these signatures |
| `MultimapStructures.v`, `MultimapStructuresExamples.v` | structures whose operations are multimaps (spec ch. 8, kernel-summary §6), in the table of `Kernel.v`. An operation (S₁, …, Sₙ ▸ T) with every Sᵢ over Γ is an entry ⟪S⃗⟫ → T, so Structures.v's rows apply as they are: the tensor U ⊗ V = μ(X; m : (U, V ▸ X)) with rec, its cell and (unit); ⟦D¹⟧ and ⟦D²⟧ with points ( ▸ X); (shape) with no inputs beside the shape. With carriers among several sources (`Structures.v`'s list sources): the monoid μ(X; m : (X, X ▸ X)) with rec, the cell of (lift) at m with end σ ∘ (rec, rec) (no usual form m ; rec ≡ … is derived at a list source), (unit), the last structure of (X, I ▸ X), refusals. Formers applied to carriers (μΔ′, ∀Δ′ at open places, with formers applied to carriers again at those places to any depth, `oleaf`: X ⊗ (X ⊗ V), (X ⊗ V) ⊗ V, three levels, and as a place of a list, `nested_*`; Δ′ may itself hold such formers, read at the level below, `lv` in `Structures.v`: ν(X; d : X → Coal(X)), μ(X; b : Alg(X) → X), three levels, `open_two_levels`, `nested_inline`, `nested_first_two_levels`, `nested_three_levels`, and refused when a former inside is not formed or V is not open there) as targets of last entries: ν(X; c : X → X ⊗ V) with rec, its lift cell in its usual form c ; T([σ]) ≡ [σ] ; c_ν with T([σ]) = 1⟨[σ]⟩ (`coal_cell`; and a_μ ; [σ] ≡ S([σ]) ; σ_a for μ(X; a : X ⊗ V → X), `alg_cell`) and the context of its morphisms, whose T(h) is (nat); refused at a place that is not open (the I of (X, I ▸ X)), also inside another former, in a first signature, and for a Δ′ whose own entries hold such formers. As sources: of a first entry (μ(X; a : X ⊗ V → X)), and X × K of a last entry, with the shape of Core(Y), ν(X; ι : X → Y; k, k′ : X × I → X ⊗ I) with a cell over X × I, its lift and the context of its morphisms; S(h) there is (nat); X ⊗ V and X × X refused as last sources. As places of a list of a first entry: μ(X; a : ⟪X ⊗ V, X⟫ → X), with its lift, and with a cell of type ≡ between two such maps, and the contexts of morphisms of both, where the map 1⟨h⟩ at X ⊗ V is put into its slot by planar substitution (`lmaps`, `list_former_slots`); refused in a last entry's list. Naturality under definitions is proved for these rows with the others (`kernel_is_natural`, `GrpdNatural.v`). Cells of type ≡ between such operations, with any number of levels (natural in general, typed in the examples at one and two; S(h) ◃ – is planar substitution at level 0 and induction on ≡ above it, `lwhisk`): first and last, one and two levels, the contexts of their morphisms, and Core(Y) with its last cell read on the multimap ⟪X, I⟫ (`core_list_cell`, whose ends are stand-ins; can : X ⊗ I → X × I is a term in `CoreCan.v`, which checks Core(Y) with both cells). Refused: a level of → over a list source, which would be a cell in the gap of a slot. Not yet: such levels of →, (lift) in (L, –, R ▸ A) with L or R nonempty |
| `CoreCan.v` | the canonical map can : X ⊗ I → X × I of Core(Y), I := ⟦D¹⟧, as a term of the table: the lift of X × I at the recs of the (shape) cylinder [1⟨1_X⟩] : (X, I ▸ X) and of ev ∘ ⟪f, I⟫ : (X, I ▸ I), with ev the evaluation of the residual I/I and f : X → ⊤ → unit → I/I (the lift of ⊤, \|e₀⁻¹\| for (A1), rec of the unit at [1_I] : ( ▸ I/I)); Core(Y) with both cells k ; can ≡ 1 and η ; can ; k′ ≡ η is formed, with the context of its morphisms and its lift, and its own entries ι, k, k′ and both cells at Core(Y) itself (`core_entries`). This Core(Y) replaces the old grpd_k datum on a last carrier, which the kernel no longer accepts |
| `FillFormers.v`, `FillGap.v`, `Fill.v`, `FillImage.v`, `FillCubes.v`, `FillExamples.v` | (fill), assumption 10 (kernel-summary §8, S137), in a table over the kernel's: the spheres S, the cubes Q, Cube(X), Cube(f), Lifts(g) and the gap map as terms of the kernel's table; the rule as the two symbols `fill_c`, `fill_d`; and cube detection derived from it, Inv(Cube(f)) ⟹ Inv(f) (`cubes_from_fill`), because the gap map of an invertible map has a section (`section_ok`) and the image of a map with a section is everything (`FillImage.v`). Refused: the premise without the cell over the point, the weak wording (that ⊤ → S¹ would pass it is argued, not checked), the premise at f, an arrow in place of ≡, a sphere over another point. The image Im(a) is the ordinary based first structure of `RelativeImage.v` and its projection is an ordinary generator (S138) |
| `Mix.v`, `MixExamples.v` | the square □^{A|B}_t of t : (L⃗, A, B, R⃗ ▸ Z) and the label mix(A|B) = Inv(□) (spec kernel-summary §6, "Gap"), built from rows already in Core: the cotensors A/⟦D¹⟧ and ⟦D¹⟧\B and the residuals as cones on a list, t ∘ ⟪L⃗, ev_A, ev_B, R⃗⟫ as a tree coherence, currying, the arrows as restrictions at the cell of ⟦D¹⟧, and the directed Gray interchange. Checked: □ typed with and without inputs beside the blocks, not in the other direction, not for t with its inputs swapped; the context with Inv(□) is well formed. Not yet: blocks of several objects (⊗P), mix as an entry of a signature such as P(A, B), (MIX-intro), (source), (cut) |
| `PlanarRule.v`, `PlanarRuleExamples.v` | the planar case as an instance of the one coherence rule of `Contract.v` (spec ch. 8 §8.1): a table with the rule and the multimap heads, no separate (SLOT-coh) row; the rule's head check lets the list former and planar substitution through, and its acceptance test is globular_accept or `slot_side` on (Γ₀, A₀). Contraction, the second form, (coh-β) and refl come from `Contract.v`. Examples: a node equal to a composite, interchange, ≡ between objects now accepted, the ordinary composite, (coh-β) at a planar pattern. Not yet: planar substitution as a coherence, the input word with cells in gaps, dimension above 2 |
| `PlanarTree.v`, `PlanarTreeExamples.v` | composition of multimaps as a coherence (spec ch. 8 §8.1): `total` reads a linear tree with one root off a context of objects and nodes; the operation case at (X⃗ ▸ Z) asks for its leaves and root; `value` reads coherences of the operation case (and planar substitution) as planar trees by replacing vertices; the coherence case asks for equal trees with every node and object used. Examples: composites and the identity as coherences, two inputs, associativity, a unit law and interchange of disjoint slots with every composite a coherence, refusals with controls; cells at one vertex (`cell_case`: whiskering a cell or a vertical chain of cells by the tree), with refusals (backwards, lost node, half the chain, unused cell); cells at any vertices of one tree, each vertex's cells in one gap (`word_case`, the input word read as a CaTT chain in word order and sorted into pasting order; the type names the gap of the block, S127): a 3-cell whiskered, the total cell of D¹ ⊗ D¹ at m : (X, Y ▸ T), Γ ◃ p, with refusals the other way and as ≡. `PlanarWordExamples.v`: the table of gaps (rows 1–7 and the mirror, the later shape in the word first in the source), and the two names of the gap at width 0. `GapExamples.v`: associativity, units, identities, refl, \|c\|, whiskering and the general form of the coherence rule in the first gap as in the last, with refusals. `ComparisonExamples.v`: two translations compared up to ≡, with transport and the comparison at a former (`notes/comparing-translations.md`). Not yet: the coherence case between cells across vertices. An inner coherence whose Δ has ≡ cells is read by its contraction (`contracted_accept`), which types (shape) at k ≥ 2 with inputs after the disk (S127 (ii)) |
| `PlanarCover.v` | S136 (a): a reading of the input word covers the pattern (`word_cover`): every entry of Γ₀ that is not an object stands over a vertex of the tree and is an entry of the layout of the columns, from which Θ′ is read, or it is the one node of its vertex |
| `StructureNames.v` | the names of the first-or-last rule (`st_name`, `mk_st`, `st_eqb` with its soundness) and its heads at an index (`at_head`, `sig_ix`), with no rows, for files that only write terms with these heads |
| `Structures.v`, `StructuresExamples.v`, `StructuresSlowExamples.v` | the first-or-last rule of `spec/kernel-summary.md` §6, one family for both directions with the direction in the name: (form) U_i, (gen) υ_e, (lift) [σ] with its cell at each entry, (unit) p : C[[τ]] ⟹ p⦃h⦄ : C and (unit-β) p⦃[τ]⦄ ≡ p with C displayed and unrestricted (`usual_unit` derives the old [υ]_X ≡ 1), and naturality by contraction (`notes/morphisms-by-contraction.md` §2): (nat) p : C[σ, 1_σ] ⟹ p⟨h⟩ : C with C displayed in the index, its bottom source over Γ, σ and its bottom target a carrier B of τ, N ↓ B or B ↓ N with N over Γ, or over Γ, σ (a syntactic scan, so no target can flip polarity), and (nat-β) p⟨1_σ⟩ ≡ p. In (nat) and (unit), C may be over a frame G → (Γ and the first entries of σ, any number of them; of τ in (unit)), for parameters that the signature does not use. A frame that contains all of σ lets C mention a p that depends on σ, which the sheet has (`ConstantTargets.v`). A morphism has h_X at carriers and h_e : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e at other entries, with ⟨h⟩ (nat) over the prefix before e at C_e, the type of S(h) ; τ_e; 1_σ is 1 and the (nat-β) cells; the recursion is on the length of the signature only and no end is read. `usual_lift_cell` derives the cell of (lift) at an operation in its usual form υ_e ; T([σ]) ≡ S([σ]) ; σ_e by determination ((nat) at the type of the move, given at 1_σ by (nat-β) and a unit coherence). Signatures: carriers, operations S → T with one source or a list source ⟪S₁ … Sₙ⟫ (the multimap (S₁, …, Sₙ ▸ T), read place by place; for last one carrier and the other places fixed; S(h) ; σ by planar substitution `mm_psub` at each carrier, `lpre`), cells between one-source maps and cells between cells (and cells of type ≡ between list-source maps, `lwhisk`), with S, T and the Sᵢ a carrier or an object over Γ (or a former applied to carriers, as in `MultimapStructures.v`) and ends any terms; first asks for carrier targets unless the index displays a base t over Γ (`based`), last asks for sources that are a carrier X or X extended at an earlier entry x : X → P along any n : N → P over Γ, the lax pullback N ↓ X or X ↓ N (`ext_head`, `notes/extension-by-comma.md` §1), where S(h) is the (nat) former over the prefix up to x. The table's test for equal heads is a parameter of the section. Examples: P ⊗ ℕ (lift cells by hand and in usual form, the context of (nat), (nat) and (nat-β) at P → B, refusals of a moving source, of an operation or former as target, of the wrong p), A × B, the interval and the path object, an end 1_X, composite ends for first and for the lax comma, (X, f, g, r : f ; g ⇒ g ; f), globes of both kinds, an end 1_a of a cell between cells, a horizontal composite (α ▹ g) · (f ◃ β) in the ends of a 3-cell, the last structure of "a is cocartesian" from `FibData.v`, the disks of §6 with their base, also with their cell c, and the old refusals (grammar, bases). Cells of every dimension: an entry's type is a tower of levels of → and ≡ with no → above ≡ (S130), whiskered level by level (`whiskN`: raw coherences at →, induction on ≡ at ≡); examples at dimensions 4 and 5 (globes, a truncation, globes of ≡, and a mixed tower refused). Not yet: operations with no source, levels of → between list-source maps (S127), μΔ′ and ∀Δ′ (limits, cotensors) (N ×_P X is replaced by N ↓ X, and derived on paper: `notes/extension-by-comma.md` §2), the grpd_k datum, structures in multimaps, stability under substitution in Γ, the derived results as theorems |
| `CommaSourcesExamples.v` | the last structure of (W, x : W → P, e : N ↓ W → T) over N, P, n, T and its dual with W ↓ N: (form), (gen), (lift) and its cell at e, the context of (nat); refused: N ↓ W at the ends of a first entry, as a target, and in a first signature with a base; an N that uses the carrier, an X that is not a carrier, an x that is not an entry, N ↓ W as a place of a list source. A comma object over the parameters alone is an object over Γ |
| `Kernel.v` | The one table of the kernel: its heads are the sum of the formers' names (the coherence rule with the globular or the planar condition, the multimap heads of `Multimap.v`, `Structures.v`, descent (`Desc.v`), (shape) (`ShapeInputs.v`), definitions). Substitution, typing of types and uniqueness of types are stated for it once. The header says what a former must provide to join. `kernel_globular`: it has the rows of the globular rule at every index whose coherences hold coherences only |
| `KernelCells.v`, `KernelPlanarExamples.v` | the main results about cells of type ≡ in the kernel's table with definitions; planar composites, the cell ≡ between the two orders of an interchange, and its arrow, there |
| `GapDefect.v` | a defect of the kernel's table (S127): the types of cells between multimaps record no gap, so for m : (X, Y ▸ T) the interchange square of a directed cell at X and one at Y is typed in both directions (`total_accepted`, `reversed_accepted`). The models have one direction only. The cells of type ≡ between the two ways of writing the boundary are not written out |
| `LastEntries.v` | what a last structure's signature may contain, for every signature of the kernel's table: if any row fires, (unit) and (unit-β) included, its index is a signature, followed by nothing or by a displayed type C, possibly over a frame, and each entry after the parameters is a carrier, starts at a carrier, at a carrier extended (N ↓ X, X ↓ N) or (an operation) at a list with one carrier and the other places fixed, or belongs to a grpd_k (any k) pair (`kernel_last_entries`, for a table whose test of equal names is sound), so never the datum of trunc n; `kernel_last_operations` reads the second context of an index as data only when `data_ok` holds, since it may also be a frame |
| `CarrierData.v`, `CarrierDataRows.v`, `CarrierDataExamples.v`, `StructuresGrpd.v`, `StructuresGrpdExamples.v` | the data a grade adds to a carrier X, as entries a first signature displays after X: `grpd_k` = Inv(ev_k) over the k-globe C_k X for every k ≥ 1, and `trunc n` (s : P_{n+2}X → C_mX, ε : δ_n ∘ s ≡ 1) for every n ≥ −2. The rows read a pair's grade from its first entry (`grade_of`) and compare it with the computed datum; a last signature takes none (`no_last_data`: the old core last(W; e; grpd_k of W) is refused at every k, and Core(Y) is in `CoreCan.v`). `CarrierDataRows.v`: the k-globe and its parallel pairs are signatures with rows at every k. Unfolding fixes every datum (`GrpdNatural.v`, `datum_fixed`). Examples: C₃X, δ₂, grpd₃, trunc 2, \|W\|₃ |
| `KernelContraction.v` | the results about contraction in the kernel's table, with planar patterns and definitions: the rule accepts only what some order of steps contracts (`kernel_accepts_only`), all of it for pasting contexts (`kernel_accepts_iff`) and in one order of Γ₀ otherwise (`kernel_accepts_in_order`), Δ and A determine the index (`kernel_one_index`), all orders of steps agree (`kernel_runs_agree`), κ is typed (`kernel_kappa_typed`), and what the premise on κ says (`kernel_premise_iff`) |
| `ContractDeep.v` | patterns that hold coherences only at every depth, kept by substitution, contraction and refl; a rule with more heads and a wider condition has the rows of the globular rule there (`wider_rows`) |
| `ConeCells.v`, `ConeCellsExamples.v` | Not kernel rules. A cone's sources are carriers only, never N ↓ X. (β₁) is withdrawn since morphisms are by contraction, so the claims on υ ∘ [k] ≡ k below no longer hold: the types of the terms to be derived from (tensor) (`notes/port-scope.md` N24), as rows of a table of their own. (lift) at 1-cells and 2-cells of cones (`notes/cells-of-structures.md` §5.1–5.2): a cone is a last signature with one carrier, operations into objects over Γ and cells between operations; a k-cell of cones has at each entry a component of the type of the interchange cell (k_r : r ; k_v ⇛ k_u ; r′ at k = 1, K_r : (r ◃ K_v) ; k′_r ⇛ k_r ; (K_u ▹ r′) at k = 2), and the rows give [k] : [c] ⇒ [c′] and [K] : [k] ⇛ [k′], and υ ∘ [k] ≡ k at operation entries. Examples: the disk pairs (1, 1) and (2, 1) at the cone of an arrow, reversed types refused, two cells, β at a, refusals. Not yet: υ ∘ [k] ≡ k at cell entries and k = 2, (unit) at cells, ≡ entries, entries of dimension 3 (the pair (1, 2)), k ≥ 3 |
| `PlanarRigid.v`, `PlanarRigidExamples.v` | rigidity of planar trees without cells (ledger S105 (i), `notes/reviews/planar-rigidity-2026-12-23.md`): `listing` lists the subtree above an edge in a well-formed order (input subtrees left to right, then the edge, then its producer); `rigid` proves that two type-preserving maps into a context with unique producers (`unique_out`) that agree at an edge agree on its listing; `covers` checks that the listing from the root reaches every entry (run on the examples, not proved for every tree). Examples: listings of four trees, well-formedness of their order, and the swap of two producers of one edge, a nontrivial automorphism refused by `unique_out`. `listing2` and `rigid_cells` do the same with a chain of cells at each vertex (start of the chain, then along it), under `unique_start` and `unique_cell` and the hypothesis that the maps reflect incoming cells (true of bijections); examples on W and V, and refusals of two cells out of one node and of two starts. Not yet: higher cells at a vertex, root to root for bijections |
| `PlanarNatural.v` | the planar table does not see definitions: **`planar_table_natural : natural planar_table`** (`Definitions.v`), so lists of definitions over it are conservative. The multimap rows are in `MultimapNatural.v`, for every table that has them (`mm_natural`, `mm_image`). The coherence rows let the list former and planar substitution through as extra heads; `ContractNatural.v`'s `coh_natural_with` proves the coherence rule natural for any extra heads that the map fixes at the arity of their rows (`extra_fixed`), and `coh_natural` is its case with none. Unfolding fixes the two heads because they have rows at d_nil and so no definition |
| `Telescope.v` | a closed context with q parameters placed over a context along a substitution (`instantiate` of `Brep.v`): it is well formed, it commutes with substitution and with maps of tables, for every context at once. Unfolding definitions leaves a context as it is when each former in it has a row, which is a computation (`rooted_fixed`) |
| `FibData.v`, `FibDataExamples.v` | "a is cocartesian" for a cell a between maps T → E, as an inverse of the map χ(a) : L → R of last structures (`spec/kernel-summary.md` §7, `notes/fib-by-a-cocartesian-arrow.md` §3); Fib(X) as a closed context over X (E, p, α, o, ℓ, c, and that ℓ is cocartesian, two entries); and a map of fibrations over b : X → X′ (h, s, and that ℓ ▹ h is cocartesian). Both contexts are well formed over any arguments and commute with substitution and unfolding, and χ has its type over a generic a. Checked by computation in the kernel's table. That the two are properties is not proved. `Design/FibrationTests.v` has the tests of the definition by lifts in bicategories, in its form before `CocartesianForm.v`: it accepts 1_X for every bicategory X and refuses a lift with a non-invertible naturality cell over ⊤. Not here: cells of maps, map objects, the descent rules |
| `CocartesianForm.v` | factorisations through f in place of ℓ ▹ p (`spec/kernel-summary.md` §7, `move`): the last structure Q, the map `move` : R(ℓ) → Q and a candidate inverse `move_back`, and the map P : L → Q of the earlier form of Fib(X), all typed over the generic family in the kernel's table. At a point the formulas of `move` take the parts of χ(ℓ) to those of P (`move_chi_k`, `move_chi_r`). That `move` is invertible is in `CocartesianEquiv.v` |
| `LastLifts.v`, `CocartesianEquiv.v` | `natural`: for a morphism h : σ → τ of structures of a last signature and a construction Φ from structures to maps into a fixed object, h ; Φ(τ) ≡ Φ(σ), by one use of (nat) with a frame; so a composite of two lifts is one lift. `change`: a lift does not change up to ≡ when its last two entries k, r move along ≡. With them, over generic E, X, p, T, g, f, φ, α, o, ℓ, c and in the kernel's table: `move` ; `move_back` ≡ 1, `move_back` ; `move` ≡ 1, the element of R(ℓ) ≡ Q with its cell to `move`, and χ(ℓ) ; `move` ≡ P. |
| `FactorisationForm.v` | the two forms of "a lift is cocartesian" are equivalent, over generic E, X, p, T, g, f, φ, α, o, ℓ, c in the kernel's table: an inverse of χ(ℓ) gives one of P : L → Q (`chi_gives_P`), and back (`P_gives_chi`). It adds to `CocartesianEquiv.v` that maps with an inverse are closed under composites and cancellation (`after_ok`, `cancel_ok`) |
| `InvertibleLift.v` | the data of the lift of an invertible cell φ (`notes/fibrations-by-lifts.md` §4): α := g, o := φ̄, ℓ := 1_g and the coherence c, over a generic (φ, φ̄, h : \|φ̄\| ≡ φ), with χ(1_g) : L → R and its candidate inverse, typed in the kernel's table. |
| `InvertibleLiftEquiv.v` | the lift of an invertible cell is a lift: χ(1_g) and its back map compose to identities, so `invertible_lift` has ℓ, c and both entries of "ℓ is cocartesian" in the types of `FibData.v`, over a generic (φ, φ̄, h), in the kernel's table. |
| `GroupoidFibrations.v` | every map to a groupoid is a fibration (`notes/fibrations-by-lifts.md` §4). `every_cell_invertible`: over X with its datum `grpd1` (`CarrierData.v`), every cell φ : a → b between maps W → X has φ̄ : a ≡ b with \|φ̄\| ≡ φ, by three uses of (nat). `groupoid_fibration`: for p : E → X, all entries of Fib(X) of `FibData.v`, as a substitution into `fib`, in the kernel's table. |
| `TopGroupoid.v` | ⊤ is a groupoid: every cell α : a → b between maps W → ⊤ has ᾱ : a ≡ b with \|ᾱ\| ≡ α (`top_cells`), from (unit) for ⊤ at the source ⟪W, ⟦D¹⟧⟫ and (shape). So ⊤ has the datum `grpd1` (`top_groupoid`), and every A → ⊤ is a fibration (`every_object`, all entries of Fib(⊤)), in the kernel's table |
| `FramesNat.v`, `FramesUnit.v` | each term of (nat) or (unit) with a frame g : G → Γ has a frame-free term of the same type. For any number of carriers, the row of (nat) with a frame is the row without one over G (`nat_row`, `natb_row`, `nat_frame_typed`). For one carrier, first or last, each term of (unit) with a frame has one of the same type, written out as `unframed`, from (unit) without a frame and induction on ≡ (`unit_frame_derived`), and (unit-β) holds for it (`unframed_beta`). The argument for all signatures is `notes/frames-are-derived.md`. Not shown: that frames can be removed from a whole derivation |
| `Desc.v`, `DescExamples.v`, `DescUniversalExamples.v` | the rule for descent (`spec/kernel-summary.md` §7), (effective), as rows of operation symbols: at ≡ over the pseudo pushout and at → over the cylinder A ⊗ I. The types are one function of the base S, the glued object G, its map to S and the two pieces: the data of a fibration for G → S (`FibData.v`) and an inverse of each map from a given total into the restriction of G. Every row has a well-formed arity and type (`desc_rows_ok`), and applies over any context (`part_at`). Checked: an endomap of a family glued along the cylinder; refused: an inverse of another map at ≡, a map the other way at →. Unfolding definitions does not change a row (`desc_natural`; `descent_natural` in `Kernel.v` for the kernel's table). The rows are assumptions of the kernel, and their soundness is argued in the notes and not proved here. Not here: the derived (universal), of which only the map at ≡ is written (`can`), the transport of G, and the cartesian rule |
| `CircleExamples.v` | descent at the circle, S¹ = ⊤ ⊔_{⊤ ⊔ ⊤} ⊤: for a fibration F over ⊤ and any invertible h over ⊤ ⊔ ⊤, the data are an instance of the arity (`circle_data`) and every symbol of the rule at ≡ applies (`circle_part`). The instance with fibre ℤ is `CircleZ.v` |
| `ConstantTargets.v`, `Equations.v` | two consequences of (nat) with a frame that contains σ: p⟨h⟩ ≡ p if the target of p is over Γ, σ (`constant`), and p⟨h⟩ ≡ p ; h_X if p : S → X (`carried`), so the components of a morphism can be given by cells in the usual form. `Equations.v` is a calculus for writing cells ≡ between composites, with a typing lemma for each step |
| `FamilyCases.v`, `FamilyMaps.v`, `FamilyOver.v` | over any context and over ⊤: maps out of N ↓ (O ⊔ O) by cases (`by_cases_ok`, `by_cases_at_ok`) and their uniqueness (`agree_ok`), from the last structure ∀(P ← W; N ↓ W → Z); E ↓ D and E ×_⊤ D are equivalent (`cd_ok`); a map h over O ⊔ O from one map for each copy of O (`h_legs`, `square_ok`), with h ; h′ ≡ 1 if the maps are inverse at each copy (`h_inverse_ok`). No rule is added |
| `CircleFamilies.v`, `CircleZ.v` | for every object A with e : A → A and an inverse e′ on both sides, the h over ⊤ ⊔ ⊤ that is 1 and e at the two points, with its inverse (`hA_inverse`), and the family over S¹ with fibre A glued by it: the data are an instance of the arity of the rule at ≡ (`glue_data`), so every symbol applies (`family`). At ℤ and the successor this is the universal cover of S¹, in the empty context (`universal_cover`). ΩS¹ ≃ ℤ is in `CircleLoops.v` |
| `OverIdentity.v` | a cocartesian arrow is invertible at every point where it lies over an identity: for a : u → v with an inverse of χ(a) (`FibData.v`), t : W → T and b : (t ; u) ; p ≡ (t ; v) ; p with \|b\| ≡ (t ◃ a) ▹ p, there is ā : t ; u ≡ t ; v with \|ā\| ≡ t ◃ a (`over_identity`), in the kernel's table. |
| `Retraction.v` | over the data of Fib(X) of `FibData.v`, with T = p ↓ X, q : T → E and the transport α : T → E: the lift ℓ : q → α is invertible at every point where the cell of T is (`transport_id`), so for η : E → T given by (1, p, 1) there is η ; α ≡ 1 (`retraction`), in the kernel's table. |
| `PointMorphisms.v` | tools for morphisms h : σ → τ between points of a last structure: the cells σ_k ≡ h ; τ_k behind the kernel's raw components, the cell h ; [τ] ≡ [σ] between the lifts, and what it is after each universal component. Also lemmas that type a term at long arguments |
| `PullLifts.v` | maps into a base change i\*E: h ; [τ] ≡ [σ] from e ≡ h ; e′ and x ≡ h ; x′ that agree over the base (`pull_fuse`), and what this cell is after the two universal maps (`pull_fuse_at`) |
| `PointTransport.v` | for p : E → S with a transport, how E ↓ x, S(x) ; α and the comparison r_x : E ↓ x → E_x with the base change vary with x : W → S: r_x ; b_h ≡ S(h) ; r_x′ over E (`square`) |
| `PointLifts.v` | the last structure over S of maps E_x → F over E: a map φ : f ≡ b_h ; f′ over h : W → W′ gives h ; [x′, f′] ≡ [x, f] over S (`point_fuse`, `point_fuse_at`) |
| `PushMaps.v` | maps out of S = B ⊔_A C: [σ] ; h ≡ [τ] from the pieces (`push_fuse`), and for x : P → S with points over ι_B and ι_C that agree over A, a map Φ : S → P with Φ ; x ≡ 1 (`push_section`) |
| `FamilySections.v` | over the data of Fib(S), with p ≡ y ; x for x : P → S: a map e : E ↓ x → F with e ; m ≡ S(x) ; α gives E → F with E → F → E ≡ 1 (`section_of`) |
| `GluedPoints.v` | over S = B ⊔_A C, maps f_B : E_B → F and f_C : E_C → F over E that agree over A give points β and γ of the structure of `PointLifts.v` with j ; β ≡ k ; γ over the cell of S (`rKK_ok`) |
| `GluedSections.v` | so for a family E over S = B ⊔_A C with the data of Fib(S), and any m : F → E: maps on the two pieces over E that agree over A give a section E → F of m (`glued_section`) |
| `FullyFaithful.v` | for s : A → B with a left and a right inverse, whiskering with s is a bijection on cells: every x : s ; a ≡ s ; b is s ◃ y for a given y (`full_at`) |
| `IntegerMorphisms.v`, `IntegerMaps.v` | two maps h, h′ : ℤ → X that agree at 0, with cells s ; h ≡ h and s ; h′ ≡ h′, are equal (`integers_same`), and this cell commutes with the two given ones (`integers_same_suc`) |
| `CellsByPoints.v` | two cells P, P′ : F ≡ G between maps out of A ×_⊤ (⊤ ⊔ ⊤) are equal if they are equal on the two copies of A (`cells_by_points`) |
| `CoverPoints.v`, `CoverData.v`, `CoverArgs.v`, `CoverTotal.v` | the total space E of the universal cover of S¹ is a point: E → ⊤ → E is 1 in the empty context (`total_is_point`). The calculation at the two points is over an abstract context (`at_points`, `KKq_ok`), which has arguments at the universal cover (`Qz_ok`) |
| `CircleLoops.v` | **ΩS¹ is ℤ**: a cell ℤ ≡ ΩS¹ in the empty context, where ΩS¹ is the base change of ⊤ → S¹ along itself (`loops_of_the_circle`). Also: base change along equal maps from equal objects gives equal objects (`cong_p_ok`, `move_p_ok`). Which loops 0 and the successor go to is in `CircleZero.v` and `CircleSuccessor.v` |
| `BaseChangeArrow.v`, `CircleMap.v` | the map of base change along equal maps from equal objects, as a lift (`base_change_arrow`), and a lift followed by such a map (`lift_then_map`). So the map g : ℤ → ΩS¹ of the cell in `CircleLoops.v` is an explicit lift (`gmap_is`) |
| `PullLiftLoops.v` | lifts into a base change i\*E: composition with a loop i ≡ i as a map (`Lam`), and s ; g ≡ g ; (that map) for a lift g whose cell changes by the loop along s (`suc_then_lift`) |
| `GluedCellOver.v`, `PointValues.v`, `LoopOverCover.v`, `CoverOverLoop.v` | the cell of an object glued over S = B ⊔_A C lies over the cell of S (`glued_cell_over`, over the arity of the rule), what this says at one point of A (`value_at_point`), and for A = ⊤ ⊔ ⊤ that going once around the base is the loop of S (`cover_over_loop`). The last file has the arguments at the universal cover (`cover_args`) |
| `CircleSuccessor.v`, `CircleZero.v` | for g : ℤ → ΩS¹ as above, in the empty context: suc ; g ≡ g ; (composition with the loop of S¹) (`successor_goes_round`, with the loop written out in `the_loop`), and 0 ; g is the constant loop (`zero_is_constant`). Not here: that g is an equivalence of groups |

**Adding a former.** One file per family, `Core/<Family>.v`:

1. An inductive type of names, with a boolean equality and its soundness. What varies without bound goes in the index (`Data`: contexts with marked entries, types, terms, substitutions), numbers go in the name.
2. A function from names and indexes to `option (row K)`, over any `K` with an injection of the names into it, as `coh_rows` (`Contract.v`). It matches the exact shape of the index and returns `None` otherwise. Every part of the index that the rule needs to be typed is a premise. The arity and result of a row are checked anyway.
3. What a rule asks of an argument, that it is invertible for example, is an entry of the arity (c : a ≡ b, d : \|c\| ≡ t), never a premise.
4. Theorems that the rule holds in any context, by `by_row` (`CellsTyped.v`), and examples with refused terms.

Substitution, uniqueness of types and the checker then hold with nothing to prove. The table of the whole kernel will take the names of all families as one sum type.

Missing against the sheet: multimap motives.

The Gray condition as programmed (`GraySupport.v`) has no coherence case between objects. It is stricter there than the sheet, where 1_x over the context x is in the coherence case. 1_x is accepted there in the operation case.

### Naturality cylinders (port part R4, in progress)

*Removed 2026-12-23:* the lids of Lemma F (`Lid.v`, `LidTwo.v`, `LidThree*.v`), `Triangle.v`, `TopFiller.v`, `TopFillerTest.v` and `Named.v`, which ran in the kernel with (DES) and marks, and `Closing/`, the canonical choice of declarations for binders (R11). The last commit with them is 46ac239b267fa200d64b87a8b186f1aa6ea770bc.

`Naturality/` computes the naturality cylinders that the cone rule at X_i
needs, as functions on closed data (Agda: `CaTTExp.Naturality`). Nothing about
them is proved yet: the typing theorems are the next step. The `*Test.v` files are
evaluated checks (`vm_compute`), which the build reruns.

| File | Content |
|---|---|
| `Glue.v` | discs, composites of two discs glued along a k-cell (`comp`), the whiskers `rw`, `lw` and their types |
| `Cylinder.v` | selections, cylinder data, the source actions, `cyl` (t↑), the ends `a_end`, `b_end`, `cyl_ty`, the cylinder context `cyl_ctx Kf Q Y` and the generic datum `gen Y` |
| `DimOne.v` | the filler family `k1` for coherences of dimension 1: the ladder over a chain, with `fill` between 1-cells of equal path. Its typing is checked by evaluation on the lengths below, not proved |
| `GlueTest.v` | composites under the CaTT and Gray side conditions; Q↑Y well formed on discs |
| `DimOneTest.v` | by evaluation only: `k1` accepted with type exactly `cyl_ty` on chains of length ≤ 3 (CaTT) and ≤ 2 (Gray) for every up-closed selection, and t↑ typed for composites in a chain |


`StrictCell.v` defines cells and transport along chain maps.
`StrictTypedMap.v` proves this transport for cellular substitutions.
`StrictClosureReconstruct.v` proves that closed support determines a
cell in a pasting context. `StrictHomAttachment.v` constructs the total
cell by verifying the per-hom rows under each pasting extension and
combining them with the tensor boundary law.
`StrictSoundness.strict_soundness` proves that every pure derivation over
a pasting context denotes a cell of the strict model for the variable-form
Gray side condition.

What these theorems do not say:

- `strict_soundness` covers the pure theory only, in a context that is itself a
  pasting context. It says nothing about formers.
- That the side condition is the one of the Agda development is checked by
  replaying verdicts, not proved.
- `trunc n` is not a mark of the kernel, because the spec defines it by its
  filler. In the replays an ambient `trunc n` is written as the groupoid mark it
  entails. The mark `linv_p` of the spec has no clause.

`Print Assumptions` reports no global axioms for the core and symbolic
checkers, mark substitution, the CaTT certificate and typed mark
checkers, the kernel with formers (soundness, completeness, substitution,
presupposition, unfolding of definitions),
closed-support reconstruction, total-cell construction, and
strict-model soundness. The executable trust is
described above.

## Horiz3 query 2

Rocq 9.3.1 built the packed typing theorem for all 779,079 certificate
entries against the independent query in 3 minutes 49 seconds at 2.7 GiB
peak resident memory. The extracted CaTT checker accepted the same
certificate in 77 seconds at 1.7 GiB. The verification used the data
at commit `20a8f4e564891df897d131c721c165a2c179eb1a`.
[`data/horiz3-certificate`](https://github.com/AHartNtkn/CaTTExp/tree/data/horiz3-certificate)

From `rocq/`, fetch and check the existing certificate:

```sh
git fetch origin refs/heads/data/horiz3-certificate
mkdir -p .verification/horiz3
for table in DagHoriz3Q2Data DagHoriz3Q2QTable; do
  git show "FETCH_HEAD:$table.agda.xz" | xz -d > ".verification/horiz3/$table.agda"
done
python3 dag_query.py --scheduled \
  --query-table .verification/horiz3/DagHoriz3Q2QTable.agda \
  .verification/horiz3/DagHoriz3Q2Data.agda > .verification/horiz3.txt
./cattexp-reference --catt .verification/horiz3.txt
```

To build the packed Rocq theorem from the same two files, use:

```sh
python3 dag_query.py --rocq --packed --native --scheduled \
  --query-table .verification/horiz3/DagHoriz3Q2QTable.agda \
  .verification/horiz3/DagHoriz3Q2Data.agda > .verification/Horiz3.v
rocq compile -Q . CaTTExp .verification/Horiz3.v
```

The original producer is available through `regenerate_horiz3.py` for
regenerating the answer from the committed query.

`Surface/` checks the parts of `notes/surface-faithfulness.md` that are about words, on the raw syntax of `Syntax.v`. It uses no kernel. The parts about the kernel are in `Core/`: `Words.v`, `SurfaceTheory.v`, `SurfaceClauses.v`, `Collapse.v` and `IndexNormal.v`. No axioms.
- `Words.v`: composites, whiskers and identities as raw coherences in every dimension, their dimensions and their behaviour under substitution, and the equations (A), (U) and (D₀). That the composites are typed is proved in `CompositesTyped.v`, and checked for 13 small cases in `WordExamples.v`.
- `Composites.v`: two disks glued along a k-cell are a pasting context, the faces of the generic composite are parallel, and the substitution given by two cells that meet is typed. The judgment is a parameter, and the side condition is a hypothesis.
- `CompositeSide.v`: the Gray side condition for every generic composite, in every dimension (`composite_side`). It computes the support of each face: it is a boundary of the glued disks. So a composite is always an operation, and from dimension 2 on its two faces do not have the same value.
- `CompositeFull.v`: the generic composite uses every variable of its glued disks, so the condition Gray.CcV holds between it and itself (`composite_full`).
- `CompositesTyped.v`: `comp_wf`. The composite of two typed cells along a k-cell is typed when the k-target of the first is literally the k-source of the second, one of the two has dimension k + 1, and both have dimension > k. This holds over every signature whose constants have closed, typed types. Each cell is asked to be typed with its whole boundary, which follows from the cell being typed (`wf_cell`). `Core/Words.v` has the theorem for the kernel.
- `NormalForm.v`: the normal form (NF′) of words over atoms, computed by structural recursion. `nf_equal`: words that are equal by (A), (U) and (D₀) have the same normal form, in every dimension. A block needs a whisker on both sides. Clause (ii) is in `TrivialCoherences.v`. `WordTerms.v` connects the words here to the raw terms of `Words.v`.
- `NormalFormSound.v`: the converse, for typed words over a typed globular signature. `equal_iff_nf`: two typed words are equal by (A), (U) and (D₀), through typed words, exactly when they have the same normal form. A composite counts as typed when the faces it is glued along have the same normal form. Typed words fit (`typed_fits`), have typed faces and satisfy the globular equations. `WordExamples.v` gives a signature that meets the hypotheses.
- `WordTerms.v`: the words of `NormalForm.v` as the raw terms of `Words.v`. The face of a raw composite is the composite of the faces, literally (`raw_face`). Over a signature, a word is a typed term exactly when its composites meet literally (`words_wf`). Here a word is one whose composites have factors of dimension ≥ 1 (`composites`). This leaves nothing out: every word of `Words.v` is the reading of such a one (`word_raw`). Different words are different terms (`raw_injective`). Words that are equal by (A), (U) and (D₀) through typed words have the same normal form (`equal_words`). The atoms may be any typed cells that are no composites and no identities, as long as their faces are words. The words are composites of arrows only: cells of type ≡ and mixed whiskers, which clause (i) of the note also covers, are not there. The converse is not claimed for literal typing. `WordExamples.v` has a context with a composite face that satisfies the hypotheses. `Core/Words.v` has these theorems for the kernel.
- `TwoSorts.v`: words with cells of type ≡, built from atoms, 1, refl, composites and whiskers of both sorts, and |·|. The laws are (A), (U) and (D₀) for both sorts, (u) |refl| = 1, and (i≡). `equal_iff`: two typed words of one sort are equal exactly when their arrows have the same normal form, that is the normal form of `NormalForm.v` after |·| is erased and refl is read as 1. `equal_iff_bar`: two cells of type ≡ are equal exactly when their arrows are. `composites_meet`: the faces that a composite is glued along are equal as words of the sort they share. The words are formal: atoms have given sorts and faces, and composites meet up to equality. The words as terms of the kernel, and clause (ii), are not there. `TwoSortsExamples.v` has a signature that meets the hypotheses, |c · d| = |c| ; |d|, and two parallel cells that are not equal.
- `TrivialCoherences.v`: clause (ii) for words over atoms. Some atoms are marked trivial, with equal faces, and a new law replaces each by the identity on its source. `equal_iff_clean`: two typed words are equal by (A), (U), (D₀) and this law exactly when their normal forms agree after every trivial atom has been replaced. Atoms are compared literally, where the note compares their arguments up to ≈.
