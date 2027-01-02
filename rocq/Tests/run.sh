#!/bin/bash
# Run the default, slow or selected verified corpus. Build the kernel first (rocq/README.md).
set -e
cd "$(dirname "$0")"
[ ! -f ../env.sh ] || . ../env.sh
build_proofs() {
  # Start with the shared OverStar prerequisite and the proofs that feed
  # extraction. Rocq supplies the rest of the import order.
  local proofs=(
    OverStar Def19TensorRegression TestCorpus VerifiedCorpus
    Def19TensorFixtureCheck Def19OrdinaryExpansion Def19SlicedExpansion
    CoreSliceLiftCounterexample PlacesAmbientTypedProjection StandaloneDecisions CutScopeProbe
    NestedCoreChecks NaturalityScope VerifiedH6Contractions Common Terms Structures
    NotionCases Refused ContractionDomain Naturality Pasting CoherenceChecks ContractionChoices
    LiftSubstitution CoreSliceMorphisms FamilyCellTargets NaturalityRenaming
    DisplayedPresupposition IntrinsicRenaming RecordedSourcePresupposition
    PlacesAmbientCounterexample PlacesAmbientBareStructure AmbientFixedPullback
    CoreSliceProjectionPremises PieceFillerDecisions RawCoherenceChoices StructuralValueTotals
    NestedTotalTargets OrderedCheckerRank DetachedElCuts OrdinaryLastLift TwoBases
    StandaloneJudgments ContractionValueCounterexample PastingContractionOrientation
    SubstitutionVariables SubstitutionJudgments
    VerifiedH6OverValue H6NestedContractions H6CircleLoop H6CircleCases H6TerminalCommas H6TwoGlobes
    InterchangerDirections TernaryInterchangers VerifiedFastPath VerifiedSignatureCases VerifiedBasedGroupoidAppend
    Def19TensorShape Def19RestrictedFullnessClassifier Def19GenericFillerComparison Def19FillerParameters Def19GenericFirstComparison
    Def19FillerClassifier Def19FillerRegistry Def19RecordedTensor Def19FillerContextStages Def19FillerTargetTyping
    Def19StageVerdicts Def19TransportParameters Def19FullnessValueWeakening Def19FillerArguments Def19PlanarTargetTyping
    Def19GenericFirstComparisonExact Def19DependentTargetTyping Def19DependentSourceTyping Def19SecondComparison Def19TensorClosure
    Def19FirstComparison Def19TensorPlacement
    VerifiedH6FamilyRefusal VerifiedStarLift OpaqueUnfolding VerifiedOpaqueLifts
  )
  local objects=("${proofs[@]/%/.vo}") dependencies
  dependencies=$(rocq dep -Q .. CaTTExp "${proofs[@]/%/.v}")
  "${MAKE:-make}" -s -f - "${objects[@]}" <<EOF
.DELETE_ON_ERROR:
${objects[*]}: %.vo: %.v
	rocq compile -native-compiler no -w none -Q .. CaTTExp \$<
$dependencies
EOF
}

case "${1-}" in
  --build-proofs) build_proofs; exit ;;
  --proofs-built) shift ;;
  *) build_proofs ;;
esac
out=${OUT:-_build}; mkdir -p "$out"
if [ "${1-}" = verified ]; then
  shift
  exec bash verify.sh "$@"
fi
rocq compile -native-compiler no -w none -Q .. CaTTExp -output-directory "$out" ExtractTests.v
cp diagnostics.ml main.ml "$out"
cd "$out"
ocamlfind ocamlopt -O3 -w -a -package unix -linkpkg kernel.mli kernel.ml diagnostics.ml main.ml -o tests
# Give the native workers room for short-lived syntax while retaining user GC settings.
OCAMLRUNPARAM="${OCAMLRUNPARAM-${CAMLRUNPARAM-s=2M,o=110}}" exec ./tests "$@"
