#!/bin/bash
# Run the default, slow or selected verified corpus. Build the kernel first (rocq/README.md).
set -e
cd "$(dirname "$0")"
[ ! -f ../env.sh ] || . ../env.sh
out=${OUT:-_build}; mkdir -p "$out"
fresh=1                                    # once a file is compiled, the later ones are compiled too
for f in Common Terms Structures OverStar NotionCases Refused ContractionDomain Naturality Pasting CoherenceChecks ContractionChoices CutScopeProbe NaturalityScope LiftSubstitution CoreSliceMorphisms FamilyCellTargets; do
  if [ $fresh = 0 ] || [ ! $f.vo -nt $f.v ] || [ ! $f.vo -nt ../Checker/Check.vo ]; then
    rocq compile -native-compiler no -w none -Q .. CaTTExp $f.v; fresh=0; fi
done
# These proofs also depend on facts outside the checker dependency tree.
rocq compile -native-compiler no -w none -Q .. CaTTExp NaturalityRenaming.v
rocq compile -native-compiler no -w none -Q .. CaTTExp DisplayedPresupposition.v
rocq compile -native-compiler no -w none -Q .. CaTTExp IntrinsicRenaming.v
rocq compile -native-compiler no -w none -Q .. CaTTExp RecordedSourcePresupposition.v
rocq compile -native-compiler no -w none -Q .. CaTTExp PlacesAmbientCounterexample.v
rocq compile -native-compiler no -w none -Q .. CaTTExp PlacesAmbientBareStructure.v
rocq compile -native-compiler no -w none -Q .. CaTTExp PlacesAmbientTypedProjection.v
rocq compile -native-compiler no -w none -Q .. CaTTExp AmbientFixedPullback.v
rocq compile -native-compiler no -w none -Q .. CaTTExp CoreSliceProjectionPremises.v
rocq compile -native-compiler no -w none -Q .. CaTTExp CoreSliceLiftCounterexample.v
rocq compile -native-compiler no -w none -Q .. CaTTExp NestedCoreChecks.v
rocq compile -native-compiler no -w none -Q .. CaTTExp PieceFillerDecisions.v
rocq compile -native-compiler no -w none -Q .. CaTTExp RawCoherenceChoices.v
rocq compile -native-compiler no -w none -Q .. CaTTExp StructuralValueTotals.v
rocq compile -native-compiler no -w none -Q .. CaTTExp NestedTotalTargets.v
rocq compile -native-compiler no -w none -Q .. CaTTExp OrderedCheckerRank.v
rocq compile -native-compiler no -w none -Q .. CaTTExp DetachedElCuts.v
rocq compile -native-compiler no -w none -Q .. CaTTExp OrdinaryLastLift.v
rocq compile -native-compiler no -w none -Q .. CaTTExp TwoBases.v
rocq compile -native-compiler no -w none -Q .. CaTTExp StandaloneJudgments.v
rocq compile -native-compiler no -w none -Q .. CaTTExp StandaloneDecisions.v
rocq compile -native-compiler no -w none -Q .. CaTTExp ContractionValueCounterexample.v
rocq compile -native-compiler no -w none -Q .. CaTTExp SubstitutionVariables.v
rocq compile -native-compiler no -w none -Q .. CaTTExp SubstitutionJudgments.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedH6OverValue.v
rocq compile -native-compiler no -w none -Q .. CaTTExp H6NestedContractions.v
rocq compile -native-compiler no -w none -Q .. CaTTExp H6CircleLoop.v
rocq compile -native-compiler no -w none -Q .. CaTTExp H6CircleCases.v
rocq compile -native-compiler no -w none -Q .. CaTTExp TestCorpus.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedCorpus.v
rocq compile -native-compiler no -w none -Q .. CaTTExp InterchangerDirections.v
rocq compile -native-compiler no -w none -Q .. CaTTExp TernaryInterchangers.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedFastPath.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedSignatureCases.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedH6Contractions.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedH6FamilyRefusal.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedStarLift.v
rocq compile -native-compiler no -w none -Q .. CaTTExp OpaqueUnfolding.v
rocq compile -native-compiler no -w none -Q .. CaTTExp VerifiedOpaqueLifts.v
if [ "${1-}" = verified ]; then
  shift
  exec bash verify.sh "$@"
fi
rocq compile -native-compiler no -w none -Q .. CaTTExp -output-directory "$out" ExtractTests.v
cp diagnostics.ml main.ml "$out"
cd "$out"
ocamlfind ocamlopt -O3 -w -a -package unix -linkpkg kernel.mli kernel.ml diagnostics.ml main.ml -o tests
exec ./tests "$@"
