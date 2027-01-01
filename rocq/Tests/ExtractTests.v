(* Extract the shared test corpus and the verified checker with diagnostics. *)
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus.
From CaTTExp.Tests Require Import Def19TensorRegression Def19FillerClassifier Def19RestrictedFullnessClassifier Def19FillerRegistry
  Def19FillerContextStages Def19TransportParameters Def19FillerArguments Def19TensorClosure Def19TensorFixtureCheck.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Set Warnings "-extraction".
(* Keep the fixture's large values behind the selected test callback. *)
Extraction Inline
  Def19FillerClassifier.fullness_e Def19RestrictedFullnessClassifier.fullness_fillers
  Def19FillerRegistry.opaque_filler_arguments Def19FillerContextStages.fixture_arguments
  Def19TransportParameters.concrete_e_source_arguments
  Def19FillerArguments.concrete_sub11 Def19FillerArguments.concrete_sub12
  Def19FillerArguments.fixture_context Def19FillerArguments.fixture_H Def19FillerArguments.fixture_Q
  Def19TensorClosure.c Def19TensorClosure.w Def19TensorClosure.e_prefix Def19TensorClosure.P
  Def19TensorClosure.padded_fixture Def19TensorClosure.padded_outer_context Def19TensorFixtureCheck.e_transport_source
  Def19TensorFixtureCheck.Σ.
Extraction "kernel.ml" extracted_fast_groups slow_groups verified_test eqty eqtm eqentry.
