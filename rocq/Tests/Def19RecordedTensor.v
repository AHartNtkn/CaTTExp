(* The source of e's over-cell transport is a pullback along h ; b.
   Its only outer dependencies are the carrier and its El. *)
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19FillerRegistry.

From CaTTExp.Checker Require Import Registry.
From CaTTExp.Facts Require Import KernelDecidable.
Definition recorded_full_tensor_fixture w c :=
  tensor_fixture_at (over_cell w c [] (Some 2) :: Def19FillerClassifier.fullness_e).

From CaTTExp.Facts Require Import SharedTermSubstitution.
From CaTTExp.Tests Require Import Def19GenericFirstComparison Def19FillerParameters.
Definition recorded_first (_ : unit) :=
  let f := Def19FillerParameters.f 13 in let x := Def19FillerParameters.x 13 in
  shared_sub_tm opaque_filler_arguments
    (compact_filler_first f x (var 12) (var 11) (var 10) (var 9) (var 8) (var 7)
      (var 6) (var 5) (var 4) (var 3) (var 1)).
