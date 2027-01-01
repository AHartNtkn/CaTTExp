(* Substitution probe for the exact source of the e comparison. *)
From CaTTExp.Tests Require Import OverStar Def19FillerClassifier Def19TensorShape Def19RestrictedFullnessClassifier Def19FillerParameters Def19FillerRegistry.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Facts Require Import UnaryArrowTransport KernelDecidable.

Local Definition source_type n :=
  let X := Def19FillerParameters.x n in
  let W := var (n - 2) in
  let H := var (n - 1) in
  let h := var (n - 3) in
  let a := var (n - 4) in
  let b := var (n - 5) in
  let d := var (n - 6) in
  let arrow := unary_arrow 0 W X (thenm W H X h a) (thenm W H X h b) in
  let f := term (pre W h (Cel (view (unary_arrow 0 H X a b)) d)) in
  cell Eq 0 arrow f (var (n - 7)).

Definition generic_e_source_context :=
  source_type 7 :: Def19FillerParameters.g7.

Definition generic_e_source_pair (_ : unit) :=
  transport 2 (fam Cart Before 8) (view (source_type 8)) (var 0).

Definition concrete_e_source_arguments :=
  let k := S Def19FillerClassifier.d_components in
  let H := gen (wk_sg k fullness_arrows) in
  let Q := gen (wk_sg k fullness_fillers) in
  [var 0; Q 2; var 3; H 2; H 1; Q 1; Q 0; H 0] ++ vs k 9.

Definition generic_e_source_acceptance (_ : unit) :=
  let T := generic_e_source_pair tt in
  check_kernel [] (j_tm generic_e_source_context (fst_ T) (pT T)).

Definition generic_e_source_substitution_acceptance (_ : unit) :=
  let Γ := sg_ctx Def19FillerClassifier.fullness_e ++ Def19TensorShape.terminal_family_context in
  check_kernel [] (j_sub Γ concrete_e_source_arguments generic_e_source_context).
