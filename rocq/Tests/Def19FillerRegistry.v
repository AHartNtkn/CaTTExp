From CaTTExp.Tests Require Import Def19GenericFirstComparison.
From CaTTExp.Facts Require Import Def19SourceComparison TransportSourceCommaMorphism.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Tests Require Import Def19GenericFillerComparison.
From CaTTExp.Facts Require Import SharedTermSubstitution SharedArgumentSubstitution.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19FillerParameters.
From CaTTExp.Facts Require Import RegistrySound KernelDecidable UnaryArrowTransport.
From CaTTExp.Checker Require Import Registry.

Local Opaque compact_filler_comparison_in_context transport d_value_at shared_sub_tm.

Local Definition source_change_parameters :=
  tel_ctx [star; star; star; maps [var 0] (var 2);
    maps [var 1] (var 2); maps [var 1] (var 2);
    cell To 0 (maps [var 1] (var 2)) (var 4) (var 5); star; maps [var 7] (var 1)].

(* Admission and the judgments that use a symbol share its declaration. *)
Local Definition source_change_directed_values := tabulate (fun _ =>
  let E := var 8 in let S_ := var 7 in let X := var 6 in let p := var 5 in
  let a := var 4 in let b := var 3 in let r := var 2 in let W := var 1 in let h := var 0 in
  let body := hd (var 0) (transport_source_comma_morphism Cart Before E X p S_ a b r W h) in
  Opaque source_change_parameters (source_change_directed_type E X p S_ a b r W h) body) 0.

Definition source_change_directed_declaration (_ : unit) :=
  Streams.hd source_change_directed_values.

Definition filler_body_type w :=
  let F := Def19FillerParameters.f 13 in
  let X := Def19FillerParameters.x 13 in let W := var 11 in let H := var 12 in
  let a := Def19FillerParameters.wa 13 in let b := Def19FillerParameters.wb 13 in
  let Hh := view (unary_arrow 0 W X a b) in
  let d := term (pre W (var 10) (Cel (view (unary_arrow 0 H X (var 9) (var 8))) (var 7))) in
  eq_snd (transport 1 F Hh d) (transport 1 F Hh (var 6)) w.

Local Definition compact_generic_value (_ : unit) :=
  let f := Def19FillerParameters.f 13 in let x := Def19FillerParameters.x 13 in
  compact_filler_comparison_in_context f x (var 12) (var 11) (var 10) (var 9) (var 8) (var 7)
    (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Definition declared_opaque_filler_values := tabulate (fun _ =>
  let '(w, c) := compact_generic_value tt in
  Opaque filler_context (filler_body_type w) c) 0.

Definition declared_opaque_filler (_ : unit) := Streams.hd declared_opaque_filler_values.

Definition opaque_filler_arguments :=
  let k := S Def19FillerClassifier.d_components in
  let AS := wk_sg k fullness_arrows in let BS := wk_sg k Def19RestrictedFullnessClassifier.fullness_fillers in
  let H := gen AS in let Q := gen BS in
  let '(g, square) := d_value_at k in
  [Q 4; Q 3; var 1; var 2; square; g; Q 2; var 3; H 2; H 1; Q 1; Q 0; H 0] ++ vs k 9.

Definition opaque_filler_admission (_ : unit) := check_kernel_definition [source_change_directed_declaration tt] (declared_opaque_filler tt).
Definition source_change_admission (_ : unit) := check_kernel_definition [] (source_change_directed_declaration tt).

Definition compact_filler_registry (_ : unit) :=
  [source_change_directed_declaration tt; declared_opaque_filler tt].
