(* Points of a binary residual are the unary maps with the other slot
   removed. The cone unit recovers a point from its evaluation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.BinaryResidualMaps.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Local Definition A := v 0.
Local Definition T := v 1.
Local Definition unit := inputs [].

Section Label.
Variable keep_first : bool.
Local Definition signature := binary_residual_signature keep_first.
Local Definition S := binary_residual keep_first A T.
Local Definition ev := binary_residual_evaluation keep_first A T.
Local Definition at_point p :=
  ConeLists.after mm cell 0 [] (if keep_first then [A] else []) (if keep_first then [] else [A])
    S T p ev.
Definition binary_residual_point := ConeLists.at_ cl (ConeLists.cl_lift 2 0) signature (ids 3).
Definition binary_residual_point_value := ConeLists.at_ cl (ConeLists.cl_cell 2 0 0) signature (ids 3).
Definition binary_residual_point_type := hom unit S.
Definition binary_residual_point_value_type := eqv (hom A T) (at_point binary_residual_point) (v 2).
Definition binary_residual_recognition_context :=
  ctx_of [star; star; ob 0 1; binary_residual_point_type;
    eqv (hom A T) (at_point (v 3)) (v 2)].
Definition binary_residual_recognition_type :=
  eqv binary_residual_point_type (v 3) binary_residual_point.
Definition binary_residual_recognition :=
  former (cl (ConeLists.cl_unit 2 0)) (d_ctx signature [] (d_ty binary_residual_recognition_type d_nil))
    (sub_extend (ids 5) (refl_ cell binary_residual_point_type binary_residual_point)).
End Label.
Definition binary_residual_point_context : Ctx K := ctx_of [star; star; ob 0 1].
Theorem binary_residual_point_ok keep_first :
  (ok_tm K bare_kernel binary_residual_point_context
    (binary_residual_point keep_first) (binary_residual_point_type keep_first) *
   ok_tm K bare_kernel binary_residual_point_context
    (binary_residual_point_value keep_first) (binary_residual_point_value_type keep_first))%type.
Proof. destruct keep_first; split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem binary_residual_recognition_ok keep_first :
  ok_tm K bare_kernel (binary_residual_recognition_context keep_first)
    (binary_residual_recognition keep_first) (binary_residual_recognition_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions binary_residual_point_ok.
Print Assumptions binary_residual_recognition_ok.
