(* Compare the one-parameter diagonal residual used in tensor projection
   with the two-parameter residual specialized to the same object. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.TensorLabelProjection.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.BinaryResidualMaps Core.BinaryResidualPoints.
From CaTTExp Require Core.ResidualPointNaturality.
Import ListNotations.
Module Ten := TensorLabelProjection.
Module RP := ResidualPointNaturality.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).

Section Coordinate.
Variable keep_first : bool.
Local Definition A := v 0.
Local Definition U := Ten.residual keep_first A.
Local Definition V := binary_residual keep_first A A.
Local Definition eval := Ten.evaluation keep_first A.
Local Definition eval' := binary_residual_evaluation keep_first A A.
Local Definition p := Ten.residual_point keep_first A.
Local Definition p' := subst_tm (binary_residual_point keep_first) (subs [A; A; unit_ star A]).
Definition tensor_residual_diagonal_map := binary_residual_lift keep_first A A U eval.
Definition tensor_residual_diagonal_evaluation :=
  binary_residual_lift_comparison keep_first A A U eval.
Local Definition eval_change :=
  evaluate_after keep_first A A U tensor_residual_diagonal_map.
Local Definition point :=
  RP.post_point U V p tensor_residual_diagonal_map.
Local Definition first := eqn A A (RP.apply_point keep_first A V A point eval')
  (RP.apply_point keep_first A U A p eval_change)
  (subst_tm (RP.Associate.proof keep_first)
    (subs [A; U; V; A; p; tensor_residual_diagonal_map; eval'])).
Local Definition second := eqn A A (rhs first) (RP.apply_point keep_first A U A p eval)
  (subst_tm (RP.Replace.proof keep_first)
    (subs [A; U; A; p; eval_change; eval; tensor_residual_diagonal_evaluation])).
Local Definition old_beta := ConeLists.at_ cl (ConeLists.cl_cell 1 0 0) (Ten.residual_signature keep_first)
  (subs [A; unit_ star A]).
Local Definition last := eqn A A (rhs second) (unit_ star A) old_beta.
Definition tensor_residual_diagonal_point :=
  subst_tm (binary_residual_recognition keep_first) (subs [A; A; unit_ star A; point;
    pf (path cell first [second; last])]).
Definition tensor_residual_diagonal_point_type := eqv (hom (inputs []) V) point p'.
End Coordinate.
Definition tensor_residual_diagonal_context : Ctx K := ctx_of [star].
Theorem tensor_residual_diagonal_evaluation_ok keep_first :
  let G := tensor_residual_diagonal_context in
  let e := tensor_residual_diagonal_map keep_first in
  (ok_tm K bare_kernel G e (hom (Ten.residual keep_first (v 0)) (binary_residual keep_first (v 0) (v 0))) *
   ok_tm K bare_kernel G (tensor_residual_diagonal_evaluation keep_first)
     (eqv (hom (inputs (BinaryResidualMaps.sides keep_first (v 0) (Ten.residual keep_first (v 0)))) (v 0))
       (evaluate_after keep_first (v 0) (v 0) (Ten.residual keep_first (v 0)) e)
       (Ten.evaluation keep_first (v 0))))%type.
Proof. destruct keep_first; split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem tensor_residual_diagonal_point_ok keep_first :
  ok_tm K bare_kernel tensor_residual_diagonal_context (tensor_residual_diagonal_point keep_first)
    (tensor_residual_diagonal_point_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_residual_diagonal_evaluation_ok.
Print Assumptions tensor_residual_diagonal_point_ok.
