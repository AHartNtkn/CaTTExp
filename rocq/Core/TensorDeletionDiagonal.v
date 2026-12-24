(* The deletion operation agrees with its expression using the
   two-parameter residual specialized on the diagonal. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.TensorLabelProjection.
From CaTTExp Require Import Core.BinaryResidualMaps Core.BinaryResidualPoints Core.TensorResidualDiagonal Core.TensorResidualConstantComparison.
From CaTTExp Require Core.TensorResidualPlanar Core.ResidualPointNaturality.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Module Ten := TensorLabelProjection.
Module Planar := TensorResidualPlanar.
Module Const := TensorResidualConstantComparison.
Module RP := ResidualPointNaturality.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Section Side.
Variable keep_first : bool.
Local Definition A := v 0.
Local Definition W := v 1.
Local Definition U := Ten.residual keep_first A.
Local Definition V := binary_residual keep_first A A.
Local Definition ev := Ten.evaluation keep_first A.
Local Definition ev' := binary_residual_evaluation keep_first A A.
Local Definition t := subst_tm (tensor_residual_diagonal_map keep_first) (subs [A]).
Local Definition t_beta := subst_tm (tensor_residual_diagonal_evaluation keep_first) (subs [A]).
Local Definition p := Ten.residual_point keep_first A.
Local Definition p' := subst_tm (binary_residual_point keep_first) (subs [A; A; unit_ star A]).
Local Definition c := Ten.constant_residual keep_first W A.
Local Definition c' := Const.constant W V p'.
Local Definition mapped := tm (cmp (mp W U c) (mp U V t)).
Local Definition mapped_point := RP.post_point U V p t.
Local Definition family_law :=
  eqn W V mapped (Const.constant W V mapped_point)
    (subst_tm Const.Postcomposition.proof (subs [W; U; V; p; t])).
Local Definition point_law := subst_tm (tensor_residual_diagonal_point keep_first) (subs [A]).
Local Definition family_change :=
  eqn W V (rhs family_law) c'
    (subst_tm Const.PointChange.proof (subs [W; V; mapped_point; p'; point_law])).
Local Definition middle_op := evaluate_after keep_first A A U t.
Local Definition apply_to U f op := Planar.on_ignored keep_first A W U A f op.
Local Definition L := ConeLists.lst (@multimap Empty_set) (BinaryResidualMaps.sides keep_first A W).
Local Definition first := eqn L A (apply_to U c middle_op) (apply_to U c ev)
  (subst_tm (Planar.OperationPath.proof keep_first) (subs [A; W; U; A; c; middle_op; ev; t_beta])).
Local Definition second := eqn L A (lhs first) (apply_to V mapped ev')
  (subst_tm (Planar.Compose.proof keep_first) (subs [A; W; U; V; A; c; t; ev'])).
Local Definition third := eqn L A (rhs second) (apply_to V c' ev')
  (subst_tm (Planar.IgnoredPath.proof keep_first)
    (subs [A; W; V; A; mapped; c'; ev'; pf (thn cell family_law family_change)])).
Definition tensor_binary_deletion := apply_to V c' ev'.
Definition tensor_deletion_diagonal := pf (path cell (turn cell first) [second; third]).
Definition tensor_deletion_diagonal_type := eqv (hom L A)
  (if keep_first then Ten.deletion true A W else Ten.deletion false W A) tensor_binary_deletion.
End Side.
Definition tensor_deletion_diagonal_context : Ctx K := ctx_of [star; star].
Theorem tensor_deletion_diagonal_ok keep_first :
  ok_tm K bare_kernel tensor_deletion_diagonal_context (tensor_deletion_diagonal keep_first)
    (tensor_deletion_diagonal_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 85 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_deletion_diagonal_ok.
