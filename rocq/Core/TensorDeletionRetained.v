(* On the retained input, deletion commutes with applying its map to
   the output. The comparison retains the original deletion operation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.TensorLabelProjection
  Core.MultimapPostcomposeBridge.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.BinaryResidualMaps Core.TensorDeletionDiagonal Core.TensorResidualConstantComparison.
From CaTTExp Require Core.TensorResidualPlanar.
Import ListNotations.
Module Planar := TensorResidualPlanar.
Module Diagonal := TensorDeletionDiagonal.
Module Const := TensorResidualConstantComparison.
Module Ten := TensorLabelProjection.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation inputs := (ConeLists.lst (@multimap Empty_set)).

Module OperationPath.
Definition context keep_first :=
  let H := Planar.over keep_first (v 1) (v 2) (v 3) in
  ctx_of [star; star; star; star; ob 0 1; H; H; eqv H (v 5) (v 6)].
Definition type keep_first :=
  let op e := Planar.on_retained keep_first (v 0) (v 1) (v 2) (v 3) (v 4) e in
  eqv (Planar.over keep_first (v 0) (v 2) (v 3)) (op (v 5)) (op (v 6)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 8).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End OperationPath.

Definition tensor_deletion_retained_context : Ctx K := ctx_of [star; star; star; ob 0 1].
Section Side.
Variable keep_first : bool.
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition W := v 2.
Local Definition f := mp A B (v 3).
Local Definition L := inputs (BinaryResidualMaps.sides keep_first A W).
Local Definition U := binary_residual keep_first A A.
Local Definition U' := binary_residual keep_first B B.
Local Definition V := binary_residual keep_first A B.
Local Definition ev := binary_residual_evaluation keep_first A A.
Local Definition ev' := binary_residual_evaluation keep_first B B.
Local Definition middle := binary_residual_evaluation keep_first A B.
Local Definition c := subst_tm (Diagonal.c' keep_first) (subs [A; W]).
Local Definition c' := subst_tm (Diagonal.c' keep_first) (subs [B; W]).
Local Definition h := Const.h keep_first.
Local Definition h' := Const.h' keep_first.
Local Definition del X := if keep_first then Ten.deletion true X W else Ten.deletion false W X.
Local Definition new_del X := subst_tm (tensor_binary_deletion keep_first) (subs [X; W]).
Local Definition start := eqn L A (del A) (new_del A)
  (subst_tm (tensor_deletion_diagonal keep_first) (subs [A; W])).
Local Definition start_post := post_ cell start f.
Local Definition formal_post := eqn L B (rhs start_post) (Planar.post keep_first A W A B (new_del A) (tm f))
  (subst_tm tensor_multimap_postcompose_bridge
    (subs (BinaryResidualMaps.sides keep_first A W ++ [A; new_del A; B; tm f]))).
Local Definition post_ev := Planar.post keep_first A U A B ev (tm f).
Local Definition pre_ev := Planar.on_retained keep_first A B U' B (tm f) ev'.
Local Definition map_ev := evaluate_after keep_first A B U (tm h).
Local Definition map_ev' := evaluate_after keep_first A B U' (tm h').
Local Definition apply_to U c e := Planar.on_ignored keep_first A W U B c e.
Local Definition direct := eqn L B (rhs formal_post) (apply_to U c post_ev)
  (subst_tm (Planar.Post.proof keep_first) (subs [A; W; U; A; B; c; ev; tm f])).
Local Definition post_beta :=
  subst_tm (binary_residual_postcompose_beta keep_first) (subs [A; A; B; tm f]).
Local Definition post_calculation := eqn L B (apply_to U c map_ev) (rhs direct)
  (subst_tm (Planar.OperationPath.proof keep_first)
    (subs [A; W; U; B; c; map_ev; post_ev; post_beta])).
Local Definition post_constant := eqn L B (lhs post_calculation) (apply_to V (tm (cmp (mp W U c) h)) middle)
  (subst_tm (Planar.Compose.proof keep_first) (subs [A; W; U; V; B; c; tm h; middle])).
Local Definition constant_comparison :=
  subst_tm (tensor_residual_constant_comparison keep_first) (subs [A; B; W; tm f]).
Local Definition change_constant := eqn L B (rhs post_constant) (apply_to V (tm (cmp (mp W U' c') h')) middle)
  (subst_tm (Planar.IgnoredPath.proof keep_first)
    (subs [A; W; V; B; tm (cmp (mp W U c) h); tm (cmp (mp W U' c') h'); middle; constant_comparison])).
Local Definition pre_constant := eqn L B (apply_to U' c' map_ev') (rhs change_constant)
  (subst_tm (Planar.Compose.proof keep_first) (subs [A; W; U'; V; B; c'; tm h'; middle])).
Local Definition pre_beta :=
  subst_tm (binary_residual_precompose_beta keep_first) (subs [A; B; B; tm f]).
Local Definition pre_calculation := eqn L B (lhs pre_constant) (apply_to U' c' pre_ev)
  (subst_tm (Planar.OperationPath.proof keep_first)
    (subs [A; W; U'; B; c'; map_ev'; pre_ev; pre_beta])).
Local Definition swap := eqn L B (rhs pre_calculation)
  (Planar.on_retained keep_first A B W B (tm f) (new_del B))
  (subst_tm (Planar.Swap.proof keep_first) (subs [A; B; W; U'; B; tm f; c'; ev'])).
Local Definition finish :=
  let p := subst_tm (tensor_deletion_diagonal keep_first) (subs [B; W]) in
  eqn L B (Planar.on_retained keep_first A B W B (tm f) (del B)) (rhs swap)
    (subst_tm (OperationPath.proof keep_first) (subs [A; B; W; B; tm f; del B; new_del B; p])).
Definition tensor_deletion_retained := pf (path cell start_post [formal_post; direct; turn cell post_calculation;
  post_constant; change_constant; turn cell pre_constant; pre_calculation; swap; turn cell finish]).
Definition tensor_deletion_retained_type := eqv (hom L B) (lhs start_post) (lhs finish).
End Side.
Theorem tensor_deletion_retained_ok keep_first :
  ok_tm K bare_kernel tensor_deletion_retained_context (tensor_deletion_retained keep_first)
    (tensor_deletion_retained_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 85 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_deletion_retained_ok.
