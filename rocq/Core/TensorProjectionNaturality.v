(* The ordinary tensor map commutes with both of its label projections. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.TensorLabelProjection
  Core.TensorMaps Core.PlanarMultimapComparisons.
From CaTTExp Require Import Core.TensorDeletionRetained Core.TensorDeletionIgnored Core.TensorMapRecursor.
From CaTTExp Require Core.TensorResidualPlanar.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Module Planar := TensorResidualPlanar.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Definition tensor_projection_naturality_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3].
Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition X' := v 2.
Local Definition Y' := v 3.
Local Definition f := v 4.
Local Definition g := v 5.
Local Definition T := binary_tensor X Y.
Local Definition T' := binary_tensor X' Y'.
Local Definition h := mp T T' (subst_tm tensor_map (subs [X; Y; X'; Y'; f; g])).
Local Definition L := ConeLists.lst (@multimap Empty_set) [X; Y].

Section Side.
Variable keep_first : bool.
Local Definition A := if keep_first then X else Y.
Local Definition B := if keep_first then X' else Y'.
Local Definition W := if keep_first then Y else X.
Local Definition W' := if keep_first then Y' else X'.
Local Definition retained := if keep_first then f else g.
Local Definition ignored := if keep_first then g else f.
Local Definition p := mp T A (binary_tensor_projection keep_first X Y).
Local Definition p' := mp T' B (binary_tensor_projection keep_first X' Y').
Local Definition a := mp A B retained.
Local Definition d := TensorLabelProjection.deletion keep_first X Y.
Local Definition d' := TensorLabelProjection.deletion keep_first X' Y'.
Local Definition middle := if keep_first then TensorLabelProjection.deletion true B W
                           else TensorLabelProjection.deletion false W B.
Local Definition after_retained e := Planar.on_retained keep_first A B W B retained e.
Local Definition after_ignored := Planar.on_ignored keep_first B W W' B ignored d'.
Local Definition start :=
  eqn L B (comp L A d B retained) (after_retained middle)
    (subst_tm (tensor_deletion_retained keep_first) (subs [A; B; W; retained])).
Local Definition ignored_cell :=
  eqn L B after_ignored middle
    (subst_tm (tensor_deletion_ignored keep_first) (subs [B; W; W'; ignored])).
Local Definition replace_ignored :=
  eqn L B (after_retained after_ignored) (rhs start)
    (subst_tm (TensorDeletionRetained.OperationPath.proof keep_first)
      (subs [A; B; W; B; retained; after_ignored; middle; pf ignored_cell])).
Local Definition in_both := PlanarMultimapComparisons.on_inputs X Y X' Y' B f g d'.
Local Definition interchange :=
  if keep_first then subst_tm (Planar.Swap.proof true) (subs [A; B; W; W'; B; retained; ignored; d'])
  else refl_ cell (hom L B) in_both.
Local Definition finish := eqn L B in_both (lhs replace_ignored) interchange.
Local Definition deletion_comparison := path cell start [turn cell replace_ignored; turn cell finish].
Local Definition restrict :=
  eqn T B (tm (cmp h p')) (tensor_rec X Y B in_both)
    (subst_tm tensor_recursor_restriction (subs [X; Y; X'; Y'; B; f; g; d'])).
Local Definition postcompose :=
  eqn T B (tm (cmp p a)) (tensor_rec X Y B (lhs deletion_comparison))
    (subst_tm tensor_rec_postcompose (subs [X; Y; A; d; B; retained])).
Local Definition compare_recursors :=
  eqn T B (rhs postcompose) (rhs restrict)
    (subst_tm tensor_recursor_comparison (subs [X; Y; B; lhs deletion_comparison; in_both; pf deletion_comparison])).
Definition tensor_projection_naturality := pf (path cell restrict [turn cell compare_recursors; turn cell postcompose]).
Definition tensor_projection_naturality_type := eqv (hom T B) (tm (cmp h p')) (tm (cmp p a)).
End Side.

Theorem tensor_projection_naturality_ok keep_first :
  ok_tm K bare_kernel tensor_projection_naturality_context
    (tensor_projection_naturality keep_first) (tensor_projection_naturality_type keep_first).
Proof.
  destruct keep_first; refine (snd (checks_sound K bare_kernel 100 _ _ _ _)); vm_compute; reflexivity.
Qed.
Print Assumptions tensor_projection_naturality_ok.
