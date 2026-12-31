(* Changing the last right-cone field preserves the first coordinate. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FibrationSubstitution JudgmentPresentations LiftCarrierFormation PasteSubstitution
  Presupposition RenamingSound ResultTypeFormation SourceSubstitution TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardCoordinateNaturality ChiRightCoordinate
  ChiRightConeTopChange ChiRightConeTyping EqualityMapCongruence LastLiftTopBody LastLiftTopChange RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Lemma right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u a ell W t z m k r :
  let R := Rsg variance side E X p T u a ell in
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma (lft R [r; k; m; z; t; W] 0) (mapT W (gen R 0))) ->
  derivable Sigma (j_tm Gamma (right_coordinate_beta variance side E X p T u a ell W t z m k r)
    (eqm W T (thenm W (gen R 0) T (lft R [r; k; m; z; t; W] 0) (gen R 1)) t)).
Proof.
  intros R registry T_type lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & fields).
  exact (right_coordinate_beta_typed variance side E X p T u a ell Sigma Gamma W t z m k r
    registry T_type signature fields).
Qed.

Section TopCoordinate.
Context (variance : sign) (side : side) (E X p T u a ell W t z m k : tm).
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition C := right_cone_comparison_type variance side E X p T u a ell W t z m k.
Local Definition args := [k; m; z; t; W].
Local Definition lift r := lft R (r :: args) 0.
Local Definition coordinate r := right_coordinate_beta variance side E X p T u a ell W t z m k r.
Local Definition body := last_lift_top_body R args.
Local Definition equation_body :=
  let w := wk 1 in right_coordinate_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (w W) (w t) (w z) (w m) (w k) (v 0).

Definition chi_right_top_coordinate_projection r r' h :=
  map_path_projection_naturality (gap_at side) W (gen R 0) T C (gen R 1) body t equation_body r r' h.
Definition chi_right_top_coordinate_projection_type r r' h :=
  map_path_projection_type W (gen R 0) T (gen R 1) (lift r) (lift r') t (coordinate r) (coordinate r')
    (last_lift_top_change true (gap_at side) R W C args r r' h).

Local Lemma equation_body_at r :
  equation_body[! [r]] = coordinate r.
Proof.
  unfold equation_body, coordinate. rewrite right_coordinate_beta_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_top_coordinate_projection_typed Sigma Gamma r r' h :
  definitions_ok Sigma -> signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_args Gamma args (skipn 1 (sg_ctx (entries R)))) ->
  derivable Sigma (j_ty Gamma C) -> derivable Sigma (j_tm Gamma r C) -> derivable Sigma (j_tm Gamma r' C) ->
  derivable Sigma (j_tm Gamma h (eqT C r r')) ->
  derivable Sigma (j_tm Gamma (chi_right_top_coordinate_projection r r' h) (chi_right_top_coordinate_projection_type r r' h)).
Proof.
  intros registry signed T_type tail C_type r_type r'_type h_type.
  pose proof (right_coordinate_typed variance side E X p T u a ell Sigma Gamma signed) as projection.
  set (D := sg_ctx (entries R)). set (top := hd star D).
  destruct (right_cone_carrier_shape variance side E X p T u a ell) as (shape & width).
  fold R in shape, width.
  assert (display : D = top :: skipn 1 D) by (unfold top, D, R; rewrite right_cone_context_shape; reflexivity).
  assert (top_type : top[^ args] = C).
  { unfold top, D, R, C, args. rewrite right_cone_context_shape. cbn [hd].
    rewrite right_cone_comparison_type_substitution.
    change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5 6 7.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  pose proof (last_lift_top_body_typed Sigma Gamma (firstn 5 (entries R)) 4 args (skipn 1 D) top r) as body_rule.
  cbv zeta in body_rule. rewrite shape, top_type in body_rule.
  destruct (body_rule registry (right_cone_operations variance side E X p T u a ell)
    signed width display tail C_type r_type) as (W_type & R_type & body_type).
  fold body in body_type.
  pose proof (term_context _ _ _ _ body_type) as frame.
  pose proof (weaken_typed_term_aligned Sigma Gamma [C] T star registry frame T_type) as T_frame.
  set (Rw := Rsg variance side (wk 1 E) (wk 1 X) (wk 1 p) (wk 1 T) (wk 1 u) (wk 1 a) (wk 1 ell)).
  assert (image : wk_sg 1 R = Rw).
  { unfold R, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (body_equation : derivable Sigma (j_tm (C :: Gamma) equation_body
    (eqm (wk 1 W) (wk 1 T) (thenm (wk 1 W) (wk 1 (gen R 0)) (wk 1 T) body (wk 1 (gen R 1))) (wk 1 t)))).
  { pose proof body_type as lifted.
    change (derivable Sigma (j_tm (C :: Gamma) (lft (wk_sg 1 R)
      [v 0; wk 1 k; wk 1 m; wk 1 z; wk 1 t; wk 1 W] 0) (mapT (wk 1 W) (gen (wk_sg 1 R) 0)))) in lifted.
    rewrite image in lifted.
    change (wk 1 (gen R 0)) with (gen (wk_sg 1 R) 0).
    change (wk 1 (gen R 1)) with (gen (wk_sg 1 R) 1).
    rewrite image. unfold equation_body, body, last_lift_top_body. rewrite image.
    eapply right_coordinate_beta_from_lift_typed; eassumption. }
  pose proof (substitute_bound_term Sigma Gamma C _ equation_body r registry r_type body_equation) as point_equation.
  unfold body in point_equation.
  rewrite subst_eqm, subst_thenm, !SourceSubstitution.subst_args_cancel_wk, last_lift_top_body_at, equation_body_at in point_equation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry point_equation)) as point_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ point_formed) as (_ & _ & t_type & _).
  assert (gap : side_holds (s_gap Eq (gap_at side) C)).
  { unfold C. rewrite ChiRightConeTopChange.right_cone_comparison_shape. apply ChiRightConeTopChange.comparison_gap. }
  assert (path_shape : equality_path_type true (gap_at side) C r r' = eqT C r r').
  { unfold C. rewrite ChiRightConeTopChange.right_cone_comparison_shape. apply ChiRightConeTopChange.comparison_path. }
  assert (h_path : derivable Sigma (j_tm Gamma h (equality_path_type true (gap_at side) C r r')))
    by now rewrite path_shape.
  pose proof (map_path_projection_naturality_typed (gap_at side) W (gen R 0) T C (gen R 1) body t equation_body r
    Sigma Gamma r' h registry C_type r_type r'_type gap h_path W_type R_type T_type projection t_type
    body_type body_equation) as comparison.
  unfold RelativeMapPathEquations.source, RelativeMapPathEquations.source_equation, body in comparison.
  rewrite !last_lift_top_body_at, !equation_body_at in comparison. exact comparison.
Qed.
End TopCoordinate.
