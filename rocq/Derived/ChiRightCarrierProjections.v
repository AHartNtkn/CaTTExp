From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiForwardNaturality.
From CaTTExp.Derived Require ChiRightConeLiftEquality.
From CaTTExp.Derived Require ChiRightConeTopChange.
From CaTTExp.Derived Require ChiRightFrameSupport.
From CaTTExp.Derived Require ChiRightKNormalization.
From Stdlib Require List.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require FibrationSubstitution.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require LiftCarrierFormation.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RenamingSound.
From CaTTExp.Facts Require SourceSubstitution.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Derived Require ChiRightCoordinate.
From CaTTExp.Derived Require ChiRightConeTyping.
From CaTTExp.Derived Require EqualityMapCongruence.
From CaTTExp.Derived Require LastLiftTopChange.
From CaTTExp.Derived Require RelativeMapPathEquations.
From CaTTExp.Facts Require CompleteSubstitution.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TypedRenaming.
From CaTTExp.Derived Require RelativeMapPathPasting.

From CaTTExp.Derived Require Import ChiRightCarrierCoordinateSelector ChiRightRestrictionTotalCoordinate.
Import ChiRightCarrierCoordinateSelector.

Module ChiRightConeCarrierComparison.
(* Assemble the three entry comparisons into equality of right-cone lifts. *)
Import Judgments.
Import ContractionReflexivityTyping ResidualFormation ResultTypeFormation.
Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality ChiRightConeTopChange ChiRightFrameSupport ChiRightKNormalization.
Import ListNotations.

Section Compare.
Context (variance : sign) (side : side) (E X p T u u' a W t z m k r m' k' r' mp kp rp : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' a W t z m' k').
Local Definition r_rebased := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp.
Local Definition lift0 := lft R [r; k; m; z; t; W] 0.
Local Definition lift1 := lft R [r_rebased; k'; m'; z; t; W] 0.
Local Definition lift2 := lft R [r'; k'; m'; z; t; W] 0.
Local Definition change_arrows := right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition change_last := LastLiftTopChange.last_lift_top_change true (gap_at side) R W C
  [k'; m'; z; t; W] r_rebased r' rp.
Definition right_cone_carrier_comparison :=
  ChiRightKNormalization.pair_map_comparison W (gen R 0) lift0 lift1 lift2 change_arrows change_last.

Lemma right_cone_carrier_parts_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma W star) /\ derivable Sigma (j_tm Gamma t (mapT W T)) /\
  derivable Sigma (j_tm Gamma (gen R 0) star) /\ signature_over Sigma Gamma Last (entries R) /\
  derivable Sigma (j_args Gamma [k'; m'; z; t; W] (skipn 1 (sg_ctx (entries R)))) /\
  derivable Sigma (j_ty Gamma C) /\ derivable Sigma (j_tm Gamma r_rebased C) /\ derivable Sigma (j_tm Gamma r' C) /\
  derivable Sigma (j_sub Gamma [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E]
    (ChiRightConeLiftEquality.change_context variance side)) /\
  derivable Sigma (j_tm Gamma lift0 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma lift1 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma lift2 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma change_arrows (eqm W (gen R 0) lift0 lift1)) /\
  derivable Sigma (j_tm Gamma change_last (eqm W (gen R 0) lift1 lift2)).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (W_type & t_type & z_type & m_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m' target) as (_ & _ & _ & m'_type).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    registry E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type) as arrows.
  pose proof (right_cone_rebase_arguments_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type) as input.
  change (derivable Sigma (j_tm Gamma change_arrows (eqm W (gen R 0) lift0 lift1))) in arrows.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rp_type)) as last_equality.
  rewrite ChiRightConeTopChange.right_cone_comparison_shape in last_equality.
  destruct (right_comparison_fields Sigma Gamma variance side _ _ _ _ _ _ _ _ last_equality)
    as (C_type & rebased_type & r'_type).
  rewrite <- ChiRightConeTopChange.right_cone_comparison_shape in C_type, rebased_type, r'_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' a registry
    E_type X_type p_type T_type u_type u'_type a_type) as (signed & _).
  pose proof (ChiRightConeTyping.right_cone_tail_args Sigma Gamma variance side E X p T u u' a W t z m' k'
    target k'_type) as tail.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p T u u' a W t z m' k' r_rebased r' rp
    registry signed tail C_type rebased_type r'_type rp_type) as last.
  change (derivable Sigma (j_tm Gamma change_last (eqm W (gen R 0) lift1 lift2))) in last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrows)) as left_equality.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last)) as right_equality.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_equality) as (map_formed & lift0_type & lift1_type & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ right_equality) as (_ & _ & lift2_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0)) map_formed) as (_ & R_type & _).
  repeat (first [assumption | split]).
Qed.

Theorem right_cone_carrier_comparison_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma right_cone_carrier_comparison (eqm W (gen R 0) lift0 lift2)).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (right_cone_carrier_parts_typed Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type)
    as (W_type & _ & R_type & _ & _ & _ & _ & _ & _ & lift0_type & lift1_type & lift2_type & arrows & last).
  exact (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W (gen R 0) lift0 lift1 lift2
    change_arrows change_last W_type R_type lift0_type lift1_type lift2_type arrows last).
Qed.
End Compare.
End ChiRightConeCarrierComparison.

Module ChiRightTopCoordinateProjection.
(* Changing the last right-cone field preserves the first coordinate. *)
Import List.
Import Judgments.
Import ConeSubstitution ContractionReflexivityTyping FibrationSubstitution JudgmentPresentations LiftCarrierFormation PasteSubstitution Presupposition RenamingSound ResultTypeFormation SourceSubstitution TermFormation.
Import ChiConeStructures ChiRightCoordinate ChiRightConeTopChange ChiRightConeTyping EqualityMapCongruence LastLiftTopChange RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Lemma selected_beta_from_lift_typed Sigma Gamma variance side first E X p T u a ell W t z m k r :
  let R := Rsg variance side E X p T u a ell in
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma (coordinate_type first T E) star) ->
  derivable Sigma (j_tm Gamma (lft R [r; k; m; z; t; W] 0) (mapT W (gen R 0))) ->
  derivable Sigma (j_tm Gamma (selected_beta first variance side E X p T u a ell W t z m k r)
    (eqm W (coordinate_type first T E) (thenm W (gen R 0) (coordinate_type first T E) (lft R [r; k; m; z; t; W] 0) (gen R (coordinate_index first))) (coordinate_value first t z))).
Proof.
  intros R registry T_type lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & fields).
  destruct first.
  - exact (right_coordinate_beta_typed variance side E X p T u a ell Sigma Gamma W t z m k r registry T_type signature fields).
  - exact (right_total_beta_typed variance side E X p T u a ell Sigma Gamma W t z m k r registry T_type signature fields).
Qed.

Section TopCoordinate.
Context (variance : sign) (side : side) (first : bool) (E X p T u a ell W t z m k : tm).
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition C := right_cone_comparison_type variance side E X p T u a ell W t z m k.
Local Definition args := [k; m; z; t; W].
Local Definition lift r := lft R (r :: args) 0.
Local Definition coordinate r := selected_beta first variance side E X p T u a ell W t z m k r.
Local Definition body := last_lift_top_body R args.
Local Definition equation_body :=
  let w := wk 1 in selected_beta first variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (w W) (w t) (w z) (w m) (w k) (v 0).

Definition chi_right_top_coordinate_projection r r' h :=
  map_path_projection_naturality (gap_at side) W (gen R 0) (coordinate_type first T E) C (gen R (coordinate_index first)) body (coordinate_value first t z) equation_body r r' h.
Definition chi_right_top_coordinate_projection_type r r' h :=
  map_path_projection_type W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) (lift r) (lift r') (coordinate_value first t z) (coordinate r) (coordinate r')
    (last_lift_top_change true (gap_at side) R W C args r r' h).

Local Lemma equation_body_at r :
  equation_body[! [r]] = coordinate r.
Proof.
  unfold equation_body, coordinate. rewrite selected_beta_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_top_coordinate_projection_typed Sigma Gamma r r' h :
  definitions_ok Sigma -> signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_tm Gamma (coordinate_type first T E) star) ->
  derivable Sigma (j_args Gamma args (skipn 1 (sg_ctx (entries R)))) ->
  derivable Sigma (j_ty Gamma C) -> derivable Sigma (j_tm Gamma r C) -> derivable Sigma (j_tm Gamma r' C) ->
  derivable Sigma (j_tm Gamma h (eqT C r r')) ->
  derivable Sigma (j_tm Gamma (chi_right_top_coordinate_projection r r' h) (chi_right_top_coordinate_projection_type r r' h)).
Proof.
  intros registry signed T_type tail C_type r_type r'_type h_type.
  pose proof (selected_projection_typed first variance side E X p T u a ell Sigma Gamma signed) as projection.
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
  pose proof (weaken_typed_term_aligned Sigma Gamma [C] (coordinate_type first T E) star registry frame T_type) as T_frame.
  set (Rw := Rsg variance side (wk 1 E) (wk 1 X) (wk 1 p) (wk 1 T) (wk 1 u) (wk 1 a) (wk 1 ell)).
  assert (image : wk_sg 1 R = Rw).
  { unfold R, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (body_equation : derivable Sigma (j_tm (C :: Gamma) equation_body
    (eqm (wk 1 W) (wk 1 (coordinate_type first T E)) (thenm (wk 1 W) (wk 1 (gen R 0)) (wk 1 (coordinate_type first T E)) body (wk 1 (gen R (coordinate_index first)))) (wk 1 (coordinate_value first t z))))).
  { pose proof body_type as lifted.
    change (derivable Sigma (j_tm (C :: Gamma) (lft (wk_sg 1 R)
      [v 0; wk 1 k; wk 1 m; wk 1 z; wk 1 t; wk 1 W] 0) (mapT (wk 1 W) (gen (wk_sg 1 R) 0)))) in lifted.
    rewrite image in lifted.
    change (wk 1 (gen R 0)) with (gen (wk_sg 1 R) 0).
    change (wk 1 (gen R (coordinate_index first))) with (gen (wk_sg 1 R) (coordinate_index first)).
    rewrite image. unfold equation_body, body, last_lift_top_body. rewrite image.
    change (derivable Sigma (j_tm (C :: Gamma) (wk 1 (coordinate_type first T E)) star)) in T_frame.
    unfold coordinate_value; rewrite (wk_coordinate 1 first T E) in T_frame |- *; rewrite (wk_coordinate 1 first t z); eapply selected_beta_from_lift_typed; eassumption. }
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
  pose proof (map_path_projection_naturality_typed (gap_at side) W (gen R 0) (coordinate_type first T E) C (gen R (coordinate_index first)) body (coordinate_value first t z) equation_body r
    Sigma Gamma r' h registry C_type r_type r'_type gap h_path W_type R_type T_type projection t_type
    body_type body_equation) as comparison.
  unfold RelativeMapPathEquations.source, RelativeMapPathEquations.source_equation, body in comparison.
  rewrite !last_lift_top_body_at, !equation_body_at in comparison. exact comparison.
Qed.
End TopCoordinate.
End ChiRightTopCoordinateProjection.

Module ChiRightCarrierCoordinateProjection.
(* Project the directed-field transports and the complete right-cone carrier path. *)
Import Judgments.
Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping JudgmentPresentations FibrationSubstitution PasteSubstitution Presupposition RunSound RenamingSound ResidualFormation ResultTypeFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality ChiRightConeTopChange ChiRightCoordinate ChiRightFrameSupport EqualityMapCongruence RelativeMapPathEquations RelativeMapPathPasting.
Import ChiRightConeCarrierComparison ChiRightTopCoordinateProjection.
Import ListNotations.
Local Abbreviation v := var.

Section FrameCoordinates.
Context (variance : sign) (side : side) (first : bool) (E X p T u u' a W t z : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition R_frame :=
  let w := wk 2 in Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a).
Local Definition frame_lift r k m :=
  let w := wk 2 in lft R_frame [r; k; m; w z; w t; w W] 0.
Local Definition frame_beta r k m :=
  let w := wk 2 in selected_beta first variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) m k r.

Local Lemma signature_at_coordinate_frame : wk_sg 2 R = R_frame.
Proof.
  unfold R_frame. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
  now rewrite <- !SourceSubstitution.wk_as_sub.
Qed.

Local Lemma rebase_motive_coordinate_typed Sigma Gamma D s r k m :
  definitions_ok Sigma -> length D = 2 ->
  derivable Sigma (j_tm Gamma (coordinate_type first T E) star) ->
  derivable Sigma (j_ty (D ++ Gamma) (eqm (wk 2 W) (gen R_frame 0) s (frame_lift r k m))) ->
  derivable Sigma (j_tm (D ++ Gamma) (frame_lift r k m) (mapT (wk 2 W) (wk 2 (gen R 0)))) /\
  derivable Sigma (j_tm (D ++ Gamma) (frame_beta r k m)
    (eqm (wk 2 W) (wk 2 (coordinate_type first T E)) (thenm (wk 2 W) (wk 2 (gen R 0)) (wk 2 (coordinate_type first T E)) (frame_lift r k m) (wk 2 (gen R (coordinate_index first)))) (wk 2 (coordinate_value first t z)))).
Proof.
  intros registry size T_type formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & _ & target & _).
  pose proof (weaken_typed_term_aligned Sigma Gamma D (coordinate_type first T E) star registry (type_context _ _ _ formed) T_type) as T_frame.
  rewrite size, wk_coordinate in T_frame.
  pose proof (selected_beta_from_lift_typed Sigma (D ++ Gamma) variance side first
    (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 u) (wk 2 u') (wk 2 a)
    (wk 2 W) (wk 2 t) (wk 2 z) m k r registry T_frame target) as equation.
  change (wk 2 (gen R 0)) with (gen (wk_sg 2 R) 0).
  change (wk 2 (gen R (coordinate_index first))) with (gen (wk_sg 2 R) (coordinate_index first)).
  unfold coordinate_value; rewrite signature_at_coordinate_frame, (wk_coordinate 2 first T E), (wk_coordinate 2 first t z). now split.
Qed.

Local Lemma frame_lift_instance r k m q y :
  (frame_lift r k m)[! [q; y]] =
  lft R [r[! [q; y]]; k[! [q; y]]; m[! [q; y]]; z; t; W] 0.
Proof.
  unfold frame_lift, R_frame. cbv zeta.
  cbn [sub tr_tm]. fold sub sub_sg. rewrite rsg_substitution. cbn [sub_args map].
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma frame_beta_instance r k m q y :
  (frame_beta r k m)[! [q; y]] =
  selected_beta first variance side E X p T u u' a W t z (m[! [q; y]]) (k[! [q; y]]) (r[! [q; y]]).
Proof.
  unfold frame_beta. rewrite selected_beta_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.
End FrameCoordinates.

Section Templates.
Context (variance : sign) (side : side) (first : bool).
Local Abbreviation Γ := (ChiRightConeLiftEquality.change_context variance side).
Local Abbreviation E := (v 16).
Local Abbreviation X := (v 15).
Local Abbreviation p := (v 14).
Local Abbreviation T := (v 13).
Local Abbreviation u := (v 12).
Local Abbreviation u' := (v 11).
Local Abbreviation a := (v 10).
Local Abbreviation W := (v 9).
Local Abbreviation t := (v 8).
Local Abbreviation z := (v 7).
Local Abbreviation m := (v 6).
Local Abbreviation k := (v 5).
Local Abbreviation r := (v 4).
Local Abbreviation m' := (v 3).
Local Abbreviation mp := (v 2).
Local Abbreviation k' := (v 1).
Local Abbreviation kp := (v 0).
Local Abbreviation M := (arrv variance side W E (thenm W T E t u) z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition source_coordinate :=
  selected_beta first variance side E X p T u u' a W t z m k r.
Local Definition source_lift := lft R [r; k; m; z; t; W] 0.
Local Abbreviation weakened_source := (frame_lift variance side E X p T u u' a W t z
  (wk 2 r) (wk 2 k) (wk 2 m)).
Local Lemma frame_carrier : wk 2 (gen R 0) = gen (R_frame variance side E X p T u u' a) 0.
Proof.
  change (gen (wk_sg 2 R) 0 = gen (R_frame variance side E X p T u u' a) 0).
  now rewrite signature_at_coordinate_frame.
Qed.
Local Lemma frame_source : wk 2 source_lift = weakened_source.
Proof.
  change (lft (wk_sg 2 R) [wk 2 r; wk 2 k; wk 2 m; wk 2 z; wk 2 t; wk 2 W] 0 = weakened_source).
  now rewrite signature_at_coordinate_frame.
Qed.
Local Definition k_rebased :=
  let w := wk 2 in right_cone_rebase variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) (w m) (w m) (w k) (v 1) (w r) (w (reflT M m)) (v 0).
Local Abbreviation k_target := (frame_lift variance side E X p T u u' a W t z k_rebased (v 1) (wk 2 m)).
Local Abbreviation k_beta := (frame_beta variance side first E X p T u u' a W t z k_rebased (v 1) (wk 2 m)).
Local Definition reflexive_rebase := ChiRightConeLiftEquality.rebase_at_refl variance side E X p T u u' a W t z m k r.
Local Definition reflexive_projection :=
  chi_right_top_coordinate_projection variance side first E X p T u u' a W t z m k r reflexive_rebase
    (ChiRightConeLiftEquality.rebase_unit variance side E X p T u u' a W t z m k r).
Local Definition k_projection :=
  equality_contraction_projection (gap_at side) W (gen R 0) (coordinate_type first T E) K (gen R (coordinate_index first)) source_lift (coordinate_value first t z) source_coordinate
    k k_target k_beta (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r) reflexive_projection k' kp.

Local Lemma coordinate_template_inputs :
  derivable [] (j_tm Γ W star) /\ derivable [] (j_tm Γ (gen R 0) star) /\ derivable [] (j_tm Γ (coordinate_type first T E) star) /\
  derivable [] (j_tm Γ (gen R (coordinate_index first)) (mapT (gen R 0) (coordinate_type first T E))) /\ derivable [] (j_tm Γ (coordinate_value first t z) (mapT W (coordinate_type first T E))) /\
  derivable [] (j_tm Γ source_lift (mapT W (gen R 0))) /\
  derivable [] (j_tm Γ source_coordinate (eqm W (coordinate_type first T E) (thenm W (gen R 0) (coordinate_type first T E) source_lift (gen R (coordinate_index first))) (coordinate_value first t z))).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (ChiRightConeLiftEquality.change_context_typed variance side) as ctx.
  assert (T_type : derivable [] (j_tm Γ (coordinate_type first T E) star))
    by (destruct first; [exact (variable_derivable [] Γ 13 star ctx eq_refl)|exact (variable_derivable [] Γ 16 star ctx eq_refl)]).
  pose proof (selected_projection_typed first variance side E X p T u u' a [] Γ (ChiRightConeLiftEquality.signature_typed variance side)) as p_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (ChiRightConeLiftEquality.refl_lift_checked variance side))) as equality.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ equality) as (map_formed & lift_type & _ & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_type & W_types).
  assert (t_type : derivable [] (j_tm Γ (coordinate_value first t z) (mapT W (coordinate_type first T E))))
    by (destruct first; [exact (variable_derivable [] Γ 8 (mapT (v 0) (v 4)) ctx eq_refl)|exact (variable_derivable [] Γ 7 (mapT (v 1) (v 8)) ctx eq_refl)]).
  exact (conj (Forall_inv W_types) (conj R_type (conj T_type (conj p_type (conj t_type
    (conj lift_type (selected_beta_from_lift_typed [] Γ variance side first E X p T u u' a W t z m k r
    registry T_type lift_type))))))).
Qed.

Local Lemma k_target_instance q y :
  k_target[! [q; y]] = lft R [right_cone_rebase variance side E X p T u u' a W t z m m k y r (reflT M m) q; y; m; z; t; W] 0.
Proof.
  rewrite frame_lift_instance. unfold k_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma k_beta_instance q y :
  k_beta[! [q; y]] = selected_beta first variance side E X p T u u' a W t z m y
    (right_cone_rebase variance side E X p T u u' a W t z m m k y r (reflT M m) q).
Proof.
  rewrite frame_beta_instance. unfold k_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma k_projection_typed :
  let r_k := right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp in
  derivable [] (j_tm Γ k_projection (map_path_projection_type W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) source_lift
    (lft R [r_k; k'; m; z; t; W] 0) (coordinate_value first t z) source_coordinate
    (selected_beta first variance side E X p T u u' a W t z m k' r_k)
    (ChiRightConeLiftEquality.k_change variance side E X p T u u' a W t z m k r k' kp))).
Proof.
  cbv zeta. assert (registry : definitions_ok []) by constructor.
  destruct coordinate_template_inputs as (W_type & R_type & T_type & q_type & t_type & f_type & eta_type).
  destruct (ChiRightConeLiftEquality.path_inputs variance side) as (_ & _ & K_type & k_type & _ & k'_type & _ & kp_type).
  assert (gap : side_holds (s_gap Eq (gap_at side) K)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (k_point : equality_path_point (gap_at side) K k = [reflT K k; k])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) K k).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (ChiRightConeLiftEquality.k_frame_typed variance side) as formed.
  change (derivable [] (j_ty (D ++ Γ) (eqm (wk 2 W)
    (gen (R_frame variance side E X p T u u' a) 0) weakened_source k_target))) in formed.
  destruct (rebase_motive_coordinate_typed variance side first E X p T u u' a W t z [] Γ D
    weakened_source k_rebased (v 1) (wk 2 m) registry size T_type formed) as (F_type & beta_type).
  assert (kp_path : derivable [] (j_tm Γ kp (equality_path_type true (gap_at side) K k k')))
    by (unfold right_cone_base_type; now rewrite right_arrow_eq_path).
  clear formed.
  pose proof (ChiRightConeLiftEquality.refl_lift_checked variance side) as center_type.
  change (derivable [] (j_tm Γ (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)
    (eqm W (gen R 0) source_lift (lft R [reflexive_rebase; k; m; z; t; W] 0)))) in center_type.
  assert (comparison : derivable [] (j_tm Γ reflexive_projection (map_path_projection_type
    W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) source_lift (lft R [reflexive_rebase; k; m; z; t; W] 0) (coordinate_value first t z) source_coordinate
    (selected_beta first variance side E X p T u u' a W t z m k reflexive_rebase)
    (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)))).
  { destruct (ChiRightConeLiftEquality.refl_lift_inputs variance side) as (tail & C_type & r_type & rebased_type & unit).
    exact (chi_right_top_coordinate_projection_typed variance side first E X p T u u' a W t z m k
      [] Γ r reflexive_rebase _ registry (ChiRightConeLiftEquality.signature_typed variance side) T_type tail C_type r_type rebased_type unit). }
  pose proof (equality_contraction_projection_typed (gap_at side) W (gen R 0) (coordinate_type first T E) K (gen R (coordinate_index first)) source_lift (coordinate_value first t z) source_coordinate
    k k_target k_beta (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)
    [] Γ reflexive_projection k' kp registry K_type k_type k'_type gap kp_path W_type R_type T_type q_type f_type t_type
    eta_type F_type beta_type) as projected.
  unfold RelativeMapPathEquations.F_point, RelativeMapPathEquations.theta_point, RelativeMapPathEquations.point in projected.
  rewrite k_point, k_target_instance, k_beta_instance in projected.
  specialize (projected center_type comparison).
  rewrite k_target_instance, k_beta_instance in projected.
  unfold RelativeMapPathEquations.action, RelativeMapPathEquations.action_motive in projected.
  rewrite frame_carrier, frame_source in projected.
  exact projected.
Qed.


Local Definition m_rebased :=
  let w := wk 2 in right_cone_rebase variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) (w m) (v 1) (w k) (w k') (w r) (v 0) (w kp).
Local Abbreviation m_target := (frame_lift variance side E X p T u u' a W t z m_rebased (wk 2 k') (v 1)).
Local Abbreviation m_beta := (frame_beta variance side first E X p T u u' a W t z m_rebased (wk 2 k') (v 1)).
Local Definition m_center := ChiRightConeLiftEquality.k_change variance side E X p T u u' a W t z m k r k' kp.
Local Definition rebase_projection_template :=
  equality_contraction_projection (gap_at side) W (gen R 0) (coordinate_type first T E) M (gen R (coordinate_index first)) source_lift (coordinate_value first t z) source_coordinate
    m m_target m_beta m_center k_projection m' mp.

Local Lemma m_target_instance q y :
  m_target[! [q; y]] = lft R [right_cone_rebase variance side E X p T u u' a W t z m y k k' r q kp; k'; y; z; t; W] 0.
Proof.
  rewrite frame_lift_instance. unfold m_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma m_beta_instance q y :
  m_beta[! [q; y]] = selected_beta first variance side E X p T u u' a W t z y k'
    (right_cone_rebase variance side E X p T u u' a W t z m y k k' r q kp).
Proof.
  rewrite frame_beta_instance. unfold m_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma rebase_projection_template_typed :
  let r_m := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp in
  derivable [] (j_tm Γ rebase_projection_template (map_path_projection_type W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) source_lift
    (lft R [r_m; k'; m'; z; t; W] 0) (coordinate_value first t z) source_coordinate
    (selected_beta first variance side E X p T u u' a W t z m' k' r_m)
    (right_cone_lift_rebase variance side E X p T u u' a W t z m k r m' k' mp kp))).
Proof.
  cbv zeta. assert (registry : definitions_ok []) by constructor.
  destruct coordinate_template_inputs as (W_type & R_type & T_type & q_type & t_type & f_type & eta_type).
  destruct (ChiRightConeLiftEquality.path_inputs variance side) as (M_type & m_type & _ & _ & m'_type & _ & mp_type & _).
  assert (gap : side_holds (s_gap Eq (gap_at side) M)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (m_point : equality_path_point (gap_at side) M m = [reflT M m; m])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) M m).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (ChiRightConeLiftEquality.m_frame_typed variance side) as formed.
  change (derivable [] (j_ty (D ++ Γ) (eqm (wk 2 W)
    (gen (R_frame variance side E X p T u u' a) 0) weakened_source m_target))) in formed.
  destruct (rebase_motive_coordinate_typed variance side first E X p T u u' a W t z [] Γ D
    weakened_source m_rebased (wk 2 k') (v 1) registry size T_type formed) as (F_type & beta_type).
  assert (mp_path : derivable [] (j_tm Γ mp (equality_path_type true (gap_at side) M m m')))
    by now rewrite right_arrow_eq_path.
  pose proof k_projection_typed as comparison.
  cbv zeta in comparison.
  assert (center_type : derivable [] (j_tm Γ m_center (eqm W (gen R 0) source_lift
    (lft R [right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp; k'; m; z; t; W] 0)))).
  { (* Recover the inner contraction from the checked outer equation. *)
    pose proof (ChiRightConeLiftEquality.lift_rebase_template variance side) as lift.
    apply term_derivation_iff in lift as (ps & row & premises).
    destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (contracted & computed & inputs).
    destruct (Logic.proj1 inputs premises) as (_ & data).
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail data))) as at_point.
    pose proof (equality_path_contraction [] Γ true (gap_at side) M m M_type m_type gap) as contraction.
    apply telescope_contracts_iff in contraction as (K0 & computation & _ & point_at & _).
    change (contracts_to Γ (ePt true (gap_at side) M m) = Some contracted) in computed.
    rewrite computed in computation. injection computation as <-.
    rewrite <- point_at, m_point in at_point. unfold ChiRightConeLiftEquality.m_change_motive in at_point.
    rewrite ChiRightConeLiftEquality.lifted_rebase_motive_instance in at_point.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [reflT M m; m]) in at_point. }
  pose proof (equality_contraction_projection_typed (gap_at side) W (gen R 0) (coordinate_type first T E) M (gen R (coordinate_index first)) source_lift (coordinate_value first t z) source_coordinate
    m m_target m_beta m_center [] Γ k_projection m' mp registry M_type m_type m'_type gap mp_path W_type R_type T_type
    q_type f_type t_type eta_type F_type beta_type) as projected.
  unfold RelativeMapPathEquations.F_point, RelativeMapPathEquations.theta_point, RelativeMapPathEquations.point in projected.
  rewrite m_point, m_target_instance, m_beta_instance in projected.
  specialize (projected center_type comparison).
  rewrite m_target_instance, m_beta_instance in projected.
  unfold RelativeMapPathEquations.action, RelativeMapPathEquations.action_motive in projected.
  rewrite frame_carrier, frame_source in projected.
  exact projected.
Qed.

End Templates.

Definition right_cone_rebase_projection variance side first E X p T u u' a W t z m k r m' k' mp kp :=
  (rebase_projection_template variance side first)[! [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E]].

Theorem right_cone_rebase_projection_typed Sigma Gamma variance side first E X p T u u' a W t z m k r m' k' mp kp :
  let R := Rsg variance side E X p T u u' a in
  let r' := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp in
  let args := [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E] in
  definitions_ok Sigma -> derivable Sigma (j_sub Gamma args (ChiRightConeLiftEquality.change_context variance side)) ->
  derivable Sigma (j_tm Gamma (right_cone_rebase_projection variance side first E X p T u u' a W t z m k r m' k' mp kp)
    (map_path_projection_type W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) (lft R [r; k; m; z; t; W] 0)
      (lft R [r'; k'; m'; z; t; W] 0) (coordinate_value first t z)
      (selected_beta first variance side E X p T u u' a W t z m k r)
      (selected_beta first variance side E X p T u u' a W t z m' k' r')
      (right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp))).
Proof.
  intros R r' args registry input.
  pose proof (derivable_registry_extension [] Sigma _ (rebase_projection_template_typed variance side first)) as template.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as specialized.
  rewrite RelativeMapPathEquations.map_path_projection_type_substitution in specialized.
  unfold source_lift, source_coordinate in specialized.
  change ((gen (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)) 0)[! args])
    with (gen (sub_sg (at_ args) (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10))) 0) in specialized.
  change ((gen (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)) (coordinate_index first))[! args])
    with (gen (sub_sg (at_ args) (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10))) (coordinate_index first)) in specialized.
  unfold coordinate_type, coordinate_value in specialized |- *; destruct first;
  rewrite !rsg_substitution, !selected_beta_substitution, !ChiRightConeLiftEquality.right_cone_rebase_substitution in specialized.
  all: assert (unpack : forall P inputs, (lft P inputs 0)[! args] = lft (sub_sg (at_ args) P) (sub_args (at_ args) inputs) 0)
    by reflexivity.
  all: rewrite !unpack, !rsg_substitution in specialized; cbn [sub_args map] in specialized.
  all: rewrite !ChiRightConeLiftEquality.right_cone_rebase_substitution in specialized.
  all: exact specialized.
Qed.

Section Compare.
Context (variance : sign) (side : side) (first : bool) (E X p T u u' a W t z m k r m' k' r' mp kp rp : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' a W t z m' k').
Local Definition r_rebased := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp.
Local Definition lift0 := lft R [r; k; m; z; t; W] 0.
Local Definition lift1 := lft R [r_rebased; k'; m'; z; t; W] 0.
Local Definition lift2 := lft R [r'; k'; m'; z; t; W] 0.
Local Definition change_arrows := right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition change_last := LastLiftTopChange.last_lift_top_change true (gap_at side) R W C
  [k'; m'; z; t; W] r_rebased r' rp.
Local Definition coordinate m k r := selected_beta first variance side E X p T u u' a W t z m k r.
Local Definition rebase_projection := right_cone_rebase_projection variance side first E X p T u u' a W t z m k r m' k' mp kp.
Local Definition last_projection := chi_right_top_coordinate_projection variance side first E X p T u u' a W t z m' k' r_rebased r' rp.
Definition right_cone_carrier_coordinate_projection :=
  map_path_projection_paste W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) lift0 lift1 lift2 (coordinate_value first t z) change_arrows change_last
    (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') rebase_projection last_projection.
Definition right_cone_carrier_coordinate_projection_type :=
  map_path_projection_type W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) lift0 lift2 (coordinate_value first t z)
    (coordinate m k r) (coordinate m' k' r')
    (right_cone_carrier_comparison variance side E X p T u u' a W t z m k r m' k' r' mp kp rp).

Theorem right_cone_carrier_coordinate_projection_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma right_cone_carrier_coordinate_projection right_cone_carrier_coordinate_projection_type).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (right_cone_carrier_parts_typed variance side E X p T u u' a W t z m k r m' k' r' mp kp rp Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type)
    as (W_type & t_type & R_type & signed & tail & C_type & rebased_type & r'_type & input
      & lift0_type & lift1_type & lift2_type & arrows & last).
  assert (coord_t : derivable Sigma (j_tm Gamma (coordinate_type first T E) star))
    by (destruct first; assumption).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (_ & _ & z_type & _).
  assert (value_t : derivable Sigma (j_tm Gamma (coordinate_value first t z) (mapT W (coordinate_type first T E))))
    by (destruct first; assumption).
  pose proof (right_cone_rebase_projection_typed Sigma Gamma variance side first E X p T u u' a W t z m k r m' k' mp kp
    registry input) as first_projection.
  pose proof (chi_right_top_coordinate_projection_typed variance side first E X p T u u' a W t z m' k'
    Sigma Gamma r_rebased r' rp registry signed coord_t tail C_type rebased_type r'_type rp_type) as second_projection.
  pose proof (selected_projection_typed first variance side E X p T u u' a Sigma Gamma signed) as projection_type.
  pose proof (selected_beta_from_lift_typed Sigma Gamma variance side first E X p T u u' a W t z m k r
    registry coord_t lift0_type) as coordinate0.
  pose proof (selected_beta_from_lift_typed Sigma Gamma variance side first E X p T u u' a W t z m' k' r_rebased
    registry coord_t lift1_type) as coordinate1.
  pose proof (selected_beta_from_lift_typed Sigma Gamma variance side first E X p T u u' a W t z m' k' r'
    registry coord_t lift2_type) as coordinate2.
  exact (map_path_projection_paste_typed Sigma Gamma W (gen R 0) (coordinate_type first T E) (gen R (coordinate_index first)) lift0 lift1 lift2 (coordinate_value first t z)
    change_arrows change_last (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') rebase_projection last_projection
    W_type R_type coord_t projection_type lift0_type lift1_type lift2_type value_t arrows last
    coordinate0 coordinate1 coordinate2 first_projection second_projection).
Qed.
End Compare.
End ChiRightCarrierCoordinateProjection.
