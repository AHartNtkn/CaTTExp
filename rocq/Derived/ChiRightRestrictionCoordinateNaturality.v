(* Project naturality of right χ restriction to the first cone coordinate. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations LiftCarrierFormation
  PasteSubstitution Presupposition ProductProjectionTyping RecordedSignatureSyntax RecordedSourceActions RenamingSound ResidualFormation
  ResultTypeFormation RuleWidths SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality
  ChiLeftRestriction ChiRestrictionCoordinates ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightCoordinate ChiRightConeTopChange ChiRightConeTyping ChiRightRestriction
  ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange FibrationCommaTyping
  LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Restriction.
Context (variance : sign) (side : side) (E X p T u a ell V h : tm).
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition Q := restricted_chi_right variance side E X p T u a ell V h.
Local Definition frame := sg_ctx (entries Q).
Local Definition body := ChiRightRestrictionNaturality.body variance side E X p T u a ell V h.
Local Definition coordinate := thenm (v 5) (wk 6 V) (wk 6 T) (v 4) (wk 6 h).
Local Definition point_coordinate W t z m k r :=
  right_coordinate_beta variance side E X p T u a ell W (thenm W V T t h) z
    (restrict_m variance side E T u V h W t z m) (restrict_k variance side E X p T a V h W t z k)
    (cone_comparison variance side E X p T u a ell V h W t z m k r).
Local Definition body_equation :=
  let w := wk 6 in
  right_coordinate_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (v 5) coordinate (v 3)
    (restrict_m variance side (w E) (w T) (w u) (w V) (w h) (v 5) (v 4) (v 3) (v 2))
    (restrict_k variance side (w E) (w X) (w p) (w T) (w a) (w V) (w h) (v 5) (v 4) (v 3) (v 1))
    (cone_comparison variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (w V) (w h)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).

Local Lemma Q_widths : sg_size Q = 6 /\ sg_mor Q = 6.
Proof. unfold Q, restricted_chi_right. apply ChiRightRestrictionNaturality.right_cone_widths. Qed.

Local Lemma point_equation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 5) (wk 6 (gen R 0)))) ->
  derivable Sigma (j_tm (frame ++ Gamma) coordinate (mapT (v 5) (wk 6 T))) /\
  derivable Sigma (j_tm (frame ++ Gamma) body_equation
    (eqm (v 5) (wk 6 T) (thenm (v 5) (wk 6 (gen R 0)) (wk 6 T) body (wk 6 (gen R 1))) coordinate)).
Proof.
  intros registry T_type V_type h_type context lifted.
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma frame t A registry context typed) as weaken.
  assert (width : length frame = 6) by (unfold frame; rewrite sg_ctx_length; exact (Logic.proj1 Q_widths)).
  rewrite width in weaken.
  pose proof (weaken _ _ T_type) as T_frame.
  pose proof (weaken _ _ V_type) as V_frame.
  pose proof (weaken _ _ h_type) as h_frame.
  assert (bindings : nth_error frame 5 = Some star /\
    nth_error frame 4 = Some (mapT (v 0) (wk 1 V))).
  { unfold frame, Q, restricted_chi_right.
    rewrite right_cone_context_shape, ChiSourceChange.left_chi_shape.
    split; reflexivity. }
  destruct bindings as (carrier_binding & first_binding).
  pose proof (TypedRenaming.variable_derivable Sigma (frame ++ Gamma) 5 star context
    ltac:(rewrite nth_error_app1 by (rewrite width; repeat constructor); exact carrier_binding)) as carrier.
  pose proof (TypedRenaming.variable_derivable Sigma (frame ++ Gamma) 4 (mapT (v 0) (wk 1 V)) context
    ltac:(rewrite nth_error_app1 by (rewrite width; repeat constructor); exact first_binding)) as first.
  change (derivable Sigma (j_tm (frame ++ Gamma) (v 4) (mapT (v 5) (wk 5 (wk 1 V))))) in first.
  rewrite wk_add in first.
  split.
  - exact (thenm_typed Sigma (frame ++ Gamma) (v 5) (wk 6 V) (wk 6 T) (v 4) (wk 6 h)
      carrier V_frame T_frame first h_frame).
  - set (Rw := Rsg variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T) (wk 6 u) (wk 6 a) (wk 6 ell)).
    assert (image : wk_sg 6 R = Rw).
    { unfold R, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
      now rewrite <- !SourceSubstitution.wk_as_sub. }
    change (derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 5) (gen (wk_sg 6 R) 0)))) in lifted.
    rewrite image in lifted.
    unfold body, ChiRightRestrictionNaturality.body, right_restriction_at_cone in lifted.
    apply term_derivation_iff in lifted as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
    change (wk 6 (gen R 0)) with (gen (wk_sg 6 R) 0).
    change (wk 6 (gen R 1)) with (gen (wk_sg 6 R) 1).
    rewrite image.
    unfold body_equation.
    eapply right_coordinate_beta_typed; eassumption.
Qed.

Local Lemma coordinate_at W t z m k r :
  coordinate[! [r; k; m; z; t; W]] = thenm W V T t h.
Proof. unfold coordinate. rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk. Qed.

Local Lemma body_equation_at W t z m k r :
  body_equation[! [r; k; m; z; t; W]] = point_coordinate W t z m k r.
Proof.
  unfold body_equation, point_coordinate.
  rewrite right_coordinate_beta_substitution, coordinate_at, restrict_m_substitution, restrict_k_substitution,
    cone_comparison_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition right_restriction_coordinate_naturality W t z m k r :=
  let args := [r; k; m; z; t; W] in
  natural_last_map_equation Q args (gen R 0) T (gen R 1) body coordinate body_equation (gens Q) (lifts Q args 6).
Definition right_restriction_coordinate_naturality_type W t z m k r :=
  let args := [r; k; m; z; t; W] in
  relative_map_equation_naturality_type W (gen Q 0) (gen R 0) T (lft Q args 0) (gen R 1)
    (right_restriction_at_cone variance side E X p T u a ell V h W t z m k r)
    (chi_right_restriction variance side E X p T u a ell V h)
    (thenm W V T t h) (thenm (gen Q 0) V T (gen Q 1) h)
    (point_coordinate W t z m k r) (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    (right_restriction_lift_naturality variance side E X p T u a ell V h W t z m k r)
    (natural_last_map Q args (gens Q) (lifts Q args 6) T coordinate).

Theorem right_restriction_coordinate_naturality_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (right_restriction_coordinate_naturality W t z m k r)
    (right_restriction_coordinate_naturality_type W t z m k r)).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as U_type.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as A_type.
  pose proof (FibrationUnaryWhiskering.pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as arrow_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type U_type A_type arrow_type)
    as (Q_signed & _).
  change (signature_over Sigma Gamma Last (entries Q)) in Q_signed.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries Q)) Q_signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u a ell registry E_type X_type p_type T_type
    u_type a_type ell_type) as (R_signed & _).
  pose proof (right_coordinate_typed variance side E X p T u a ell Sigma Gamma R_signed) as projection.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [gen R 0] T)
    (Logic.proj2 (term_presupposition _ _ _ _ registry projection))) as (_ & _ & sources).
  pose proof (Forall_inv sources) as R_type.
  assert (left_fields : derivable Sigma (j_args Gamma [m; z; t; W]
    (sg_ctx (entries (Lsg variance side V E (thenm V T E h u)))))).
  { pose proof fields as supplied.
    unfold frame, Q, restricted_chi_right in supplied.
    rewrite right_cone_context_shape in supplied.
    apply arguments_ext_iff in supplied as (tail & _).
    now apply arguments_ext_iff in tail as (result & _). }
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m left_fields)
    as (W_type & t_type & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as source_coordinate.
  pose proof (ChiRightRestrictionNaturality.body_typed variance side E X p T u a ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type context) as lifted.
  destruct (point_equation_typed Sigma Gamma registry T_type V_type h_type context lifted)
    as (coordinate_type & equation_type).
  set (later := firstn 5 (entries Q)).
  destruct (right_cone_carrier_shape variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell)) as (shape & _).
  change (Sg Last (later ++ [carrier]) = Q) in shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [r; k; m; z; t; W]
    (gen R 0) T (gen R 1) body coordinate body_equation registry) as naturality.
  cbv zeta in naturality. rewrite shape in naturality.
  destruct Q_widths as (width & mor_width). rewrite width, mor_width in naturality.
  assert (source_F : derivable Sigma (j_tm Gamma (body[! [r; k; m; z; t; W]]) (mapT W (gen R 0)))).
  { pose proof (substitute_relative_term Sigma Gamma frame [r; k; m; z; t; W] body _
      registry fields lifted) as specialized.
    change (derivable Sigma (j_tm Gamma (body[! [r; k; m; z; t; W]])
      (mapT W ((wk (length [r; k; m; z; t; W]) (gen R 0))[! [r; k; m; z; t; W]])))) in specialized.
    now rewrite SourceSubstitution.subst_args_cancel_wk in specialized. }
  assert (source_G : derivable Sigma (j_tm Gamma (coordinate[! [r; k; m; z; t; W]]) (mapT W T)))
    by now rewrite coordinate_at.
  pose proof (naturality (right_cone_operations variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell)) Q_signed fields R_type T_type projection source_F source_G
    lifted coordinate_type equation_type) as comparison.
  assert (generators : gens Q = [gen Q 5; gen Q 4; gen Q 3; gen Q 2; gen Q 1; gen Q 0]) by (unfold gens; now rewrite width).
  assert (F_source : body[! [r; k; m; z; t; W]] =
    right_restriction_at_cone variance side E X p T u a ell V h W t z m k r)
    by apply ChiRightRestrictionNaturality.body_at.
  assert (F_target : body[! gens Q] = chi_right_restriction variance side E X p T u a ell V h).
  { unfold body. rewrite generators, ChiRightRestrictionNaturality.body_at.
    symmetry. apply right_restriction_at_generators. }
  assert (G_target : coordinate[! gens Q] = thenm (gen Q 0) V T (gen Q 1) h) by now rewrite generators, coordinate_at.
  assert (e_target : body_equation[! gens Q] = chi_restriction_first_coordinate variance side E X p T u a ell V h).
  { rewrite generators, body_equation_at. reflexivity. }
  fold (right_restriction_coordinate_naturality W t z m k r) in comparison.
  rewrite F_source, F_target, coordinate_at, G_target, body_equation_at, e_target in comparison.
  exact comparison.
Qed.
End Restriction.
