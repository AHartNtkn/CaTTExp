(* Read the restricted right cone at a point and its original comma coordinate. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CompleteSubstitution ConeSubstitution CylinderEvaluationPostcomposition FibrationCommaFormation
  FibrationSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation LiftCarrierFormation PasteSubstitution
  Presupposition ProductProjectionTyping PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow ResultTypeFormation RunSound SelfPullDataSubstitution SelfPullSupportingCoherences
  SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiIdentityCancellation ChiRestrictionEquation
  ChiRestrictionTermSubstitution ChiRightConeTopChange ChiRightConeTyping ChiRightEquationTransport ChiRightRestrictionNaturality ChiRightRestrictionPoint.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post_path := PullbackEndpointProjectionPasting.post_path.

Section Prefix.
Context (variance : sign) (side : side) (W V T E t h u u' ell s coordinate : tm).
Local Definition restricted q := thenm V T E h q.
Local Definition indexed q := thenm W V E t (restricted q).
Local Definition middle := thenm W V T t h.
Local Definition flat q := thenm W T E middle q.
Local Definition original q := thenm W T E s q.
Local Definition original_prefix := pre_lift_cell variance side W T E s u u' ell.
Local Definition restricted_arrow := pre_lift_cell variance side V T E h u u' ell.
Local Definition restricted_prefix := pre_lift_cell variance side W V E t (restricted u) (restricted u') restricted_arrow.
Local Definition back q := reverse_map_equality W E (flat q) (indexed q) (assoc3 W V T E t h q).
Local Definition transport q :=
  cylinder_endpoint_chain W E (indexed q) (flat q) (original q)
    (back q) (post_path W T E q middle s coordinate).
Local Definition prefix_type :=
  moved_prefix_equality variance side W E (original u) (original u') (indexed u) (indexed u')
    (transport u) (transport u') original_prefix restricted_prefix.
End Prefix.

Local Definition prefix_parameters variance side :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3);
   arrv variance side (v 2) (v 3) (v 6) (v 7); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 9)].
Local Definition prefix_frame variance side := tel_ctx (prefix_parameters variance side).
Local Definition prefix_instance variance side :=
  prefix_type variance side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition prefix_template variance side :=
  coh (prefix_frame variance side) (prefix_instance variance side) (vs 0 11).
Local Lemma empty_typed : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma prefix_template_typed variance side :
  derivable [] (j_tm (prefix_frame variance side) (prefix_template variance side) (prefix_instance variance side)).
Proof.
  destruct variance, side; apply (run_sound [] 85 [] _ empty_typed); vm_compute; reflexivity.
Qed.

Local Definition prefix_readout variance side W V T E t h u u' ell s coordinate :=
  (prefix_template variance side)[! [coordinate; s; ell; u'; u; h; t; E; T; V; W]].
Local Lemma prefix_type_substitution f variance side W V T E t h u u' ell s coordinate :
  sub_ty f (prefix_type variance side W V T E t h u u' ell s coordinate) =
  prefix_type variance side (sub f W) (sub f V) (sub f T) (sub f E) (sub f t) (sub f h)
    (sub f u) (sub f u') (sub f ell) (sub f s) (sub f coordinate).
Proof.
  unfold prefix_type, moved_prefix_equality, transport, back, restricted_prefix, restricted_arrow,
    original_prefix, middle, flat, indexed, original, restricted.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, move_arrow_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  unfold cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path. rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !reverse_map_equality_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Local Lemma prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell s coordinate :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (middle W V T t h) s)) ->
  derivable Sigma (j_tm Gamma (prefix_readout variance side W V T E t h u u' ell s coordinate)
    (prefix_type variance side W V T E t h u u' ell s coordinate)).
Proof.
  intros registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s_type coordinate_type.
  set (args := [coordinate; s; ell; u'; u; h; t; E; T; V; W]).
  pose proof (derivable_registry_extension [] Sigma _ (prefix_template_typed variance side)) as template.
  assert (input : derivable Sigma (j_sub Gamma args (prefix_frame variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  unfold prefix_instance in result. rewrite prefix_type_substitution in result.
  exact result.
Qed.

Local Lemma right_comparison_shape variance side E X p T u u' ell W t z m k :
  right_cone_comparison_type variance side E X p T u u' ell W t z m k =
  ChiRightEquationTransport.old_equation_type variance side W E X p (thenm W T E t u) (thenm W T E t u') z
    (pre_lift_cell variance side W T E t u u' ell) m k.
Proof.
  rewrite ChiRightConeTopChange.right_cone_comparison_shape.
  unfold ChiRightEquationTransport.old_equation_type, ChiRightEquationTransport.old_prefix,
    ChiRightConeRebase.right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite,
    ChiRightConeRebase.on, ChiRightConeRebase.prefix_compose, ChiRestrictionEquation.seq_.
  unfold pre_lift_cell, post_lift_cell.
  assert (prefix_shape : pre W t (celv variance side T E u u' ell) =
    celv variance side W E (thenm W T E t u) (thenm W T E t u')
      (term (pre W t (celv variance side T E u u' ell)))).
  { destruct variance, side; reflexivity. }
  rewrite prefix_shape at 1.
  set (prefix := term (pre W t (celv variance side T E u u' ell))).
  set (C := postc (celv variance side W E (thenm W T E t u) (thenm W T E t u') prefix) X p).
  assert (post_shape : C = celv variance side W X (thenm W E X (thenm W T E t u) p)
    (thenm W E X (thenm W T E t u') p) (term C)).
  { unfold celv at 1. rewrite <- ChiIdentityCancellation.post_arrv_hom with (m := prefix).
    fold C. now destruct C. }
  now rewrite post_shape at 1.
Qed.

Section Point.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t s coordinate z m k r : tm).
Local Abbreviation nested := (indexed W V T E t h).
Local Abbreviation observed := (original W T E s).
Local Abbreviation path := (transport W V T E t h s coordinate).
Local Abbreviation P := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Definition constant := reflT (mapT W E) z.
Local Definition m_at_t := move variance side W E (observed u) z (nested u) z (path u) constant m.
Local Definition k_at_t :=
  ChiRightEquationTransport.moved_k variance side W E X p (observed u') z (nested u') z (path u') constant k.
Local Definition equation_at_prefix prefix :=
  move_cone_equation variance side W E X p (observed u) (observed u') z (nested u) (nested u') z
    (path u) (path u') constant (original_prefix variance side W T E u u' ell s)
    (restricted_prefix variance side W V T E t h u u' ell)
    prefix m k r.

Local Definition canonical_prefix := prefix_readout variance side W V T E t h u u' ell s coordinate.
Local Definition r_at_t := equation_at_prefix canonical_prefix.
Definition right_unrestriction_at_prefix prefix := lft H [equation_at_prefix prefix; k_at_t; m_at_t; z; t; W] 0.
Definition right_unrestriction_at_cone := right_unrestriction_at_prefix canonical_prefix.

Local Opaque thenm assoc3 postc.

Theorem right_unrestriction_at_prefix_typed Sigma Gamma prefix :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (middle W V T t h) s)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; s; W] (sg_ctx (entries P))) ->
  derivable Sigma (j_tm Gamma prefix (prefix_type variance side W V T E t h u u' ell s coordinate)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_at_prefix prefix) (mapT W (gen H 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type coordinate_type fields prefix_typed.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields)
    as (left_fields & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left_fields) as (W_type & s_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as middle_type.
  assert (boundaries : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
    derivable Sigma (j_tm Gamma (restricted V T E h q) (mapT V E)) /\
    derivable Sigma (j_tm Gamma (nested q) (mapT W E)) /\
    derivable Sigma (j_tm Gamma (observed q) (mapT W E)) /\
    derivable Sigma (j_tm Gamma (path q) (eqm W E (nested q) (observed q)))).
  { intros q q_type.
    pose proof (thenm_typed Sigma Gamma V T E h q V_type T_type E_type h_type q_type) as restricted_q.
    pose proof (thenm_typed Sigma Gamma W V E t (restricted V T E h q) W_type V_type E_type t_type restricted_q)
      as nested_q.
    pose proof (thenm_typed Sigma Gamma W T E s q W_type T_type E_type s_type q_type) as observed_q.
    pose proof (thenm_typed Sigma Gamma W T E (middle W V T t h) q W_type T_type E_type middle_type q_type) as flat_q.
    pose proof (assoc3_typed Sigma Gamma W V T E t h q W_type V_type T_type E_type t_type h_type q_type) as associated.
    pose proof (reverse_map_equality_typed Sigma Gamma W E (flat W V T E t h q) (nested q)
      _ W_type E_type flat_q nested_q associated) as reversed.
    pose proof (sphere_post_equation_typed Sigma Gamma W T E (middle W V T t h) s coordinate q
      registry W_type T_type E_type middle_type s_type coordinate_type q_type) as posted.
    split; [exact restricted_q|]. split; [exact nested_q|]. split; [exact observed_q|].
    exact (cylinder_endpoint_chain_typed Sigma Gamma W E (nested q) (flat W V T E t h q) (observed q)
      _ _ W_type E_type nested_q flat_q observed_q reversed posted). }
  destruct (boundaries u u_type) as (restricted_u & nested_u & observed_u & path_u).
  destruct (boundaries u' u'_type) as (restricted_u' & nested_u' & observed_u' & path_u').
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as restricted_ell.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s u u' ell
    registry W_type T_type E_type s_type u_type u'_type ell_type) as old_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t (restricted V T E h u)
    (restricted V T E h u') _ registry W_type V_type E_type t_type restricted_u restricted_u' restricted_ell) as new_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as constant_type.
  unfold ChiRightUnrestriction.prefix_type in prefix_typed.
  rewrite right_comparison_shape in r_type.
  change (derivable Sigma (j_tm Gamma r
    (ChiRightEquationTransport.old_equation_type variance side W E X p (observed u) (observed u') z
      (original_prefix variance side W T E u u' ell s) m k))) in r_type.
  pose proof (move_cone_equation_typed Sigma Gamma variance side W E X p (observed u) (observed u') z
    (nested u) (nested u') z (path u) (path u') constant
    (original_prefix variance side W T E u u' ell s) (restricted_prefix variance side W V T E t h u u' ell)
    prefix m k r registry W_type E_type X_type p_type
    observed_u observed_u' z_type nested_u nested_u' z_type path_u path_u' constant_type old_type new_type
    prefix_typed m_type k_type r_type) as moved_equation.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E (observed u) z
    (nested u) z (path u) constant m W_type E_type observed_u z_type nested_u z_type path_u constant_type m_type)
    as moved_m.
  set (post_q := fun q => thenm W E X q p).
  pose proof (thenm_typed Sigma Gamma W E X (observed u') p W_type E_type X_type observed_u' p_type) as projected_old.
  pose proof (thenm_typed Sigma Gamma W E X (nested u') p W_type E_type X_type nested_u' p_type) as projected_new.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as projected_z.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u') (observed u') (path u') p
    registry W_type E_type X_type nested_u' observed_u' path_u' p_type) as projected_path.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z constant p
    registry W_type E_type X_type z_type z_type constant_type p_type) as projected_constant.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma _ _ W X (post_q (observed u')) (post_q z)
    (post_q (nested u')) (post_q z) _ _ k W_type X_type projected_old projected_z
    projected_new projected_z projected_path projected_constant k_type) as moved_k_type.
  destruct (fibration_comma_lift_typed Sigma Gamma _ _ V E (restricted V T E h u) W t z m_at_t registry
    V_type E_type restricted_u W_type t_type z_type moved_m) as (left_lift & _) .
  apply term_derivation_iff in left_lift as (ps & row & premises) .
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & left_args) .
  destruct (chi_right_structure Sigma Gamma _ _ E X p V (restricted V T E h u) (restricted V T E h u') _
    registry E_type X_type p_type V_type restricted_u restricted_u' restricted_ell) as (H_signed & _) .
  assert (r_checked : derivable Sigma (j_tm Gamma (equation_at_prefix prefix)
    (right_cone_comparison_type variance side E X p V (restricted V T E h u) (restricted V T E h u')
      (restricted_arrow variance side V T E h u u' ell) W t z m_at_t k_at_t))).
  { rewrite right_comparison_shape. exact moved_equation. }
  exact (right_cone_lift_typed Sigma Gamma _ _ E X p V (restricted V T E h u) (restricted V T E h u')
    _ W t z m_at_t k_at_t (equation_at_prefix prefix) H_signed left_args moved_k_type r_checked).
Qed.

Theorem right_unrestriction_at_cone_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (middle W V T t h) s)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; s; W] (sg_ctx (entries P))) ->
  derivable Sigma (j_tm Gamma right_unrestriction_at_cone (mapT W (gen H 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type coordinate_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left_fields & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left_fields) as (W_type & s_type & _).
  pose proof (prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell s coordinate
    registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s_type coordinate_type) as prefix_typed.
  exact (right_unrestriction_at_prefix_typed Sigma Gamma canonical_prefix registry E_type X_type p_type T_type
    u_type u'_type ell_type V_type h_type t_type coordinate_type fields prefix_typed).
Qed.
End Point.

Local Lemma unrestriction_path_substitution f W V T E t h s coordinate q :
  sub f (transport W V T E t h s coordinate q) =
  transport (sub f W) (sub f V) (sub f T) (sub f E) (sub f t) (sub f h) (sub f s) (sub f coordinate) (sub f q).
Proof.
  unfold transport, back, flat, indexed, original, middle, restricted, cylinder_endpoint_chain,
    PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite reverse_map_equality_substitution, PullbackConeBaseNaturality.unary_post_path_substitution,
    subst_assoc3, !subst_thenm.
Qed.

Lemma unrestriction_at_prefix_substitution f variance side W E X p T u u' ell V h t s coord z m k r prefix :
  sub f (right_unrestriction_at_prefix variance side W E X p T u u' ell V h t s coord z m k r prefix) =
  right_unrestriction_at_prefix variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f T)
    (sub f u) (sub f u') (sub f ell) (sub f V) (sub f h) (sub f t) (sub f s)
    (sub f coord) (sub f z) (sub f m) (sub f k) (sub f r) (sub f prefix).
Proof.
  unfold right_unrestriction_at_prefix.
  assert (lift_sub : forall P args, sub f (lft P args 0) = lft (sub_sg f P) (sub_args f args) 0) by reflexivity.
  rewrite lift_sub. cbn [sub_args map].
  unfold restricted_chi_right. rewrite rsg_substitution.
  unfold ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
  unfold equation_at_prefix, k_at_t, m_at_t, ChiRightEquationTransport.moved_k, ChiRightEquationTransport.on, constant,
    original_prefix, restricted_prefix, restricted_arrow.
  rewrite move_cone_equation_substitution, !move_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  unfold PullbackEndpointProjectionPasting.post_path.
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !unrestriction_path_substitution.
  unfold original, indexed, restricted.
  now rewrite subst_reflT, SelfPullSubstitution.subst_mapT, !subst_thenm.
Qed.

Section GeneratedPoint.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Definition s := middle W V T t h.
Local Definition original_m := restrict_m variance side E T u V h W t z m.
Local Definition original_k := restrict_k variance side E X p T u' V h W t z k.
Local Definition original_r := cone_comparison variance side E X p T u u' ell V h W t z m k r.
Definition right_restriction_return :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s (reflT (mapT W T) s) z
    original_m original_k original_r.

Local Lemma right_restriction_generators_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries H))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restrict_u_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as restrict_u'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as restrict_ell_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V (restricted V T E h u) (restricted V T E h u') _
    registry E_type X_type p_type V_type restrict_u_type restrict_u'_type restrict_ell_type) as (signed & _).
  change (signature_over Sigma Gamma Last (entries H)) in signed.
  pose proof (generated_structure_typed Sigma Gamma Last (entries H) signed) as generated.
  change (derivable Sigma (j_args Gamma (gens H) (sg_ctx (entries H)))) in generated.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p V (restricted V T E h u)
    (restricted V T E h u') (restricted_arrow variance side V T E h u u' ell)) as (width & _).
  change (sg_size H = 6) in width.
  assert (generators : gens H = [r; k; m; z; t; W]) by (unfold gens; now rewrite width).
  now rewrite generators in generated.
Qed.

Theorem right_restriction_return_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_return (mapT W W)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (right_restriction_generators_typed Sigma Gamma registry E_type X_type p_type T_type
    u_type u'_type ell_type V_type h_type) as generated.
  destruct (read_right_cone Sigma Gamma variance side E X p V (restricted V T E h u) (restricted V T E h u') _
    W t z m k r generated) as (left_fields & _).
  destruct (read_left_cone Sigma Gamma variance side E V (restricted V T E h u) W t z m left_fields)
    as (W_type & t_type & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as reflexive.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r registry
    E_type X_type p_type T_type u_type u'_type ell_type V_type h_type generated) as original_typed.
  change (derivable Sigma (j_args Gamma [original_r; original_k; original_m; z; s; W]
    (sg_ctx (entries (Rsg variance side E X p T u u' ell))))) in original_typed.
  unfold right_restriction_return.
  exact (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s
    (reflT (mapT W T) s) z original_m original_k original_r Sigma Gamma registry
    E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type reflexive original_typed).
Qed.
End GeneratedPoint.
