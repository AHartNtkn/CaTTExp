(* Composing a right-cone lift with restriction reindexes its pointwise cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering
  JudgmentPresentations MorphismTelescopeFormation ProductProjectionTyping RecordedSignatureSyntax RenamingSound ResidualFormation ResultTypeFormation RuleWidths SourceSubstitution
  SubstitutionJudgment TermFormation TypedRenaming UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionEquation ChiRightConeTopChange
  ChiRightConeTyping ChiRightRestriction ChiRightRestrictionPoint FibrationCommaTyping LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma right_cone_widths variance side E X p T u u' a :
  let R := Rsg variance side E X p T u u' a in sg_size R = 6 /\ sg_mor R = 6.
Proof. cbv zeta. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. now split. Qed.

Section Naturality.
Context (variance : sign) (side : side) (E X p T u u' a V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation U := (thenm V T E h u).
Local Abbreviation U' := (thenm V T E h u').
Local Abbreviation A := (pre_lift_cell variance side V T E h u u' a).
Local Abbreviation Q := (Rsg variance side E X p V U U' A).
Local Definition body :=
  let w := wk 6 in right_restriction_at_cone variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a) (w V) (w h)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma body_at W t z m k r :
  body[! [r; k; m; z; t; W]] = right_restriction_at_cone variance side E X p T u u' a V h W t z m k r.
Proof.
  unfold body. cbv zeta. rewrite right_restriction_at_cone_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [r; k; m; z; t; W]).
Qed.

Local Lemma restricted_signature_shape : Sg Last (entries Q) = Q.
Proof. rewrite right_cone_shape. reflexivity. Qed.

Local Lemma point_lift_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries Q))) ->
  derivable Sigma (j_tm Gamma (right_restriction_at_cone variance side E X p T u u' a V h W t z m k r)
    (mapT W (gen R 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type fields.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' a registry
    E_type X_type p_type T_type u_type u'_type a_type) as (signed & _).
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' a V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type fields) as result.
  cbv zeta in result.
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as (shape & width).
  set (later := firstn 5 (entries R)) in *.
  assert (signature : signature_over Sigma Gamma Last (entries (Sg Last (later ++ [carrier])))) by now rewrite shape.
  assert (args : derivable Sigma (j_args Gamma
    [cone_comparison variance side E X p T u u' a V h W t z m k r;
     restrict_k variance side E X p T u' V h W t z k; restrict_m variance side E T u V h W t z m;
     z; thenm W V T t h; W] (sg_ctx (entries (Sg Last (later ++ [carrier])))))) by now rewrite shape.
  pose proof (LastCarrierUnits.last_first_carrier_lift_typed later Sigma Gamma _ signature args) as intro_lift.
  rewrite shape, width in intro_lift. exact intro_lift.
Qed.
End Naturality.

Section Relative.
Context (variance : sign) (side : side) (E X p T u u' a V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation U := (thenm V T E h u).
Local Abbreviation U' := (thenm V T E h u').
Local Abbreviation A := (pre_lift_cell variance side V T E h u u' a).
Local Abbreviation Q := (Rsg variance side E X p V U U' A).
Local Abbreviation P := (firstn 5 (entries Q)).
Local Abbreviation w := (wk 6).
Local Definition frame := sg_ctx (entries Q).

Local Lemma body_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (body variance side E X p T u u' a V h) (mapT (v 5) (w (gen R 0)))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type context.
  set (Delta := frame ++ Gamma).
  destruct (right_cone_widths variance side E X p V U U' A) as (width & _).
  assert (frame_width : length frame = 6) by (unfold frame; rewrite sg_ctx_length; exact width).
  pose proof (fun term ty data => weaken_typed_term_aligned Sigma Gamma frame term ty registry context data) as weaken.
  pose proof (weaken _ _ E_type) as e. pose proof (weaken _ _ X_type) as x. pose proof (weaken _ _ p_type) as p'.
  pose proof (weaken _ _ T_type) as t. pose proof (weaken _ _ u_type) as f. pose proof (weaken _ _ u'_type) as f'.
  pose proof (weaken _ _ a_type) as arrow. pose proof (weaken _ _ V_type) as q. pose proof (weaken _ _ h_type) as h'.
  rewrite frame_width in e, x, p', t, f, f', arrow, q, h'.
  assert (arrow_shape : wk_ty 6 (arrv variance side T E u u') = arrv variance side (w T) (w E) (w u) (w u'))
    by now destruct variance.
  rewrite arrow_shape in arrow.
  pose proof (variables_of_weakened_telescope Sigma Gamma frame [] context) as values.
  change (derivable Sigma (j_args Delta (vs 0 (length frame)) (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite frame_width in values. unfold frame in values.
  rewrite <- (weakened_operation_signature_context Last 6 (entries Q)) in values by apply right_cone_operations.
  rewrite (restricted_signature_shape variance side E X p T u u' a V h) in values.
  assert (Q_image : wk_sg 6 Q = restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a) (w V) (w h)).
  { change Q with (restricted_chi_right variance side E X p T u u' a V h).
    rewrite ConeSubstitution.wk_sg_as_sub, ChiRightRestriction.restricted_chi_right_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite Q_image in values.
  pose proof (point_lift_typed variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a) (w V) (w h)
    Sigma Delta (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)
    registry e x p' t f f' arrow q h' values) as lifted.
  assert (R_image : wk_sg 6 R = Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)).
  { rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (w (gen R 0)) with (gen (wk_sg 6 R) 0). rewrite R_image.
  exact lifted.
Qed.

Definition right_restriction_lift_naturality W t z m k r :=
  let args := [r; k; m; z; t; W] in
  natural_last_map Q args (gens Q) (lifts Q args 6) (gen R 0) (body variance side E X p T u u' a V h).

Definition right_restriction_composite W t z m k r :=
  thenm W (gen Q 0) (gen R 0) (lft Q [r; k; m; z; t; W] 0)
    (chi_right_restriction variance side E X p T u u' a V h).

Theorem right_restriction_lift_naturality_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (right_restriction_lift_naturality W t z m k r)
    (eqm W (gen R 0) (right_restriction_composite W t z m k r)
      (right_restriction_at_cone variance side E X p T u u' a V h W t z m k r))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as U_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as U'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' a
    registry V_type T_type E_type h_type u_type u'_type a_type) as A_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V U U' A registry
    E_type X_type p_type V_type U_type U'_type A_type) as (signature & _).
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries Q)) signature) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  pose proof (point_lift_typed variance side E X p T u u' a V h Sigma Gamma W t z m k r
    registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type fields) as point.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & R_type & _).
  destruct (right_cone_carrier_shape variance side E X p V U U' A) as (shape & _).
  destruct (right_cone_widths variance side E X p V U U' A) as (width & mor_width).
  set (args := [r; k; m; z; t; W]).
  pose proof (last_relative_map_naturality P Sigma Gamma args (gen R 0) (body variance side E X p T u u' a V h) registry) as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  assert (point_body : derivable Sigma (j_tm Gamma ((body variance side E X p T u u' a V h)[! args]) (mapT W (gen R 0))))
    by (unfold args; now rewrite body_at).
  pose proof (natural (right_cone_operations variance side E X p V U U' A) signature fields R_type point_body
    (body_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type context)) as naturality.
  assert (generators : gens Q = [gen Q 5; gen Q 4; gen Q 3; gen Q 2; gen Q 1; gen Q 0])
    by (unfold gens; now rewrite width).
  rewrite generators in naturality. unfold args in naturality. rewrite !body_at in naturality.
  unfold right_restriction_lift_naturality, right_restriction_composite. cbv zeta. rewrite generators.
  rewrite (right_restriction_at_generators variance side E X p T u u' a V h).
  exact naturality.
Qed.
End Relative.
