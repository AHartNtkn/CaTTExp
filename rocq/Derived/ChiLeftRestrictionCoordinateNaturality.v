(* Project left restriction naturality to the first cone coordinate. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationCommaFormation FibrationSubstitution JudgmentPresentations
  LiftCarrierFormation MorphismTelescopeFormation PasteSubstitution Presupposition RenamingSound SourceSubstitution
  TermFormation ProductProjectionTyping RuleWidths RecordedSignatureSyntax UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftCoordinates ChiLeftInverse ChiLeftRestriction
  ChiLeftRestrictionNaturality ChiRestrictionEquation ChiForwardNaturality ChiSourceChange FibrationCommaTyping LastMapNaturality
  LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Restriction.
Context (variance : sign) (side : side) (E T a V h : tm).
Local Abbreviation J := (restricted_chi_left variance side E T a V h).
Local Abbreviation L := (Lsg variance side T E a).
Local Definition frame := sg_ctx (entries J).
Local Abbreviation body := (ChiLeftRestrictionNaturality.body variance side E T a V h).
Local Definition coordinate := thenm (v 3) (wk 4 V) (wk 4 T) (v 2) (wk 4 h).
Local Definition point_equation W t z m :=
  left_coordinate_beta variance side E T a true W (thenm W V T t h) z
    (restrict_m variance side E T a V h W t z m).
Local Definition equation :=
  left_coordinate_beta variance side (wk 4 E) (wk 4 T) (wk 4 a) true (v 3) coordinate (v 1)
    (restrict_m variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h) (v 3) (v 2) (v 1) (v 0)).

Local Lemma widths : sg_size J = 4 /\ sg_mor J = 4.
Proof. unfold restricted_chi_left. rewrite ChiSourceChange.left_chi_shape. split; reflexivity. Qed.

Local Lemma coordinate_at W t z m :
  coordinate[! [m;z;t;W]] = thenm W V T t h.
Proof. unfold coordinate. rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk. Qed.

Local Lemma equation_at W t z m :
  equation[! [m;z;t;W]] = point_equation W t z m.
Proof.
  unfold equation, point_equation, left_coordinate_beta.
  rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
  cbn [sub_args map]; rewrite restrict_m_substitution, coordinate_at.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition chi_left_restriction_coordinate_naturality W t z m :=
  let args := [m;z;t;W] in
  natural_last_map_equation J args (gen L 0) T (gen L 1) body coordinate equation (gens J) (lifts J args 4).
Definition chi_left_restriction_coordinate_naturality_type W t z m :=
  let args := [m;z;t;W] in
  relative_map_equation_naturality_type W (gen J 0) (gen L 0) T (lft J args 0) (gen L 1)
    (chi_left_restricted_lift variance side E T a V h W t z m)
    (chi_left_restriction variance side E T a V h)
    (thenm W V T t h) (thenm (gen J 0) V T (gen J 1) h)
    (point_equation W t z m) (point_equation (gen J 0) (gen J 1) (gen J 2) (gen J 3))
    (chi_left_restriction_naturality variance side E T a V h W t z m)
    (natural_last_map J args (gens J) (lifts J args 4) T coordinate).
Local Lemma framed_equation Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) coordinate (mapT (v 3) (wk 4 T))) /\
  derivable Sigma (j_tm (frame ++ Gamma) equation
    (eqm (v 3) (wk 4 T) (thenm (v 3) (wk 4 (gen L 0)) (wk 4 T) body (wk 4 (gen L 1))) coordinate)).
Proof.
  intros registry E_type T_type a_type V_type h_type formed.
  assert (width : length frame = 4) by (unfold frame; rewrite sg_ctx_length; exact (Logic.proj1 widths)).
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma frame t A registry formed typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ E_type) as E_w.
  pose proof (weaken _ _ T_type) as T_w.
  pose proof (weaken _ _ a_type) as a_w.
  pose proof (weaken _ _ V_type) as V_w.
  pose proof (weaken _ _ h_type) as h_w.
  pose proof (variables_of_weakened_telescope Sigma Gamma frame [] formed) as values.
  change (derivable Sigma (j_args (frame ++ Gamma) (vs 0 (length frame))
    (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite width in values.
  assert (shape : Sg Last (entries J) = J)
    by (unfold restricted_chi_left; now rewrite ChiSourceChange.left_chi_shape).
  unfold frame at 2 in values.
  rewrite <- (weakened_operation_signature_context Last 4 (entries J)) in values
    by (unfold restricted_chi_left; apply identity_chi_left_operations).
  rewrite shape in values.
  assert (J_wk : wk_sg 4 J = restricted_chi_left variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h)).
  { unfold restricted_chi_left. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite J_wk in values.
  destruct (read_left_cone Sigma (frame ++ Gamma) variance side (wk 4 E) (wk 4 V)
    (thenm (wk 4 V) (wk 4 T) (wk 4 E) (wk 4 h) (wk 4 a)) (v 3) (v 2) (v 1) (v 0) values)
    as (carrier & coord & _).
  split.
  - exact (thenm_typed Sigma (frame ++ Gamma) (v 3) (wk 4 V) (wk 4 T) (v 2) (wk 4 h)
      carrier V_w T_w coord h_w).
  - assert (L_wk : wk_sg 4 L = Lsg variance side (wk 4 T) (wk 4 E) (wk 4 a)).
    { rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution.
      now rewrite <- !SourceSubstitution.wk_as_sub. }
    pose proof (ChiLeftRestrictionNaturality.body_typed Sigma Gamma variance side E T a V h registry
      E_type T_type a_type V_type h_type formed) as typed_body.
    change (derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 3) (gen (wk_sg 4 L) 0)))) in typed_body.
    rewrite L_wk in typed_body.
    change (wk 4 (gen L 0)) with (gen (wk_sg 4 L) 0).
    change (wk 4 (gen L 1)) with (gen (wk_sg 4 L) 1).
    rewrite L_wk. unfold equation.
    exact (Logic.proj1 (left_lift_coordinate_pair_typed variance side (wk 4 E) (wk 4 T) (wk 4 a)
      Sigma (frame ++ Gamma) (v 3) coordinate (v 1) _ registry T_w E_w a_w typed_body)).
Qed.

Theorem chi_left_restriction_coordinate_naturality_typed Sigma Gamma W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [m;z;t;W] frame) ->
  derivable Sigma (j_tm Gamma (chi_left_restriction_coordinate_naturality W t z m)
    (chi_left_restriction_coordinate_naturality_type W t z m)).
Proof.
  intros registry E_type T_type a_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side V E (thenm V T E h a)
    registry V_type E_type endpoint_type) as signed.
  change (signature_over Sigma Gamma Last (entries J)) in signed.
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (L_type & projection_type & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h a) W t z m fields)
    as (W_type & t_type & _).
  assert (point_F : derivable Sigma (j_tm Gamma (body[! [m;z;t;W]]) (mapT W (gen L 0)))).
  { rewrite ChiLeftRestrictionNaturality.body_at.
    exact (ChiLeftRestrictionNaturality.restricted_lift_typed Sigma Gamma variance side E T a V h W t z m
      registry E_type T_type a_type V_type h_type fields). }
  assert (point_G : derivable Sigma (j_tm Gamma (coordinate[! [m;z;t;W]]) (mapT W T))).
  { rewrite coordinate_at. exact (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type). }
  destruct (framed_equation Sigma Gamma registry E_type T_type a_type V_type h_type formed)
    as (coordinate_type & equation_type).
  set (later := ChiLeftInverse.left_fields variance side E V (thenm V T E h a)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [m;z;t;W]
    (gen L 0) T (gen L 1) body coordinate equation registry) as naturality.
  cbv zeta in naturality. rewrite shape in naturality.
  destruct widths as (size & mor). rewrite size, mor in naturality.
  pose proof (naturality (identity_chi_left_operations variance side E V (thenm V T E h a)) signed
    fields L_type T_type projection_type point_F point_G
    (ChiLeftRestrictionNaturality.body_typed Sigma Gamma variance side E T a V h registry
      E_type T_type a_type V_type h_type formed) coordinate_type equation_type) as comparison.
  fold (chi_left_restriction_coordinate_naturality W t z m) in comparison.
  assert (generators : gens J = [gen J 3;gen J 2;gen J 1;gen J 0]) by (unfold gens; now rewrite size).
  unfold chi_left_restriction_coordinate_naturality_type; cbv zeta.
  rewrite ChiLeftRestrictionNaturality.body_at, coordinate_at, equation_at in comparison.
  rewrite generators in comparison.
  rewrite ChiLeftRestrictionNaturality.body_at, coordinate_at, equation_at in comparison.
  exact comparison.
Qed.
End Restriction.
