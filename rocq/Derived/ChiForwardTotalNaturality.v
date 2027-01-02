From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationUnaryWhiskering
  NamedTermSubstitution PasteSubstitution Presupposition ProductProjectionTyping PullbackLiftTotalArrow
  SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations FibrationSubstitution JudgmentPresentations
  LiftCarrierFormation RecordedSignatureSyntax RecordedSourceActions RenamingSound ResidualFormation
  ResultTypeFormation RuleWidths SourceSubstitution TypedRenaming LiftRenaming FamilyPullbackCommaTyping
  FamilyPullbackLifts FibrationCommaFormation ContractionReflexivityTyping CylinderEvaluationPostcomposition
  FibrationPremiseTyping PullbackConeComparison PullbackEndpointProjectionPasting.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityCancellation
  ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionLast ChiRightConeLiftEquality
  ChiRightConeTopChange ChiRightPrefixTransportTyping ChiForwardNaturality ChiLeftRestriction
  ChiRestrictionCoordinates ChiRestrictionTermSubstitution ChiRightCoordinate ChiRightConeTyping
  ChiRightRestriction ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange
  FibrationCommaTyping LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations
  LastRelativeMapNaturality ChiLeftInverse LastMapNaturalitySubstitution ChiPullbackSection
  ChiCoordinateEdgePasting ChiCoordinateRouteCongruence ChiLeftCanonicalCoordinate ChiLeftCoordinates
  ChiRightCoordinatePostcomposition RelativeMapPathEquations ChiRightCarrierProjections.
From Stdlib Require Import List Lia.

From CaTTExp.Derived Require Import ChiRightCarrierCoordinateSelector ChiRightRestrictionTotalCoordinate.

Section ChiForwardCoordinateNaturalityProofs.
(* Project the naturality of the forward χ carrier map to its total coordinate. *)
Import ListNotations.
Local Abbreviation v := var.

Section Forward.
Context (variance : sign) (side : side) (E X p T u a ell : tm).
Local Definition forward_left_signature := Lsg variance side T E a.
Local Definition R_of_forward_restriction := Rsg variance side E X p T u a ell.
Local Definition frame_of_forward_restriction := sg_ctx (entries forward_left_signature).
Local Definition body_of_forward_restriction := ChiForwardNaturality.chi_forward_body variance side E X p T u a ell.

Local Definition point_coordinate_of_forward_restriction W t z m :=
  let args := chi_cone_arguments variance side E X p T u a ell W t z m in
  right_total_beta variance side E X p T u a ell W t z (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).
Local Definition body_equation_of_forward_restriction :=
  let w := wk 4 in
  let args := chi_cone_arguments variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (v 3) (v 2) (v 1) (v 0) in
  right_total_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (v 3) (v 2) (v 1) (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).

Local Definition chi_total_coordinate :=
  point_coordinate_of_forward_restriction (gen forward_left_signature 0) (gen forward_left_signature 1)
    (gen forward_left_signature 2) (gen forward_left_signature 3).

Local Lemma coordinate_variable_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame_of_forward_restriction ++ Gamma)) ->
  derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (v 1) (mapT (v 3) (wk 4 E))).
Proof.
  intro context. replace (wk 4 E) with (wk 2 (wk 2 E)) by now rewrite wk_add.
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (v 1) (wk_ty 2 (mapT (v 1) (wk 2 E))))).
  apply variable_derivable; [exact context|]. unfold frame_of_forward_restriction, forward_left_signature. now rewrite ChiSourceChange.left_chi_shape.
Qed.

Local Lemma point_equation_typed_of_forward_restriction Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_ctx (frame_of_forward_restriction ++ Gamma)) ->
  derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) body_equation_of_forward_restriction
    (eqm (v 3) (wk 4 E) (thenm (v 3) (wk 4 (gen R_of_forward_restriction 0)) (wk 4 E) body_of_forward_restriction (wk 4 (gen R_of_forward_restriction 2))) (v 1))).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type context.
  pose proof (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type context) as lifted.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame_of_forward_restriction E star registry context E_type) as T_frame.
  assert (width : length frame_of_forward_restriction = 4) by (unfold frame_of_forward_restriction, forward_left_signature; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  rewrite width in T_frame.
  set (Rw := Rsg variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)).
  assert (image : wk_sg 4 R_of_forward_restriction = Rw).
  { unfold R_of_forward_restriction, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) body_of_forward_restriction (mapT (v 3) (gen (wk_sg 4 R_of_forward_restriction) 0)))) in lifted.
  rewrite image in lifted.
  set (fields := chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
    (v 3) (v 2) (v 1) (v 0)).
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (lft Rw fields 0) (mapT (v 3) (gen Rw 0)))) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
  change (wk 4 (gen R_of_forward_restriction 0)) with (gen (wk_sg 4 R_of_forward_restriction) 0).
  change (wk 4 (gen R_of_forward_restriction 2)) with (gen (wk_sg 4 R_of_forward_restriction) 2).
  rewrite image.
  exact (right_total_beta_typed variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a)
    (wk 4 ell) Sigma (frame_of_forward_restriction ++ Gamma) (v 3) (v 2) (v 1) (nth 2 fields (v 0)) (nth 1 fields (v 0))
    (nth 0 fields (v 0)) registry T_frame signature args).
Qed.

Local Lemma body_equation_at_of_forward_restriction W t z m :
  body_equation_of_forward_restriction[! [m; z; t; W]] = point_coordinate_of_forward_restriction W t z m.
Proof.
  set (args := [m; z; t; W]).
  set (sigma := at_ args).
  unfold body_equation_of_forward_restriction, point_coordinate_of_forward_restriction. fold sigma.
  rewrite ChiRightCarrierCoordinateSelector.right_total_beta_substitution. unfold sigma.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  assert (matched : forall j, j < 3 ->
    sub sigma (nth j
        (chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
          (v 3) (v 2) (v 1) (v 0)) (v 0)) =
      nth j (chi_cone_arguments variance side E X p T u a ell W t z m) (v 0)).
    { intros j inside.
      rewrite sub_nth_inside by (unfold chi_cone_arguments; simpl; lia).
      rewrite chi_cone_arguments_substitution. unfold sigma.
      now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  rewrite !matched by lia. reflexivity.
Qed.

Definition chi_left_lift_total_naturality W t z m :=
  natural_last_map_equation forward_left_signature [m; z; t; W] (gen R_of_forward_restriction 0) E (gen R_of_forward_restriction 2) body_of_forward_restriction (v 1) body_equation_of_forward_restriction (gens forward_left_signature) (lifts forward_left_signature [m; z; t; W] 4).

Definition chi_left_lift_total_naturality_type W t z m :=
  relative_map_equation_naturality_type W (gen forward_left_signature 0) (gen R_of_forward_restriction 0) E (lft forward_left_signature [m; z; t; W] 0) (gen R_of_forward_restriction 2)
    (chi_cone_lift variance side E X p T u a ell W t z m) (chi variance side E X p T u a ell)
    z (gen forward_left_signature 2) (point_coordinate_of_forward_restriction W t z m) chi_total_coordinate
    (chi_left_lift_naturality variance side E X p T u a ell W t z m)
    (natural_last_map forward_left_signature [m; z; t; W] (gens forward_left_signature) (lifts forward_left_signature [m; z; t; W] 4) E (v 1)).

Theorem chi_left_lift_total_naturality_typed Sigma Gamma W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_args Gamma [m; z; t; W] frame_of_forward_restriction) ->
  derivable Sigma (j_tm Gamma (chi_left_lift_total_naturality W t z m) (chi_left_lift_total_naturality_type W t z m)).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type fields.
  destruct (read_left_cone Sigma Gamma variance side E T a W t z m fields) as (W_type & t_type & z_type & m_type).
  pose proof (lax_comma_signature_formed Sigma Gamma variance side T E a registry T_type E_type a_type) as signed.
  change (signature_over Sigma Gamma Last (entries forward_left_signature)) in signed.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries forward_left_signature)) signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type) as (R_signed & _).
  pose proof (ChiRightCarrierCoordinateSelector.selected_projection_typed false variance side E X p T u a ell Sigma Gamma R_signed) as projection.
  pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p T u a ell W t z m registry
    E_type X_type p_type T_type u_type a_type ell_type W_type t_type z_type m_type) as point.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R_of_forward_restriction 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & R_type & _).
  set (later := ChiLeftInverse.left_fields variance side E T a).
  pose proof (ChiLeftInverse.left_carrier_shape variance side E T a) as L_shape.
  unfold identity_chi_left in L_shape.
  fold later forward_left_signature in L_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [m; z; t; W]
    (gen R_of_forward_restriction 0) E (gen R_of_forward_restriction 2) body_of_forward_restriction (v 1) body_equation_of_forward_restriction registry) as naturality.
  cbv zeta in naturality. rewrite L_shape in naturality.
  assert (width : sg_size forward_left_signature = 4) by (unfold forward_left_signature; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor_width : sg_mor forward_left_signature = 4) by (unfold forward_left_signature; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width, mor_width in naturality.
  assert (source_F : derivable Sigma (j_tm Gamma (body_of_forward_restriction[! [m; z; t; W]]) (mapT W (gen R_of_forward_restriction 0)))).
  { unfold body_of_forward_restriction. now rewrite ChiForwardNaturality.chi_forward_body_at. }
  pose proof (naturality (identity_chi_left_operations variance side E T a) signed fields R_type E_type projection
    source_F z_type (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
      E_type X_type p_type T_type u_type a_type ell_type context)
    (coordinate_variable_typed Sigma Gamma context) (point_equation_typed_of_forward_restriction Sigma Gamma registry
      E_type X_type p_type T_type u_type a_type ell_type context)) as comparison.
  assert (generators : gens forward_left_signature = [gen forward_left_signature 3; gen forward_left_signature 2; gen forward_left_signature 1; gen forward_left_signature 0]) by (unfold gens; now rewrite width).
  fold (chi_left_lift_total_naturality W t z m) in comparison.
  assert (F_source : body_of_forward_restriction[! [m; z; t; W]] = chi_cone_lift variance side E X p T u a ell W t z m)
    by apply ChiForwardNaturality.chi_forward_body_at.
  assert (F_target : body_of_forward_restriction[! gens forward_left_signature] = chi variance side E X p T u a ell).
  { unfold body_of_forward_restriction. rewrite generators, ChiForwardNaturality.chi_forward_body_at. reflexivity. }
  assert (G_target : (v 1)[! gens forward_left_signature] = gen forward_left_signature 2) by (rewrite generators; reflexivity).
  assert (t_source : (v 1)[! [m; z; t; W]] = z) by reflexivity.
  assert (e_target : body_equation_of_forward_restriction[! gens forward_left_signature] = chi_total_coordinate).
  { rewrite generators, body_equation_at_of_forward_restriction. reflexivity. }
  rewrite F_source, F_target, t_source, G_target, body_equation_at_of_forward_restriction, e_target in comparison.
  exact comparison.
Qed.
End Forward.
End ChiForwardCoordinateNaturalityProofs.
