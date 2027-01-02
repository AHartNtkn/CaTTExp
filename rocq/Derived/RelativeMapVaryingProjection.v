(* Naturality of a projected map path with a varying comparison target. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition EqualityTelescopeFormation LiftArrowTransformEquations PasteSubstitution
  Presupposition RecordedSourceActions RenamingSound RenamingSyntax ResidualFormation ProductProjectionTyping PullbackConeBaseNaturality PullbackConeCenterComputation PullbackConeComparison
  PullbackEndpointProjectionPasting ResultTypeFormation SphereBridgeTyping SourceSubstitution SubstitutionJudgment TermFormation UnaryPathAlgebra.
From CaTTExp.Derived Require Import EqualityMapCongruence OrdinaryContractionFrameComputation.
Import ListNotations.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Definition chain := cylinder_endpoint_chain.

Definition map_varying_projection_type W R V p f F z Z eta theta h k :=
  eqq W V (thenm W R V f p) Z
    (chain W V (thenm W R V f p) (thenm W R V F p) Z (post W R V p f F h) theta)
    (chain W V (thenm W R V f p) z Z eta k).

Local Lemma map_varying_projection_type_substitution sigma W R V p f F z Z eta theta h k :
  sub_ty sigma (map_varying_projection_type W R V p f F z Z eta theta h k) =
  map_varying_projection_type (sub sigma W) (sub sigma R) (sub sigma V) (sub sigma p) (sub sigma f) (sub sigma F)
    (sub sigma z) (sub sigma Z) (sub sigma eta) (sub sigma theta) (sub sigma h) (sub sigma k).
Proof.
  unfold map_varying_projection_type, chain, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq, !subst_glue, !subst_mH. cbn [sub_args map].
  now rewrite !subst_thenm, PullbackConeBaseNaturality.unary_post_path_substitution.
Qed.

Section Varying.
Context (g : nat) (W R V : tm) (A : ty) (p f z eta x F Z theta center target_center : tm).
Local Definition E := ePt true g A x.
Local Definition point := equality_path_point g A x.
Local Definition action_type := eqm (wk 2 W) (wk 2 R) (wk 2 f) F.
Local Definition target_type := eqm (wk 2 W) (wk 2 V) (wk 2 z) Z.
Local Definition action y r := con (ordinary_motive E) action_type center [r;y].
Local Definition target_action y r := con (ordinary_motive E) target_type target_center [r;y].
Local Definition action_beta := conb (ordinary_motive E) action_type center.
Local Definition target_beta := conb (ordinary_motive E) target_type target_center.
Local Definition path_at_frame := ordinary_contraction_in_frame E action_type center.
Local Definition target_at_frame := ordinary_contraction_in_frame E target_type target_center.
Local Definition motive := map_varying_projection_type (wk 2 W) (wk 2 R) (wk 2 V) (wk 2 p) (wk 2 f)
  F (wk 2 z) Z (wk 2 eta) theta path_at_frame target_at_frame.
Local Definition refl_input := refl_at g A x.
Local Definition at_point := action x refl_input.
Local Definition at_target_point := target_action x refl_input.
Local Definition F_point := F[! point].
Local Definition Z_point := Z[! point].
Local Definition theta_point := theta[! point].
Local Definition from := thenm W R V f p.
Local Definition into := thenm W R V F_point p.
Local Definition post_beta := PullbackConeCenterComputation.post_equation W R V p f F_point at_point center action_beta.
Local Definition lhs q := chain W V from into Z_point (post W R V p f F_point q) theta_point.
Local Definition rhs q := chain W V from z Z_point eta q.
Local Definition lhs_beta := unary_path_head_congruence W V from into Z_point (post W R V p f F_point at_point)
  (post W R V p f F_point center) theta_point post_beta.
Local Definition rhs_beta_back := unary_path_comparison_reverse W V z Z_point at_target_point target_center target_beta.
Local Definition rhs_beta := unary_path_tail_congruence W V from z Z_point eta target_center at_target_point rhs_beta_back.
Local Definition compare := PullbackConeComparison.square_chain W V from Z_point.
Local Definition motive_point h :=
  compare (lhs at_point) (rhs target_center) (rhs at_target_point)
    (compare (lhs at_point) (lhs center) (rhs target_center) lhs_beta h) rhs_beta.

Definition equality_contraction_varying_projection comparison y r :=
  con (ordinary_motive E) motive (motive_point comparison) [r;y].

Local Lemma action_type_instance y r :
  action_type[^ [r;y]] = eqm W R f (F[! [r;y]]).
Proof.
  unfold action_type. rewrite subst_eqm. change 2 with (length [r;y]) at 1 2 3.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma target_type_instance y r :
  target_type[^ [r;y]] = eqm W V z (Z[! [r;y]]).
Proof.
  unfold target_type. rewrite subst_eqm. change 2 with (length [r;y]) at 1 2 3.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma motive_instance y r :
  motive[^ [r;y]] =
  map_varying_projection_type W R V p f (F[! [r;y]]) z (Z[! [r;y]]) eta (theta[! [r;y]])
    (action y r) (target_action y r).
Proof.
  unfold motive. rewrite map_varying_projection_type_substitution.
  change 2 with (length [r;y]) at 1 2 3 4 5 6.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold path_at_frame, target_at_frame, action, target_action.
  now rewrite !instantiate_ordinary_contraction_in_frame by reflexivity.
Qed.

Theorem equality_contraction_varying_projection_typed Σ Γ comparison y r :
  definitions_ok Σ -> derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  side_holds (s_gap Eq g A) -> derivable Σ (j_tm Γ r (equality_path_type true g A x y)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ p (mapT R V)) ->
  derivable Σ (j_tm Γ f (mapT W R)) -> derivable Σ (j_tm Γ z (mapT W V)) ->
  derivable Σ (j_tm Γ eta (eqm W V from z)) ->
  let D := equality_path_frame true g A x ++ Γ in
  derivable Σ (j_tm D F (mapT (wk 2 W) (wk 2 R))) ->
  derivable Σ (j_tm D Z (mapT (wk 2 W) (wk 2 V))) ->
  derivable Σ (j_tm D theta (eqm (wk 2 W) (wk 2 V)
    (thenm (wk 2 W) (wk 2 R) (wk 2 V) F (wk 2 p)) Z)) ->
  derivable Σ (j_tm Γ center (eqm W R f F_point)) ->
  derivable Σ (j_tm Γ target_center (eqm W V z Z_point)) ->
  derivable Σ (j_tm Γ comparison (map_varying_projection_type W R V p f F_point z Z_point eta theta_point center target_center)) ->
  derivable Σ (j_tm Γ (equality_contraction_varying_projection comparison y r)
    (map_varying_projection_type W R V p f (F[! [r;y]]) z (Z[! [r;y]]) eta (theta[! [r;y]])
      (action y r) (target_action y r))).
Proof.
  intros checked A_type x_type y_type gap r_type W_type R_type V_type p_type f_type z_type eta_type
    Delta F_type Z_type theta_type center_type target_center_type comparison_type.
  pose proof (equality_path_contraction Σ Γ true g A x A_type x_type gap) as contract.
  pose proof (term_context _ _ _ _ F_type) as frame.
  set (D := equality_path_frame true g A x).
  pose proof (fun t B typed => weaken_typed_term_aligned Σ Γ D t B checked frame typed) as weaken.
  change (length D) with 2 in weaken.
  assert (action_formed : derivable Σ (j_ty Delta action_type)).
  { apply equality_type_formation_at_last_gap; [|exact (weaken _ _ f_type)|exact F_type].
    apply maps_formation_iff. split; [exact frame|]. split; [exact (weaken _ _ R_type)|constructor; [exact (weaken _ _ W_type)|constructor]]. }
  assert (target_formed : derivable Σ (j_ty Delta target_type)).
  { apply equality_type_formation_at_last_gap; [|exact (weaken _ _ z_type)|exact Z_type].
    apply maps_formation_iff. split; [exact frame|]. split; [exact (weaken _ _ V_type)|constructor; [exact (weaken _ _ W_type)|constructor]]. }
  assert (center_raw : derivable Σ (j_tm Γ center (action_type[^ point]))).
  { unfold point, equality_path_point. now rewrite action_type_instance. }
  assert (target_center_raw : derivable Σ (j_tm Γ target_center (target_type[^ point]))).
  { unfold point, equality_path_point. now rewrite target_type_instance. }
  pose proof (equality_path_beta_typed Σ Γ true g A x action_type center A_type x_type gap
    action_formed ltac:(discriminate) center_raw) as beta_t.
  pose proof (equality_path_beta_typed Σ Γ true g A x target_type target_center A_type x_type gap
    target_formed ltac:(discriminate) target_center_raw) as target_beta_t.
  pose proof (ordinary_contraction_in_frame_typed Σ Γ E D point action_type center
    checked contract frame beta_t) as framed.
  pose proof (ordinary_contraction_in_frame_typed Σ Γ E D point target_type target_center
    checked contract frame target_beta_t) as target_framed.
  assert (motive_t : derivable Σ (j_ty Delta motive)).
  { unfold motive, map_varying_projection_type.
    pose proof (thenm_typed _ _ _ _ _ _ _ (weaken _ _ W_type) (weaken _ _ R_type) (weaken _ _ V_type)
      (weaken _ _ f_type) (weaken _ _ p_type)) as source_post_t.
    pose proof (thenm_typed _ _ _ _ _ _ _ (weaken _ _ W_type) (weaken _ _ R_type) (weaken _ _ V_type)
      F_type (weaken _ _ p_type)) as destination_post_t.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked (weaken _ _ W_type) (weaken _ _ R_type)
      (weaken _ _ V_type) (weaken _ _ f_type) F_type framed (weaken _ _ p_type)) as posted_t.
    pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ (weaken _ _ W_type) (weaken _ _ V_type)
      source_post_t destination_post_t Z_type posted_t theta_type) as lhs_t.
    pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ (weaken _ _ W_type) (weaken _ _ V_type)
      source_post_t (weaken _ _ z_type) Z_type (weaken _ _ eta_type) target_framed) as rhs_t.
    apply equality_type_formation_at_last_gap; [|exact lhs_t|exact rhs_t].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked lhs_t)). }
  assert (args : derivable Σ (j_args Γ point D)).
  { apply equality_path_arguments; [exact x_type|].
    apply (refl_at_typed Σ Γ g A x x).
    exact (reflexivity_cell_formation Σ Γ Eq g A x x A_type x_type x_type gap). }
  pose proof (substitute_relative_term Σ Γ D point F _ checked args F_type) as Fp_t.
  pose proof (substitute_relative_term Σ Γ D point Z _ checked args Z_type) as Zp_t.
  change (derivable Σ (j_tm Γ F_point (mapT ((wk 2 W)[! point]) ((wk 2 R)[! point])))) in Fp_t.
  change (derivable Σ (j_tm Γ Z_point (mapT ((wk 2 W)[! point]) ((wk 2 V)[! point])))) in Zp_t.
  change 2 with (length point) in Fp_t,Zp_t.
  rewrite !SourceSubstitution.subst_args_cancel_wk in Fp_t,Zp_t.
  pose proof (substitute_relative_term Σ Γ D point theta _ checked args theta_type) as theta_p_t.
  rewrite subst_eqm, subst_thenm in theta_p_t. change 2 with (length point) in theta_p_t.
  rewrite !SourceSubstitution.subst_args_cancel_wk in theta_p_t.
  fold F_point Z_point theta_point in theta_p_t.
  unfold point, equality_path_point in beta_t,target_beta_t.
  rewrite action_type_instance in beta_t. rewrite target_type_instance in target_beta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_t)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (_ & at_point_t & _ & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked target_beta_t)) as target_beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_beta_formed) as (_ & at_target_point_t & _ & _).
  pose proof (PullbackConeCenterComputation.post_equation_typed Σ Γ W R V p f F_point at_point center action_beta
    W_type R_type V_type p_type f_type Fp_t at_point_t center_type beta_t) as posted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked posted)) as posted_formed.
  apply typed_cell_endpoints in posted_formed as [posted_ap posted_center].
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type R_type V_type f_type p_type) as from_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type R_type V_type Fp_t p_type) as into_t.
  pose proof (unary_path_head_congruence_typed Σ Γ W V from into Z_point _ _ _ _
    W_type V_type from_t into_t Zp_t posted_ap posted_center theta_p_t posted) as lhs_beta_t.
  pose proof (unary_path_comparison_reverse_typed Σ Γ W V z Z_point _ _ _
    W_type V_type z_type Zp_t at_target_point_t target_center_type target_beta_t) as rhs_beta_back_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W V from z Z_point eta _ _ _
    W_type V_type from_t z_type Zp_t eta_type target_center_type at_target_point_t rhs_beta_back_t) as rhs_beta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lhs_beta_t)) as lhs_formed.
  apply typed_cell_endpoints in lhs_formed as [lhs_ap_t lhs_center_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rhs_beta_t)) as rhs_formed.
  apply typed_cell_endpoints in rhs_formed as [rhs_center_t rhs_ap_t].
  assert (point_t : derivable Σ (j_tm Γ (motive_point comparison) (motive[^ point]))).
  { unfold point, equality_path_point. rewrite motive_instance.
    pose proof (PullbackConeComparison.square_chain_typed Σ Γ W V from Z_point _ _ _ _ _
      W_type V_type from_t Zp_t lhs_ap_t lhs_center_t rhs_center_t lhs_beta_t comparison_type) as earlier.
    exact (PullbackConeComparison.square_chain_typed Σ Γ W V from Z_point _ _ _ _ _
      W_type V_type from_t Zp_t lhs_ap_t rhs_center_t rhs_ap_t earlier rhs_beta_t). }
  rewrite <- motive_instance. unfold equality_contraction_varying_projection, E.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End Varying.
