(* A map-valued path respects a relative equation with a fixed projection. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution Presupposition ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation
  EqualityTelescopeFormation LiftArrowTransformEquations PasteSubstitution ProductProjectionTyping PullbackConeCenterComputation PullbackConeComparison RecordedSourceActions PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation RunSound SourceSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiPostMapPasting EqualityMapCongruence OrdinaryContractionFrameComputation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post_path := PullbackEndpointProjectionPasting.post_path.

Definition map_path_projection_type W R T p f0 f1 z e0 e1 path :=
  eqq W T (thenm W R T f0 p) z
    (cylinder_endpoint_chain W T (thenm W R T f0 p) (thenm W R T f1 p) z (post_path W R T p f0 f1 path) e1) e0.

Local Lemma map_path_projection_type_substitution sigma W R T p f0 f1 z e0 e1 path :
  sub_ty sigma (map_path_projection_type W R T p f0 f1 z e0 e1 path) =
  map_path_projection_type (sub sigma W) (sub sigma R) (sub sigma T) (sub sigma p)
    (sub sigma f0) (sub sigma f1) (sub sigma z) (sub sigma e0) (sub sigma e1) (sub sigma path).
Proof.
  unfold map_path_projection_type, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq, subst_glue, subst_mH. cbn [sub_args map].
  now rewrite !subst_thenm, PullbackConeBaseNaturality.unary_post_path_substitution.
Qed.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 6);
   eqm (v 0) (v 1) (v 4) (v 5)].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma map_path_projection_type_formed Sigma Gamma W R T p f0 f1 z e0 e1 path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma f0 (mapT W R)) -> derivable Sigma (j_tm Gamma f1 (mapT W R)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W T (thenm W R T f0 p) z)) ->
  derivable Sigma (j_tm Gamma e1 (eqm W T (thenm W R T f1 p) z)) ->
  derivable Sigma (j_tm Gamma path (eqm W R f0 f1)) ->
  derivable Sigma (j_ty Gamma (map_path_projection_type W R T p f0 f1 z e0 e1 path)).
Proof.
  intros registry W_type R_type T_type p_type f0_type f1_type z_type e0_type e1_type path_type.
  set (D := tel_ctx parameters).
  set (C := map_path_projection_type (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [path; e1; e0; z; f1; f0; p; T; R; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity. }
  assert (actual : derivable Sigma (j_sub Gamma args D)).
  { apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (CompleteSubstitution.substitute_complete_type Sigma registry D Gamma args C actual formed) as instance.
  unfold C in instance. rewrite map_path_projection_type_substitution in instance. exact instance.
Qed.


Local Definition identity_parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 5)].

Definition map_path_projection_reflexivity W R T p f z e :=
  gencoh identity_parameters (map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 4)
    (v 5) (v 6) (v 6) (refl_at 1 (mapT (v 0) (v 1)) (v 4))) [W; R; T; p; f; z; e].

Lemma map_path_projection_reflexivity_typed Sigma Gamma W R T p f z e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma f (mapT W R)) -> derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (eqm W T (thenm W R T f p) z)) ->
  derivable Sigma (j_tm Gamma (map_path_projection_reflexivity W R T p f z e)
    (map_path_projection_type W R T p f f z e e (refl_at 1 (mapT W R) f))).
Proof.
  intros W_type R_type T_type p_type f_type z_type e_type.
  set (D := tel_ctx identity_parameters).
  set (C := map_path_projection_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 2) (v 1) (v 0) (v 0)
    (refl_at 1 (mapT (v 6) (v 5)) (v 2))).
  set (args := [e; z; f; p; T; R; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 23). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Eliminate.
Context (g : nat) (W R T : tm) (A : ty) (p f z eta x F theta center : tm).
Local Definition E := ePt true g A x.
Local Definition point := equality_path_point g A x.
Local Definition action_motive := eqm (wk 2 W) (wk 2 R) (wk 2 f) F.
Local Definition action y r := con (ordinary_motive E) action_motive center [r; y].
Local Definition beta := conb (ordinary_motive E) action_motive center.
Local Definition path_at_frame := ordinary_contraction_in_frame E action_motive center.
Local Definition motive := map_path_projection_type (wk 2 W) (wk 2 R) (wk 2 T) (wk 2 p)
  (wk 2 f) F (wk 2 z) (wk 2 eta) theta path_at_frame.
Local Definition at_point := action x (refl_at g A x).
Local Definition F_point := F[! point].
Local Definition theta_point := theta[! point].
Local Definition route q := cylinder_endpoint_chain W T (thenm W R T f p) (thenm W R T F_point p) z
  (post_path W R T p f F_point q) theta_point.
Local Definition projected_beta := PullbackConeCenterComputation.post_equation W R T p f F_point at_point center beta.
Local Definition pasted_beta := chi_map_paste_congruence W T (thenm W R T f p) (thenm W R T F_point p) z
  (post_path W R T p f F_point at_point) (post_path W R T p f F_point center) theta_point theta_point projected_beta
  (reflT (eqm W T (thenm W R T F_point p) z) theta_point).
Local Definition motive_point comparison :=
  PullbackConeComparison.square_chain W T (thenm W R T f p) z (route at_point) (route center) eta pasted_beta comparison.

Definition equality_contraction_projection comparison y r :=
  con (ordinary_motive E) motive (motive_point comparison) [r; y].

Local Lemma action_motive_instance y r : action_motive[^ [r; y]] = eqm W R f (F[! [r; y]]).
Proof.
  unfold action_motive. rewrite subst_eqm. change 2 with (length [r; y]) at 1 2 3.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma motive_instance y r :
  motive[^ [r; y]] =
  map_path_projection_type W R T p f (F[! [r; y]]) z eta (theta[! [r; y]]) (action y r).
Proof.
  unfold motive. rewrite map_path_projection_type_substitution.
  change 2 with (length [r; y]) at 1 2 3 4 5 6.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold path_at_frame, action. now rewrite instantiate_ordinary_contraction_in_frame by reflexivity.
Qed.

Theorem equality_contraction_projection_typed Sigma Gamma comparison y r :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  side_holds (s_gap Eq g A) -> derivable Sigma (j_tm Gamma r (equality_path_type true g A x y)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma f (mapT W R)) -> derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma eta (eqm W T (thenm W R T f p) z)) ->
  let D := equality_path_frame true g A x ++ Gamma in
  derivable Sigma (j_tm D F (mapT (wk 2 W) (wk 2 R))) ->
  derivable Sigma (j_tm D theta (eqm (wk 2 W) (wk 2 T)
    (thenm (wk 2 W) (wk 2 R) (wk 2 T) F (wk 2 p)) (wk 2 z))) ->
  derivable Sigma (j_tm Gamma center (eqm W R f F_point)) ->
  derivable Sigma (j_tm Gamma comparison (map_path_projection_type W R T p f F_point z eta theta_point center)) ->
  derivable Sigma (j_tm Gamma (equality_contraction_projection comparison y r)
    (map_path_projection_type W R T p f (F[! [r; y]]) z eta (theta[! [r; y]]) (action y r))).
Proof.
  intros checked A_type x_type y_type gap r_type W_type R_type T_type p_type f_type z_type eta_type
    Delta F_type theta_type center_type comparison_type.
  pose proof (equality_path_contraction Sigma Gamma true g A x A_type x_type gap) as contract.
  pose proof (term_context _ _ _ _ F_type) as frame.
  set (D := equality_path_frame true g A x).
  pose proof (fun t B typed => weaken_typed_term_aligned Sigma Gamma D t B checked frame typed) as weaken.
  change (length D) with 2 in weaken.
  assert (action_type : derivable Sigma (j_ty Delta action_motive)).
  { apply equality_type_formation_at_last_gap; [|exact (weaken _ _ f_type)|exact F_type].
    apply maps_formation_iff. split; [exact frame|]. split; [exact (weaken _ _ R_type)|constructor; [exact (weaken _ _ W_type)|constructor]]. }
  assert (center_raw : derivable Sigma (j_tm Gamma center (action_motive[^ point]))).
  { unfold point, equality_path_point. now rewrite action_motive_instance. }
  pose proof (equality_path_beta_typed Sigma Gamma true g A x action_motive center A_type x_type gap
    action_type ltac:(discriminate) center_raw) as beta_type.
  pose proof (ordinary_contraction_in_frame_typed Sigma Gamma E D point action_motive center
    checked contract frame beta_type) as framed.
  pose proof (map_path_projection_type_formed Sigma Delta (wk 2 W) (wk 2 R) (wk 2 T)
    (wk 2 p) (wk 2 f) F (wk 2 z) (wk 2 eta) theta path_at_frame checked
    (weaken _ _ W_type) (weaken _ _ R_type) (weaken _ _ T_type) (weaken _ _ p_type)
    (weaken _ _ f_type) F_type (weaken _ _ z_type) (weaken _ _ eta_type) theta_type framed) as formed.
  assert (args : derivable Sigma (j_args Gamma point D)).
  { apply equality_path_arguments; [exact x_type|].
    apply (refl_at_typed Sigma Gamma g A x x).
    exact (reflexivity_cell_formation Sigma Gamma Eq g A x x A_type x_type x_type gap). }
  pose proof (substitute_relative_term Sigma Gamma D point F _ checked args F_type) as Fp_type.
  change (derivable Sigma (j_tm Gamma F[! point] (mapT ((wk 2 W)[! point]) ((wk 2 R)[! point])))) in Fp_type.
  change 2 with (length point) in Fp_type.
  rewrite !SourceSubstitution.subst_args_cancel_wk in Fp_type.
  pose proof (substitute_relative_term Sigma Gamma D point theta _ checked args theta_type) as theta_p_type.
  rewrite subst_eqm, subst_thenm in theta_p_type. change 2 with (length point) in theta_p_type.
  rewrite !SourceSubstitution.subst_args_cancel_wk in theta_p_type.
  fold F_point theta_point in theta_p_type.
  unfold point, equality_path_point in beta_type. rewrite action_motive_instance in beta_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (_ & at_point_type & _ & _).
  pose proof (PullbackConeCenterComputation.post_equation_typed Sigma Gamma W R T p f F_point at_point center beta
    W_type R_type T_type p_type f_type Fp_type at_point_type center_type beta_type) as projected.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked projected)) as projected_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projected_formed) as (_ & left_post & right_post & _).
  pose proof (thenm_typed Sigma Gamma W R T f p W_type R_type T_type f_type p_type) as post_f_type.
  pose proof (thenm_typed Sigma Gamma W R T F_point p W_type R_type T_type Fp_type p_type) as post_Fp_type.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (thenm W R T f p) (thenm W R T F_point p) z
    (post_path W R T p f F_point at_point) (post_path W R T p f F_point center) theta_point theta_point projected_beta
    (reflT (eqm W T (thenm W R T F_point p) z) theta_point) W_type T_type post_f_type post_Fp_type z_type
    left_post right_post theta_p_type theta_p_type projected
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T (thenm W R T F_point p) z theta_point checked theta_p_type))
    as pasted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pasted)) as pasted_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ pasted_formed) as (_ & route_before & route_after & _).
  assert (point_comparison : derivable Sigma (j_tm Gamma (motive_point comparison) (motive[^ point]))).
  { unfold point, equality_path_point. rewrite motive_instance.
    exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T (thenm W R T f p) z
      (route at_point) (route center) eta pasted_beta comparison W_type T_type post_f_type z_type
      route_before route_after eta_type pasted comparison_type). }
  rewrite <- motive_instance. unfold equality_contraction_projection, E.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End Eliminate.

Section MapPath.
Context (g : nat) (W R T : tm) (A : ty) (p F z theta x : tm).
Local Definition source := F[! [x]].
Local Definition source_equation := theta[! [x]].
Local Definition center := refl_at 1 (mapT W R) source.

Definition map_path_projection_naturality y r :=
  equality_contraction_projection g W R T A p source z source_equation x (wk 1 F) (wk 1 theta) center
    (map_path_projection_reflexivity W R T p source z source_equation) y r.

Local Lemma bound_term_instance q r y : (wk 1 q)[! [r; y]] = q[! [y]].
Proof. rewrite substitute_weakened_morphism_term. reflexivity. Qed.

Theorem map_path_projection_naturality_typed Sigma Gamma y r :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  side_holds (s_gap Eq g A) -> derivable Sigma (j_tm Gamma r (equality_path_type true g A x y)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 (mapT W R))) ->
  derivable Sigma (j_tm (A :: Gamma) theta
    (eqm (wk 1 W) (wk 1 T) (thenm (wk 1 W) (wk 1 R) (wk 1 T) F (wk 1 p)) (wk 1 z))) ->
  derivable Sigma (j_tm Gamma (map_path_projection_naturality y r)
    (map_path_projection_type W R T p source (F[! [y]]) z source_equation (theta[! [y]])
      (map_path_congruence true g W R A F x y r))).
Proof.
  intros checked A_type x_type y_type gap r_type W_type R_type T_type p_type z_type F_type theta_type.
  pose proof (substitute_bound_term Sigma Gamma A _ F x checked x_type F_type) as source_F.
  change (derivable Sigma (j_tm Gamma source (mapT ((wk 1 W)[! [x]]) ((wk 1 R)[! [x]])))) in source_F.
  rewrite !SourceSubstitution.subst_args_cancel_wk in source_F.
  pose proof (substitute_bound_term Sigma Gamma A _ theta x checked x_type theta_type) as source_theta.
  rewrite subst_eqm, subst_thenm, !SourceSubstitution.subst_args_cancel_wk in source_theta.
  fold source source_equation in source_theta.
  pose proof (equality_path_contraction Sigma Gamma true g A x A_type x_type gap) as contract.
  destruct (equality_telescope_formation Sigma Gamma true g A x _ _ checked contract) as (frame & _).
  set (head := equality_path_type true g (wk_ty 1 A) (wk 1 x) (v 0)).
  set (D := equality_path_frame true g A x).
  change (derivable Sigma (j_ctx ([head] ++ (A :: Gamma)))) in frame.
  pose proof (weaken_typed_term_aligned Sigma (A :: Gamma) [head] _ _ checked frame F_type) as frame_F.
  pose proof (weaken_typed_term_aligned Sigma (A :: Gamma) [head] _ _ checked frame theta_type) as frame_theta.
  change (derivable Sigma (j_tm (D ++ Gamma) (wk 1 F) (mapT (wk 1 (wk 1 W)) (wk 1 (wk 1 R))))) in frame_F.
  rewrite !wk_add in frame_F.
  change (derivable Sigma (j_tm (D ++ Gamma) (wk 1 theta) (wk_ty 1
    (eqm (wk 1 W) (wk 1 T) (thenm (wk 1 W) (wk 1 R) (wk 1 T) F (wk 1 p)) (wk 1 z))))) in frame_theta.
  unfold wk_ty in frame_theta.
  rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !SourceSubstitution.wk_as_sub, !wk_add in frame_theta.
  assert (center_type : derivable Sigma (j_tm Gamma center (eqm W R source ((wk 1 F)[! equality_path_point g A x])))).
  { unfold equality_path_point. rewrite bound_term_instance. unfold center.
    apply (refl_at_typed Sigma Gamma 1 (mapT W R) source source).
    change (derivable Sigma (j_ty Gamma (eqm W R source source))).
    apply equality_type_formation_at_last_gap; try exact source_F.
    apply maps_formation_iff. split; [exact (type_context _ _ _ A_type)|]. split; [exact R_type|now constructor]. }
  assert (point_comparison : derivable Sigma (j_tm Gamma
    (map_path_projection_reflexivity W R T p source z source_equation)
    (map_path_projection_type W R T p source ((wk 1 F)[! equality_path_point g A x])
      z source_equation ((wk 1 theta)[! equality_path_point g A x]) center))).
  { unfold equality_path_point. rewrite !bound_term_instance.
    exact (map_path_projection_reflexivity_typed Sigma Gamma W R T p source z source_equation
      W_type R_type T_type p_type source_F z_type source_theta). }
  pose proof (equality_contraction_projection_typed g W R T A p source z source_equation x (wk 1 F) (wk 1 theta)
    center Sigma Gamma _ y r checked A_type x_type y_type gap r_type W_type R_type T_type p_type
    source_F z_type source_theta frame_F frame_theta center_type point_comparison) as result.
  cbv zeta in result. unfold action in result. fold (map_path_congruence true g W R A F x y r) in result.
  rewrite !bound_term_instance in result.
  exact result.
Qed.
End MapPath.
