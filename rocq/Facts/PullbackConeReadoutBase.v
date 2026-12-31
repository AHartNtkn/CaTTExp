(* The base projection of the comparison with the cone read from a map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition PastedSquareCancellation Presupposition ProductProjectionTyping
  PullbackConeBaseComparison PullbackConeBaseNaturality PullbackConeReadout PullbackConeComparison PullbackConeUniqueness PullbackConeProjectionBeta
  PullbackEndpointProjectionPasting PullbackFormation PullbackSquareNaturality SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences ResultTypeFormation RunSound
  SourceSubstitution SphereBridgeTyping SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Local Definition refl_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition expected_at_refl_type W S a b h :=
  eqq W S a b (endpoint_projection_expected W S a b b h (reflT (mapT W S) b)) h.
Local Definition expected_at_refl W S a b h :=
  gencoh refl_parameters (expected_at_refl_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W; S; a; b; h].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma expected_at_refl_typed Sigma Gamma W S a b h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma a (mapT W S)) -> derivable Sigma (j_tm Gamma b (mapT W S)) ->
  derivable Sigma (j_tm Gamma h (eqm W S a b)) ->
  derivable Sigma (j_tm Gamma (expected_at_refl W S a b h) (expected_at_refl_type W S a b h)).
Proof.
  intros W_type S_type a_type b_type h_type.
  set (D := tel_ctx refl_parameters).
  set (C := expected_at_refl_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h; b; a; S; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Section Readout.
Context (E S X p t W k : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition a := thenm W U E k e.
Local Definition b := thenm W U S k q.
Local Definition z := pullback_cone_readout_square E S X p t W k.
Local Definition cone := pullback_cone_readout E S X p t W k.
Local Definition center_base := thenm W U S cone q.
Local Definition alpha := pullback_cone_readout_comparison E S X p t W k.
Local Definition data := [z; b; a; W].
Local Definition h1 := PullbackConeReadout.h1 E S X p t W k.
Local Definition h2 := PullbackConeReadout.h2 E S X p t W k.
Local Definition cancel := PullbackConeReadout.cancel E S X p t W k.
Local Definition h3 := pullback_cone_square_comparison E S X p t W a b z k h1 h2 cancel.

Local Definition second_part := part_at P data 2.
Local Definition second_args := [h1; k; e; U].
Local Definition carried := carried_ second_part second_args.
Local Definition delta := drop_ second_part second_args.
Local Definition beta := cone_beta P data 2.
Local Definition expected := reflT (mapT W S) b.
Local Definition middle := endpoint_projection_expected W S center_base b b beta expected.
Local Definition alpha_base := term (postc (Cel (Hm W U cone k) alpha) S q).
Local Definition beta_eq := readout_own_projection W S carried b delta.
Local Definition q_comparison := pullback_cone_base_comparison E S X p t W a b z k h1 h2 h3 expected beta_eq.

Definition pullback_cone_readout_base_computation :=
  PullbackConeComparison.square_chain W S center_base b alpha_base middle beta q_comparison
    (expected_at_refl W S center_base b beta).

Local Lemma readout_span_shape :
  PullbackConeBaseNaturality.projected_beta E S X p t W a b z k h1 h2 =
  span (mH W S) carried b b delta delta.
Proof.
  assert (shape : type_ second_part = mH W S).
  { change (mH W ((wk (length [a; W]) S)[! [a; W]]) = mH W S).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  assert (same_drop : h2 = delta).
  { cbv [h2 delta second_part second_args data z a b PullbackConeReadout.h2 PullbackConeReadout.second_part
      PullbackConeReadout.second_args PullbackConeReadout.cone_args PullbackConeReadout.map_E PullbackConeReadout.map_S
      PullbackConeReadout.P PullbackConeReadout.U PullbackConeReadout.e PullbackConeReadout.q U P e q].
    reflexivity. }
  unfold PullbackConeBaseNaturality.projected_beta.
  change (span (type_ second_part) carried b b h2 delta = span (mH W S) carried b b delta delta).
  now rewrite same_drop, shape.
Qed.

Local Lemma alpha_shape :
  pullback_cone_to_center E S X p t W a b z [h3; h2; h1; k] = alpha.
Proof.
  unfold h3. rewrite pullback_cone_from_square_shape.
  reflexivity.
Qed.

Local Lemma projection_type_shape :
  pullback_cone_base_comparison_type E S X p t W a b z k h1 h2 h3 expected =
  eqq W S center_base b alpha_base middle.
Proof.
  unfold pullback_cone_base_comparison_type, PullbackConeBaseComparison.alpha_base, PullbackConeBaseComparison.alpha, PullbackConeBaseComparison.h.
  rewrite alpha_shape.
  cbv [center_base alpha_base middle cone beta data a b P U q pullback_cone_readout
    PullbackConeReadout.map_E PullbackConeReadout.map_S PullbackConeReadout.P PullbackConeReadout.U
    PullbackConeReadout.e PullbackConeReadout.q e
    PullbackConeBaseComparison.center_base PullbackConeBaseComparison.map_base PullbackConeBaseComparison.center_beta
    PullbackConeBaseComparison.cone PullbackConeBaseComparison.args PullbackConeBaseComparison.post_path
    PullbackConeBaseComparison.P PullbackConeBaseComparison.U PullbackConeBaseComparison.q
    PullbackEndpointProjectionPasting.post_path].
  reflexivity.
Qed.

Theorem pullback_cone_readout_base_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma pullback_cone_readout_base_computation (eqq W S center_base b alpha_base beta)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type k_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  pose proof (thenm_typed Sigma Gamma W U E k e W_type U_type E_type k_type e_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W U S k q W_type U_type S_type k_type q_type) as b_type.
  pose proof (pullback_cone_readout_comparison_typed E S X p t W k Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type k_type) as comparison.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)))
    as [cone_type _].
  pose proof (thenm_typed Sigma Gamma W U S cone q W_type U_type S_type cone_type q_type) as center_base_type.
  destruct (pull_first_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U k
    registry E_type W_type a_type U_type k_type) as [_ first_drop].
  destruct (pull_second_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U e k h1
    registry E_type S_type W_type a_type b_type U_type e_type k_type first_drop)
    as [second_carried second_drop].
  pose proof (readout_own_projection_typed Sigma Gamma W S carried b delta
    W_type S_type second_carried b_type second_drop) as beta_eq_type.
  change (derivable Sigma (j_tm Gamma beta_eq (eqq W S b b (span (mH W S) carried b b delta delta) expected))) in beta_eq_type.
  rewrite <- readout_span_shape in beta_eq_type.
  pose proof (unary_map_refl_typed Sigma Gamma W S b W_type S_type b_type) as expected_type.
  pose proof (thenm_typed Sigma Gamma U E X e p U_type E_type X_type e_type p_type) as ep_type.
  pose proof (thenm_typed Sigma Gamma U S X q t U_type S_type X_type q_type t_type) as qt_type.
  pose proof (thenm_typed Sigma Gamma W U X k (thenm U E X e p) W_type U_type X_type k_type ep_type) as E_outer.
  pose proof (thenm_typed Sigma Gamma W U X k (thenm U S X q t) W_type U_type X_type k_type qt_type) as S_outer.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as a_X_type.
  pose proof (thenm_typed Sigma Gamma W S X b t W_type S_type X_type b_type t_type) as b_X_type.
  pose proof (assoc3_typed Sigma Gamma W U E X k e p W_type U_type E_type X_type k_type e_type p_type) as E_assoc.
  pose proof (assoc3_typed Sigma Gamma W U S X k q t W_type U_type S_type X_type k_type q_type t_type) as S_assoc.
  pose proof (wh_typed Sigma Gamma W U X k (thenm U E X e p) (thenm U S X q t) (gen P 3)
    registry W_type U_type X_type k_type ep_type qt_type square_type) as restricted.
  pose proof (three_typed Sigma Gamma W X (thenm W E X a p) (thenm W U X k (thenm U E X e p))
    (thenm W U X k (thenm U S X q t)) (thenm W S X b t) _ _ _
    W_type X_type a_X_type E_outer S_outer b_X_type E_assoc restricted S_assoc) as z_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W a b z false
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type) as beta_type.
  assert (alpha_type : derivable Sigma (j_tm Gamma alpha (eqm W U cone k))) by exact comparison.
  rewrite <- alpha_shape in alpha_type.
  pose proof (pullback_cone_base_comparison_typed E S X p t W a b z k h1 h2 h3 expected beta_eq Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type expected_type beta_eq_type) as q_eq.
  rewrite projection_type_shape in q_eq.
  pose proof (expected_at_refl_typed Sigma Gamma W S center_base b beta W_type S_type center_base_type b_type beta_type)
    as expected_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry q_eq)))
    as [alpha_base_type middle_type].
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W S center_base b alpha_base middle beta _ _
    W_type S_type center_base_type b_type alpha_base_type middle_type beta_type q_eq expected_eq).
Qed.
End Readout.
