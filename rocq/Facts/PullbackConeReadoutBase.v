(* Computing either projection of the comparison with the cone read from a map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition PullbackSquarePastingLaws Presupposition ProductProjectionTyping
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
Context (first : bool) (E S X p t W k : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition a := thenm W U E k e.
Local Definition b := thenm W U S k q.
Local Definition z := pullback_cone_readout_square E S X p t W k.
Local Definition cone := pullback_cone_readout E S X p t W k.
Local Definition Y := if first then E else S.
Local Definition j := if first then 1 else 2.
Local Definition projection := gen P j.
Local Definition x := if first then a else b.
Local Definition center_image := thenm W U Y cone projection.
Local Definition alpha := pullback_cone_readout_comparison E S X p t W k.
Local Definition data := [z; b; a; W].
Local Definition h1 := PullbackConeReadout.h1 E S X p t W k.
Local Definition h2 := PullbackConeReadout.h2 E S X p t W k.
Local Definition cancel := PullbackConeReadout.cancel E S X p t W k.
Local Definition h3 := pullback_cone_square_comparison E S X p t W a b z k h1 h2 cancel.

Local Definition first_part := part_at P data 1.
Local Definition second_part := part_at P data 2.
Local Definition first_args := [k; U].
Local Definition second_args := [h1; k; e; U].
Local Definition carried := if first then carried_ first_part first_args else carried_ second_part second_args.
Local Definition delta := if first then drop_ first_part first_args else drop_ second_part second_args.
Local Definition beta := cone_beta P data j.
Local Definition expected := reflT (mapT W Y) x.
Local Definition middle := endpoint_projection_expected W Y center_image x x beta expected.
Local Definition alpha_image := term (postc (Cel (Hm W U cone k) alpha) Y projection).
Local Definition beta_eq := readout_own_projection W Y carried x delta.
Local Definition q_comparison := pullback_cone_projection_comparison first E S X p t W a b z k h1 h2 h3 expected beta_eq.
Local Definition carried_beta := PullbackConeBaseNaturality.projection_beta first E S X p t W a b z k h1 h2.

Definition pullback_cone_readout_computation :=
  PullbackConeComparison.square_chain W Y center_image x alpha_image middle beta q_comparison
    (expected_at_refl W Y center_image x beta).

Local Lemma readout_span_shape :
  carried_beta = span (mH W Y) carried x x delta delta.
Proof.
  unfold carried_beta, PullbackConeBaseNaturality.projection_beta, carried, x, delta, projection, j, Y.
  destruct first.
  - assert (shape : type_ first_part = mH W E).
    { change (mH W ((wk (length [W]) E)[! [W]]) = mH W E).
      now rewrite SourceSubstitution.subst_args_cancel_wk. }
    change (span (type_ first_part) (carried_ first_part first_args) a a (drop_ first_part first_args) (drop_ first_part first_args)
      = span (mH W E) (carried_ first_part first_args) a a (drop_ first_part first_args) (drop_ first_part first_args)).
    now rewrite shape.
  - assert (shape : type_ second_part = mH W S).
    { change (mH W ((wk (length [a; W]) S)[! [a; W]]) = mH W S).
      now rewrite SourceSubstitution.subst_args_cancel_wk. }
    change (span (type_ second_part) (carried_ second_part second_args) b b (drop_ second_part second_args) (drop_ second_part second_args)
      = span (mH W S) (carried_ second_part second_args) b b (drop_ second_part second_args) (drop_ second_part second_args)).
    now rewrite shape.
Qed.

Local Lemma alpha_shape :
  pullback_cone_to_center E S X p t W a b z [h3; h2; h1; k] = alpha.
Proof.
  unfold h3. rewrite pullback_cone_from_square_shape.
  reflexivity.
Qed.

Local Lemma projection_type_shape :
  pullback_cone_projection_comparison_type first E S X p t W a b z k h1 h2 h3 expected =
  eqq W Y center_image x alpha_image middle.
Proof.
  unfold pullback_cone_projection_comparison_type, PullbackConeBaseComparison.alpha_image, PullbackConeBaseComparison.alpha, PullbackConeBaseComparison.h.
  rewrite alpha_shape.
  cbv [center_image alpha_image middle cone beta data a b P U q Y x j projection pullback_cone_readout
    PullbackConeReadout.map_E PullbackConeReadout.map_S PullbackConeReadout.P PullbackConeReadout.U
    PullbackConeReadout.e PullbackConeReadout.q e
    PullbackConeBaseComparison.center_image PullbackConeBaseComparison.map_image PullbackConeBaseComparison.center_beta
    PullbackConeBaseComparison.cone PullbackConeBaseComparison.args PullbackConeBaseComparison.post_path
    PullbackConeBaseComparison.P PullbackConeBaseComparison.U PullbackConeBaseComparison.q
    PullbackConeBaseComparison.Y PullbackConeBaseComparison.j PullbackConeBaseComparison.x
    PullbackEndpointProjectionPasting.post_path].
  destruct first; reflexivity.
Qed.

Theorem pullback_cone_readout_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma pullback_cone_readout_computation (eqq W Y center_image x alpha_image beta)).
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
  assert (Y_type : derivable Sigma (j_tm Gamma Y star)) by (cbv [x projection j Y]; destruct first; assumption).
  assert (projection_type : derivable Sigma (j_tm Gamma projection (mapT U Y))) by (cbv [x projection j Y]; destruct first; assumption).
  assert (x_type : derivable Sigma (j_tm Gamma x (mapT W Y))) by (cbv [x projection j Y]; destruct first; assumption).
  pose proof (thenm_typed Sigma Gamma W U Y cone projection W_type U_type Y_type cone_type projection_type) as center_image_type.
  destruct (pull_first_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U k
    registry E_type W_type a_type U_type k_type) as [first_carried first_drop].
  destruct (pull_second_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U e k h1
    registry E_type S_type W_type a_type b_type U_type e_type k_type first_drop)
    as [second_carried second_drop].
  assert (beta_eq_type : derivable Sigma (j_tm Gamma beta_eq (eqq W Y x x carried_beta expected))).
  { rewrite readout_span_shape.
    cbv [beta_eq Y carried x delta expected projection j].
    destruct first.
    - apply readout_own_projection_typed; assumption.
    - apply readout_own_projection_typed; assumption. }
  assert (expected_type : derivable Sigma (j_tm Gamma expected (eqm W Y (thenm W U Y k projection) x))).
  { cbv [expected x projection j Y].
    destruct first.
    - exact (unary_map_refl_typed Sigma Gamma W E a W_type E_type a_type).
    - exact (unary_map_refl_typed Sigma Gamma W S b W_type S_type b_type). }
  assert (aligned_beta_type : derivable Sigma
    (j_tm Gamma beta_eq (eqq W Y (thenm W U Y k projection) x carried_beta expected))).
  { cbv [x projection j Y] in beta_eq_type |- *.
    destruct first; exact beta_eq_type. }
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
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W a b z first
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type) as beta_type.
  assert (alpha_type : derivable Sigma (j_tm Gamma alpha (eqm W U cone k))) by exact comparison.
  rewrite <- alpha_shape in alpha_type.
  pose proof (pullback_cone_projection_comparison_typed first E S X p t W a b z k h1 h2 h3 expected beta_eq Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type expected_type aligned_beta_type) as q_eq.
  rewrite projection_type_shape in q_eq.
  pose proof (expected_at_refl_typed Sigma Gamma W Y center_image x beta W_type Y_type center_image_type x_type beta_type)
    as expected_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry q_eq)))
    as [alpha_base_type middle_type].
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W Y center_image x alpha_image middle beta _ _
    W_type Y_type center_image_type x_type alpha_base_type middle_type beta_type q_eq expected_eq).
Qed.
End Readout.
