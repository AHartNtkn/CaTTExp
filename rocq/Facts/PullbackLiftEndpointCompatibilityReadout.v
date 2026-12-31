(* The binary compatibility restricts to the two supplied endpoint β paths and the chosen cone square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CoherenceSound ContractionReflexivityTyping
  CylinderEndpointProjection CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition
  DirectedPullbackCylinder LiftCylinderCompatibilityEndpoint Presupposition PullbackConeComparison PullbackConeReadout PullbackLiftBaseNormalization PullbackLiftCylinderAgreement
  PullbackLiftCylinderEndpointPaths PullbackLiftCylinderEndpointProjections PullbackLiftCylinderLegs ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition chosen_word W X a b c d left right square :=
  chain W X a d b (chain W X a c d left square) (reverse W X b d right).
Local Definition turn_type W X a b c d left right square :=
  eqq W X a b (chosen_word W X a b c d left right (reverse W X d c (reverse W X c d square)))
    (chosen_word W X a b c d left right square).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition turn_square W X a b c d left right square :=
  gencoh parameters (turn_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; c; d; left; right; square].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma turn_square_typed Sigma Gamma W X a b c d left right square :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma left (eqm W X a c)) -> derivable Sigma (j_tm Gamma right (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma square (eqm W X c d)) ->
  derivable Sigma (j_tm Gamma (turn_square W X a b c d left right square) (turn_type W X a b c d left right square)).
Proof.
  intros W_type X_type a_type b_type c_type d_type left_type right_type square_type.
  set (D := tel_ctx parameters).
  set (C := turn_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [square; right; left; d; c; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 45 [] _ empty_context); vm_compute. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Module Readout.
Module G := LiftCylinderCompatibilityEndpoint.
Module L := PullbackLiftCylinderAgreement.
Module C := PullbackLiftCylinderEndpointPaths.
Section Lift.
Context (variance : sign) (side : side) (E S X p t a o old_lift old_equation : tm) (which : bool).

Local Definition W := L.W variance side E S X p t.
Local Definition g_E := L.g_E variance side E S X p t.
Local Definition g_S := L.g_S variance side E S X p t.
Local Definition t_E := L.t_E variance side E S X p t a o.
Local Definition t_S := L.t_S variance side E S X p t a o.
Local Definition l := L.source_inv variance side E S X p t.
Local Definition r := L.target_inv variance side E S X p t a o.
Local Definition z := L.z variance side E S X p t a o old_lift.
Local Definition w := L.w variance side E S X p t a o.
Local Definition h := L.same variance side E S X p t a o old_lift old_equation.
Local Definition compat := pullback_lift_cylinder_agreement variance side E S X p t a o old_lift old_equation.
Local Definition left_post := G.m_post variance side W E X g_E t_E z p.
Local Definition right_post := G.n_post variance side W S X g_S t_S w t.
Local Definition left_origin := pullback_cylinder_end side W X left_post which.
Local Definition right_origin := pullback_cylinder_end side W X right_post which.
Local Definition left_stop := G.l_stop variance W E X g_E t_E p which.
Local Definition right_stop := G.r_stop variance W S X g_S t_S t which.
Local Definition left_branch := chain W X left_origin (G.l_X variance side W E X g_E t_E z p which) left_stop
  (G.l_postcast variance side W E X g_E t_E z p which) (G.l_beta variance side W E X g_E t_E z p which).
Local Definition right_branch := chain W X right_origin (G.r_X variance side W S X g_S t_S w t which) right_stop
  (G.r_postcast variance side W S X g_S t_S w t which) (G.r_beta variance side W S X g_S t_S w t which).
Local Definition readout := C.square variance side E S X p t a o which.
Local Definition actual := G.compat_at variance side W E S X g_E t_E g_S t_S z w p t l r h which.
Local Definition original_word := lift_cylinder_compatibility_endpoint_word variance side W E S X g_E t_E g_S t_S z w p t l r which.
Local Definition original := lift_cylinder_compatibility_endpoint_computation variance side W E S X g_E t_E g_S t_S z w p t l r h which.
Local Definition turned := turn_square W X left_origin right_origin left_stop right_stop left_branch right_branch readout.

Definition pullback_lift_endpoint_compatibility_readout_word :=
  chosen_word W X left_origin right_origin left_stop right_stop left_branch right_branch readout.
Definition pullback_lift_endpoint_compatibility_readout :=
  PullbackConeComparison.square_chain W X left_origin right_origin actual original_word pullback_lift_endpoint_compatibility_readout_word original turned.
Definition pullback_lift_endpoint_compatibility_readout_type :=
  eqq W X left_origin right_origin actual pullback_lift_endpoint_compatibility_readout_word.

Local Opaque cylinder_endpoint_chain reverse_map_equality eqq thenm.
Local Lemma chosen_square_shape :
  G.delta variance l r which = reverse W X left_stop right_stop readout.
Proof.
  unfold readout. rewrite <- C.readout_square_shape.
  unfold G.delta, G.at_endpoint, G.start, G.finish, l, r, left_stop, right_stop, G.l_stop, G.r_stop, L.source_inv, L.target_inv,
    L.src_E, L.src_S, L.dst_E, L.dst_S, L.source_square, L.target_square, C.stop, W, g_E, g_S, t_E, t_S.
  cbv beta iota zeta delta [PullbackLiftCylinderEndpointProjections.chosen PullbackLiftCylinderEndpointPaths.chosen
    G.m_stop G.n_stop G.at_endpoint G.start G.finish PullbackLiftCylinderAgreement.start PullbackLiftCylinderAgreement.finish].
  destruct variance, which; reflexivity.
Qed.

Local Lemma original_word_shape :
  original_word =
  chosen_word W X left_origin right_origin left_stop right_stop left_branch right_branch
    (reverse W X right_stop left_stop (reverse W X left_stop right_stop readout)).
Proof.
  unfold original_word, lift_cylinder_compatibility_endpoint_word.
  rewrite chosen_square_shape. reflexivity.
Qed.

Local Opaque turn_square PullbackConeComparison.square_chain.
Theorem pullback_lift_endpoint_compatibility_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma compat (PullbackLiftCylinderLegs.pullback_lift_cylinder_compatibility_type variance side E S X p t a o old_lift)) ->
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_compatibility_readout pullback_lift_endpoint_compatibility_readout_type).
Proof.
  intros registry W_type X_type checked.
  rewrite <- L.cylinder_agreement_type_shape in checked.
  pose proof (lift_cylinder_compatibility_endpoint_computation_typed variance side W E S X g_E t_E g_S t_S z w p t l r h which
    Sigma Gamma registry W_type X_type checked) as original_type.
  change (derivable Sigma (j_tm Gamma original (eqq W X left_origin right_origin actual original_word))) in original_type.
  pose proof original_type as original_shape.
  rewrite original_word_shape in original_shape.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry original_shape)))
    as [actual_type old_word_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X left_origin right_stop right_origin
    (chain W X left_origin left_stop right_stop left_branch (reverse W X right_stop left_stop (reverse W X left_stop right_stop readout)))
    (reverse W X right_origin right_stop right_branch) old_word_type) as [first_side reverse_right].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X left_origin left_stop right_stop
    left_branch (reverse W X right_stop left_stop (reverse W X left_stop right_stop readout)) first_side) as [left_type reverse_square].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X right_origin right_stop right_branch reverse_right)
    as right_type.
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X right_stop left_stop
    (reverse W X left_stop right_stop readout) reverse_square) as middle_reverse.
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X left_stop right_stop readout middle_reverse)
    as readout_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry left_type))) as [left_origin_type left_stop_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry right_type))) as [right_origin_type right_stop_type].
  pose proof (turn_square_typed Sigma Gamma W X left_origin right_origin left_stop right_stop left_branch right_branch readout W_type X_type
    left_origin_type right_origin_type left_stop_type right_stop_type left_type right_type readout_type) as turned_type.
  unfold turn_type in turned_type. rewrite <- original_word_shape in turned_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry turned_type))) as [old_type new_type].
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W X left_origin right_origin actual original_word
    pullback_lift_endpoint_compatibility_readout_word original turned W_type X_type left_origin_type right_origin_type actual_type old_type
    new_type original_type turned_type).
Qed.
End Lift.
End Readout.
