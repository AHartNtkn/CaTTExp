(* Cancel the left boundary after projecting the image of a reverse composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition PullbackConeComparison ResultTypeFormation
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiCoordinateRouteCongruence ChiLeftInverse ChiPostMapTriple.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (W T a b c d e f g h i p q s l u0 u1 v' w r old_inverse : tm).
Local Definition inverse_path :=
  chain_three_maps W T e g h i (chain W T e f g u0 u1) v' w.
Local Definition left_switch :=
  chain W T d e h l (chain_three_maps W T e f g h u0 u1 v').
Local Definition left_return := chain W T d c h s r.
Definition chi_reverse_image_boundary_return_source :=
  chain_three_maps W T a d e i (three (mH W T) a b c d p q s) l old_inverse.
Definition chi_reverse_image_boundary_return_target :=
  chain W T a h i (chain_three_maps W T a b c h p q r) w.
Definition chi_reverse_image_boundary_return_type :=
  eqq W T a i chi_reverse_image_boundary_return_source chi_reverse_image_boundary_return_target.
End Return.

Local Definition regroup_type W T a d e f g h i first l u0 u1 v' w :=
  eqq W T a i (chain_three_maps W T a d e i first l (inverse_path W T e f g h i u0 u1 v' w))
    (chain_three_maps W T a d h i first (left_switch W T d e f g h l u0 u1 v') w).

Local Definition regroup_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 7) (v 8)].
Local Definition regroup_template := lower_ty 15 (regroup_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)).
Local Definition regroup W T a d e f g h i first l u0 u1 v' w :=
  coh (tel_ctx regroup_parameters) regroup_template [w;v';u1;u0;l;first;i;h;g;f;e;d;a;T;W].
Local Lemma regroup_coherent : side_holds (s_coherent (tel_ctx regroup_parameters) regroup_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma regroup_context : derivable [] (j_ctx (tel_ctx regroup_parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma regroup_formed : derivable [] (j_ty (tel_ctx regroup_parameters) regroup_template).
Proof. apply (run_sound [] 85 _ _ regroup_context). vm_compute. reflexivity. Qed.

Local Lemma regroup_typed Sigma Gamma W T a d e f g h i first l u0 u1 v' w :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma g (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma i (mapT W T)) ->
  derivable Sigma (j_tm Gamma first (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma l (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma u0 (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma u1 (eqm W T f g)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T g h)) ->
  derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma (regroup W T a d e f g h i first l u0 u1 v' w) (regroup_type W T a d e f g h i first l u0 u1 v' w)).
Proof.
  intros W_type T_type a_type d_type e_type f_type g_type h_type i_type first_type l_type u0_type u1_type v'_type w_type.
  set (args := [w;v';u1;u0;l;first;i;h;g;f;e;d;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx regroup_parameters) regroup_template args) (regroup_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ regroup_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact regroup_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition cancel_type W T a b c d h i p q s middle r w :=
  eqq W T a i (chain_three_maps W T a d h i (three (mH W T) a b c d p q s) middle w)
    (chain W T a h i (chain_three_maps W T a b c h p q r) w).

Local Definition cancel_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 5) (v 4);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 6) (v 7);
   eqq (v 0) (v 1) (v 5) (v 6) (v 11) (chain (v 0) (v 1) (v 5) (v 4) (v 6) (v 10) (v 12))].
Local Definition cancel_template := lower_ty 15 (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Definition cancel W T a b c d h i p q s middle r w agreement :=
  coh (tel_ctx cancel_parameters) cancel_template [agreement;w;r;middle;s;q;p;i;h;d;c;b;a;T;W].
Local Lemma cancel_coherent : side_holds (s_coherent (tel_ctx cancel_parameters) cancel_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma cancel_context : derivable [] (j_ctx (tel_ctx cancel_parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma cancel_formed : derivable [] (j_ty (tel_ctx cancel_parameters) cancel_template).
Proof. apply (run_sound [] 85 _ _ cancel_context). vm_compute. reflexivity. Qed.

Local Lemma cancel_typed Sigma Gamma W T a b c d h i p q s middle r w agreement :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma i (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d c)) ->
  derivable Sigma (j_tm Gamma middle (eqm W T d h)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c h)) ->
  derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T d h middle (chain W T d c h s r))) ->
  derivable Sigma (j_tm Gamma (cancel W T a b c d h i p q s middle r w agreement) (cancel_type W T a b c d h i p q s middle r w)).
Proof.
  intros W_type T_type a_type b_type c_type d_type h_type i_type p_type q_type s_type middle_type r_type w_type agreement_type.
  set (args := [agreement;w;r;middle;s;q;p;i;h;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx cancel_parameters) cancel_template args) (cancel_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ cancel_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact cancel_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Assemble.
Context (W T a b c d e f g h i p q s l u0 u1 v' w r old_inverse inverse left : tm).
Local Definition first := three (mH W T) a b c d p q s.
Local Definition restored := inverse_path W T e f g h i u0 u1 v' w.
Local Definition switched := left_switch W T d e f g h l u0 u1 v'.
Local Definition source := chi_reverse_image_boundary_return_source W T a b c d e i p q s l old_inverse.
Local Definition through_inverse := chain_three_maps W T a d e i first l restored.
Local Definition through_left := chain_three_maps W T a d h i first switched w.
Local Definition target := chi_reverse_image_boundary_return_target W T a b c h i p q w r.
Local Definition replace_inverse := chi_coordinate_route_congruence W T a d e i first l old_inverse restored inverse.
Local Definition regroup_left := regroup W T a d e f g h i first l u0 u1 v' w.
Local Definition return_left := cancel W T a b c d h i p q s switched r w left.

Definition chi_reverse_image_boundary_return :=
  PullbackConeComparison.square_chain W T a i source through_left target
    (PullbackConeComparison.square_chain W T a i source through_inverse through_left replace_inverse regroup_left)
    return_left.

Theorem chi_reverse_image_boundary_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) -> derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma f (mapT W T)) -> derivable Sigma (j_tm Gamma g (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d c)) ->
  derivable Sigma (j_tm Gamma u0 (eqm W T e f)) -> derivable Sigma (j_tm Gamma u1 (eqm W T f g)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T g h)) -> derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c h)) ->
  derivable Sigma (j_tm Gamma source (eqm W T a i)) ->
  derivable Sigma (j_tm Gamma inverse (eqq W T e i old_inverse restored)) ->
  derivable Sigma (j_tm Gamma left (eqq W T d h switched (left_return W T c d h s r))) ->
  derivable Sigma (j_tm Gamma chi_reverse_image_boundary_return
    (chi_reverse_image_boundary_return_type W T a b c d e h i p q s l w r old_inverse)).
Proof.
  intros registry W_type T_type b_type c_type f_type g_type h_type p_type q_type s_type
    u0_type u1_type v_type w_type r_type source_type inverse_type left_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T a d e i first l old_inverse source_type)
    as (a_type & d_type & e_type & i_type & first_type & l_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse_type)) as inverse_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ inverse_formed) as (_ & _ & restored_type & _).
  pose proof (chi_coordinate_route_congruence_typed Sigma Gamma W T a d e i first l old_inverse restored inverse
    W_type T_type source_type restored_type inverse_type) as first_step.
  pose proof (regroup_typed Sigma Gamma W T a d e f g h i first l u0 u1 v' w W_type T_type
    a_type d_type e_type f_type g_type h_type i_type first_type l_type u0_type u1_type v_type w_type) as second_step.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_type)) as left_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & switched_type & _ & _).
  pose proof (cancel_typed Sigma Gamma W T a b c d h i p q s switched r w left
    W_type T_type a_type b_type c_type d_type h_type i_type p_type q_type s_type switched_type r_type w_type left_type)
    as last_step.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_step)) as last_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ last_formed) as (_ & through_left_type & target_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_step)) as first_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (_ & _ & through_inverse_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T a i source through_left target _ _
    W_type T_type a_type i_type source_type through_left_type target_type
    (PullbackConeComparison.square_chain_typed Sigma Gamma W T a i source through_inverse through_left _ _
      W_type T_type a_type i_type source_type through_inverse_type through_left_type first_step second_step) last_step).
Qed.
End Assemble.
