(* Precompose directed arrows and transfer a factoring equation along endpoint equalities. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition seq_ variance side W X a b c m k :=
  term (thenv variance (celv variance side W X a b m) (celv variance side W X b c k)).
Definition precompose_directed_pair_type variance side W U X j a b c m k :=
  let lift f := thenm W U X j f in
  eqT (arrv variance side W X (lift a) (lift c))
    (pre_lift_cell variance side W U X j a c (seq_ variance side U X a b c m k))
    (seq_ variance side W X (lift a) (lift b) (lift c)
      (pre_lift_cell variance side W U X j a b m) (pre_lift_cell variance side W U X j b c k)).
Local Definition precompose_directed_pair_parameters variance side :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);
   arrv variance side (v 1) (v 2) (v 4) (v 5);arrv variance side (v 1) (v 2) (v 5) (v 6)].

Local Definition precompose_directed_pair_template variance side :=
  lower_ty 9 (precompose_directed_pair_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Definition precompose_directed_pair variance side W U X j a b c m k :=
  coh (tel_ctx (precompose_directed_pair_parameters variance side)) (precompose_directed_pair_template variance side) [k;m;c;b;a;j;X;U;W].
Local Lemma precompose_directed_pair_coherent variance side :
  side_holds (s_coherent (tel_ctx (precompose_directed_pair_parameters variance side)) (precompose_directed_pair_template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma precompose_directed_pair_context variance side : derivable [] (j_ctx (tel_ctx (precompose_directed_pair_parameters variance side))).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma precompose_directed_pair_formed variance side :
  derivable [] (j_ty (tel_ctx (precompose_directed_pair_parameters variance side)) (precompose_directed_pair_template variance side)).
Proof. apply (run_sound [] 85 _ _ (precompose_directed_pair_context variance side)). destruct variance, side; vm_compute; reflexivity. Qed.
Theorem precompose_directed_pair_typed Sigma Gamma variance side W U X j a b c m k :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U X)) ->
  derivable Sigma (j_tm Gamma b (mapT U X)) ->
  derivable Sigma (j_tm Gamma c (mapT U X)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side U X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side U X b c)) ->
  derivable Sigma (j_tm Gamma (precompose_directed_pair variance side W U X j a b c m k) (precompose_directed_pair_type variance side W U X j a b c m k)).
Proof.
  intros W_type U_type X_type j_type a_type b_type c_type m_type k_type.
  set (args := [k;m;c;b;a;j;X;U;W]).
  set (D := tel_ctx (precompose_directed_pair_parameters variance side)).
  set (C := precompose_directed_pair_template variance side).
  assert (instance : C[^ args] = precompose_directed_pair_type variance side W U X j a b c m k).
  { unfold C, args. destruct variance, side; lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ (precompose_directed_pair_formed variance side)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply precompose_directed_pair_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold D, precompose_directed_pair_parameters, args.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Definition precompose_directed_transport_type variance side (W X a b c A B C left middle right old_m old_p old_k m p : tm) :=
  eqT (arrv variance side W X A C) m
    (seq_ variance side W X A B C p (move variance side W X b c B C middle right old_k)).
Local Definition precompose_directed_transport_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2);eqm (v 0) (v 1) (v 6) (v 3);eqm (v 0) (v 1) (v 7) (v 4);
   arrv variance side (v 0) (v 1) (v 2) (v 4);arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 3) (v 4);
   arrv variance side (v 0) (v 1) (v 5) (v 7);arrv variance side (v 0) (v 1) (v 5) (v 6);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 4)) (v 11) (seq_ variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 12) (v 13));
   eqT (arrv variance side (v 0) (v 1) (v 5) (v 7)) (v 14)
     (move variance side (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 8) (v 10) (v 11));
   eqT (arrv variance side (v 0) (v 1) (v 5) (v 6)) (v 15)
     (move variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 9) (v 12))].

Local Definition precompose_directed_transport_template variance side :=
  lower_ty 19 (precompose_directed_transport_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15)).
Definition precompose_directed_transport variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p :=
  coh (tel_ctx (precompose_directed_transport_parameters variance side)) (precompose_directed_transport_template variance side) [moved_p;moved_m;compared;p;m;old_k;old_p;old_m;right;middle;left;C;B;A;c;b;a;X;W].
Local Lemma precompose_directed_transport_coherent variance side :
  side_holds (s_coherent (tel_ctx (precompose_directed_transport_parameters variance side)) (precompose_directed_transport_template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma precompose_directed_transport_context variance side : derivable [] (j_ctx (tel_ctx (precompose_directed_transport_parameters variance side))).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma precompose_directed_transport_formed variance side :
  derivable [] (j_ty (tel_ctx (precompose_directed_transport_parameters variance side)) (precompose_directed_transport_template variance side)).
Proof. apply (run_sound [] 85 _ _ (precompose_directed_transport_context variance side)). destruct variance, side; vm_compute; reflexivity. Qed.
Theorem precompose_directed_transport_typed Sigma Gamma variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma left (eqm W X A a)) ->
  derivable Sigma (j_tm Gamma middle (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma right (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma old_m (arrv variance side W X a c)) ->
  derivable Sigma (j_tm Gamma old_p (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma old_k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W X A C)) ->
  derivable Sigma (j_tm Gamma p (arrv variance side W X A B)) ->
  derivable Sigma (j_tm Gamma compared (eqT (arrv variance side W X a c) old_m (seq_ variance side W X a b c old_p old_k))) ->
  derivable Sigma (j_tm Gamma moved_m (eqT (arrv variance side W X A C) m (move variance side W X a c A C left right old_m))) ->
  derivable Sigma (j_tm Gamma moved_p (eqT (arrv variance side W X A B) p (move variance side W X a b A B left middle old_p))) ->
  derivable Sigma (j_tm Gamma (precompose_directed_transport variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p) (precompose_directed_transport_type variance side W X a b c A B C left middle right old_m old_p old_k m p)).
Proof.
  intros W_type X_type a_type b_type c_type A_type B_type C_type left_type middle_type right_type old_m_type old_p_type old_k_type m_type p_type compared_type moved_m_type moved_p_type.
  set (args := [moved_p;moved_m;compared;p;m;old_k;old_p;old_m;right;middle;left;C;B;A;c;b;a;X;W]).
  set (D := tel_ctx (precompose_directed_transport_parameters variance side)).
  set (template := precompose_directed_transport_template variance side).
  assert (instance : template[^ args] = precompose_directed_transport_type variance side W X a b c A B C left middle right old_m old_p old_k m p).
  { unfold template, args. destruct variance, side; lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ (precompose_directed_transport_formed variance side)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply precompose_directed_transport_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold D, precompose_directed_transport_parameters, args.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
