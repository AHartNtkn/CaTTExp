(* Postcomposition carries the composite of two directed arrows to the composite of their images. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition seq_ variance side W X a b c m k :=
  term (thenv variance (celv variance side W X a b m) (celv variance side W X b c k)).
Definition postcompose_directed_pair_type variance side W U X j a b c m k :=
  let image f := thenm W U X f j in
  eqT (arrv variance side W X (image a) (image c))
    (post_lift_cell variance side W U X a c (seq_ variance side W U a b c m k) j)
    (seq_ variance side W X (image a) (image b) (image c)
      (post_lift_cell variance side W U X a b m j) (post_lift_cell variance side W U X b c k j)).
Local Definition postcompose_directed_pair_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 4) (v 5);arrv variance side (v 0) (v 1) (v 5) (v 6)].

Local Definition postcompose_directed_pair_template variance side :=
  lower_ty 9 (postcompose_directed_pair_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Definition postcompose_directed_pair variance side W U X j a b c m k :=
  coh (tel_ctx (postcompose_directed_pair_parameters variance side)) (postcompose_directed_pair_template variance side) [k;m;c;b;a;j;X;U;W].
Local Lemma postcompose_directed_pair_coherent variance side :
  side_holds (s_coherent (tel_ctx (postcompose_directed_pair_parameters variance side)) (postcompose_directed_pair_template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma postcompose_directed_pair_context variance side : derivable [] (j_ctx (tel_ctx (postcompose_directed_pair_parameters variance side))).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma postcompose_directed_pair_formed variance side :
  derivable [] (j_ty (tel_ctx (postcompose_directed_pair_parameters variance side)) (postcompose_directed_pair_template variance side)).
Proof. apply (run_sound [] 85 _ _ (postcompose_directed_pair_context variance side)). destruct variance, side; vm_compute; reflexivity. Qed.
Theorem postcompose_directed_pair_typed Sigma Gamma variance side W U X j a b c m k :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma j (mapT U X)) ->
  derivable Sigma (j_tm Gamma a (mapT W U)) ->
  derivable Sigma (j_tm Gamma b (mapT W U)) ->
  derivable Sigma (j_tm Gamma c (mapT W U)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W U a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W U b c)) ->
  derivable Sigma (j_tm Gamma (postcompose_directed_pair variance side W U X j a b c m k) (postcompose_directed_pair_type variance side W U X j a b c m k)).
Proof.
  intros W_type U_type X_type j_type a_type b_type c_type m_type k_type.
  set (args := [k;m;c;b;a;j;X;U;W]).
  set (D := tel_ctx (postcompose_directed_pair_parameters variance side)).
  set (C := postcompose_directed_pair_template variance side).
  assert (instance : C[^ args] = postcompose_directed_pair_type variance side W U X j a b c m k).
  { unfold C, args. destruct variance, side; lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ (postcompose_directed_pair_formed variance side)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply postcompose_directed_pair_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold D, postcompose_directed_pair_parameters, args.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
