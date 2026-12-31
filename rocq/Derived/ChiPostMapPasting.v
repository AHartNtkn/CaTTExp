(* Postcomposition distributes over a pasted pair of map equations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CylinderEvaluationPostcomposition PullbackEndpointProjectionPasting ContractionReflexivityTyping Presupposition RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6)].

Definition chi_post_map_paste_type (forward : bool) W R T p a b c e f :=
  let image x := thenm W R T x p in
  let paste_then_post := PullbackEndpointProjectionPasting.post_path W R T p a c (cylinder_endpoint_chain W R a b c e f) in
  let post_then_paste := cylinder_endpoint_chain W T (image a) (image b) (image c)
    (PullbackEndpointProjectionPasting.post_path W R T p a b e) (PullbackEndpointProjectionPasting.post_path W R T p b c f) in
  if forward then eqq W T (image a) (image c) paste_then_post post_then_paste
  else eqq W T (image a) (image c) post_then_paste paste_then_post.

Definition chi_post_map_paste forward W R T p a b c e f :=
  gencoh parameters (chi_post_map_paste_type forward (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; R; T; p; a; b; c; e; f].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem chi_post_map_paste_typed Sigma Gamma forward W R T p a b c e f :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W R)) ->
  derivable Sigma (j_tm Gamma e (eqm W R a b)) -> derivable Sigma (j_tm Gamma f (eqm W R b c)) ->
  derivable Sigma (j_tm Gamma (chi_post_map_paste forward W R T p a b c e f)
    (chi_post_map_paste_type forward W R T p a b c e f)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type e_type f_type.
  set (D := tel_ctx parameters).
  set (C := chi_post_map_paste_type forward (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [f; e; c; b; a; p; T; R; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct forward; vm_compute; reflexivity. }
  replace (chi_post_map_paste_type forward W R T p a b c e f) with (C[^ args]) by (destruct forward; lazy; reflexivity).
  replace (chi_post_map_paste forward W R T p a b c e f) with (coh D C args) by (destruct forward; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 27). destruct forward; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition congruence_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 3) (v 4) (v 7) (v 8)].
Local Definition congruence_type W X a b c e e' f f' :=
  eqq W X a c (cylinder_endpoint_chain W X a b c e f) (cylinder_endpoint_chain W X a b c e' f').

Definition chi_map_paste_congruence W X a b c e e' f f' he hf :=
  gencoh congruence_parameters (congruence_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; c; e; e'; f; f'; he; hf].

Theorem chi_map_paste_congruence_typed Sigma Gamma W X a b c e e' f f' he hf :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqm W X a b)) -> derivable Sigma (j_tm Gamma e' (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma f (eqm W X b c)) -> derivable Sigma (j_tm Gamma f' (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma he (eqq W X a b e e')) -> derivable Sigma (j_tm Gamma hf (eqq W X b c f f')) ->
  derivable Sigma (j_tm Gamma (chi_map_paste_congruence W X a b c e e' f f' he hf)
    (congruence_type W X a b c e e' f f')).
Proof.
  intros W_type X_type a_type b_type c_type e_type e'_type f_type f'_type he_type hf_type.
  set (D := tel_ctx congruence_parameters).
  set (C := congruence_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [hf; he; f'; f; e'; e; c; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
