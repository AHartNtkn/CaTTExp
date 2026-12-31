(* The projection readout of a cone morphism's chosen leg comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping Presupposition
  PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition given_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4)].

Definition readout_given_projection_type W S c u x d b :=
  eqq W S u x (span (mH W S) c u x (PullbackConeComparison.projection_to_morphism W S x c u d b) d) b.
Definition readout_given_projection W S c u x d b :=
  gencoh given_parameters (readout_given_projection_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; S; c; u; x; d; b].

Local Definition self_parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)].
Definition readout_own_projection_type W S c u d :=
  eqq W S u u (span (mH W S) c u u d d) (reflT (mapT W S) u).
Definition readout_own_projection W S c u d :=
  gencoh self_parameters (readout_own_projection_type (v 0) (v 1) (v 2) (v 3) (v 4))
    [W; S; c; u; d].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem readout_given_projection_typed Sigma Gamma W S c u x d b :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma c (mapT W S)) -> derivable Sigma (j_tm Gamma u (mapT W S)) ->
  derivable Sigma (j_tm Gamma x (mapT W S)) ->
  derivable Sigma (j_tm Gamma d (eqm W S c x)) -> derivable Sigma (j_tm Gamma b (eqm W S u x)) ->
  derivable Sigma (j_tm Gamma (readout_given_projection W S c u x d b)
    (readout_given_projection_type W S c u x d b)).
Proof.
  intros W_type S_type c_type u_type x_type d_type b_type.
  set (D := tel_ctx given_parameters).
  set (C := readout_given_projection_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [b; d; x; u; c; S; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Theorem readout_own_projection_typed Sigma Gamma W S c u d :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma c (mapT W S)) -> derivable Sigma (j_tm Gamma u (mapT W S)) ->
  derivable Sigma (j_tm Gamma d (eqm W S c u)) ->
  derivable Sigma (j_tm Gamma (readout_own_projection W S c u d) (readout_own_projection_type W S c u d)).
Proof.
  intros W_type S_type c_type u_type d_type.
  set (D := tel_ctx self_parameters).
  set (C := readout_own_projection_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [d; u; c; S; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 23). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
