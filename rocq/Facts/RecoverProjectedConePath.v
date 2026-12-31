(* Recovering a projected cone comparison from its composite with the cone beta. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 4)
     (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 8)].

Definition recover_projected_cone_path_type W X a b c h l r :=
  eqq W X a b h (endpoint_projection_expected W X a b c r l).

Definition recover_projected_cone_path W X a b c h k l r K H :=
  gencoh parameters
    (recover_projected_cone_path_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8))
    [W; X; a; b; c; h; k; l; r; K; H].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem recover_projected_cone_path_typed Sigma Gamma W X a b c h k l r K H :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X b c)) -> derivable Sigma (j_tm Gamma l (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma K (eqq W X b c k l)) ->
  derivable Sigma (j_tm Gamma H (eqq W X a c (cylinder_endpoint_chain W X a b c h k) r)) ->
  derivable Sigma (j_tm Gamma (recover_projected_cone_path W X a b c h k l r K H)
    (recover_projected_cone_path_type W X a b c h l r)).
Proof.
  intros W_type X_type a_type b_type c_type h_type k_type l_type r_type K_type H_type.
  set (D := tel_ctx parameters).
  set (C := recover_projected_cone_path_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 3) (v 2)).
  set (args := [H; K; r; l; k; h; c; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
