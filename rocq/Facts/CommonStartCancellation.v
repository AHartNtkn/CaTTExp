(* Cancel the shared first leg in a comparison between two common-start paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition DiagonalIdentityComparison DiagonalRestrictedLegs PullbackFormation RelativeZeroProjectionBeta RelativeZeroBaseComparison CoherenceSound
  ContractionReflexivityTyping CylinderEvaluationPostcomposition DiagonalPathComparison
  Presupposition ProductProjectionTyping ResultTypeFormation PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Ltac check_template Sigma Gamma D C args W_type :=
  let typed := fresh "typed" in
  assert (typed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 25 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact typed|apply (coherent_b_sound 20); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4)].
Local Definition unspan_type W X u a b l r :=
  eqq W X u b (chain W X u a b l (common_start W X u a b l r)) r.
Local Definition unspan W X u a b l r :=
  gencoh parameters (unspan_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;X;u;a;b;l;r].
Local Lemma unspan_typed Sigma Gamma W X u a b l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma r (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma (unspan W X u a b l r) (unspan_type W X u a b l r)).
Proof.
  intros W_type X_type u_type a_type b_type l_type r_type.
  set (D := tel_ctx parameters).
  set (C := unspan_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;b;a;u;X;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition prefix_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7)].
Local Definition prefix_type W X u a b l h k :=
  eqq W X u b (chain W X u a b l h) (chain W X u a b l k).
Local Definition prefix_comparison W X u a b l h k e :=
  gencoh prefix_parameters (prefix_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) [W;X;u;a;b;l;h;k;e].
Local Lemma prefix_comparison_typed Sigma Gamma W X u a b l h k e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) -> derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma (prefix_comparison W X u a b l h k e) (prefix_type W X u a b l h k)).
Proof.
  intros W_type X_type u_type a_type b_type l_type h_type k_type e_type.
  set (D := tel_ctx prefix_parameters).
  set (C := prefix_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [e;k;h;l;b;a;u;X;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
