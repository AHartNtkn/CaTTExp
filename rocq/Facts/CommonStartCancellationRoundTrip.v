(* The base-path comparison induced by cancelling a common initial path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition CanonicalCylinderPostcomposition DiagonalPathComparison PullbackConeComparison
  CommonStartCancellation CommonStartSquareFactorization CubeComposition Presupposition ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition compose := PullbackConeComparison.square_chain.
Local Definition prefix := CommonStartCancellation.prefix_comparison.
Local Definition unspan := CommonStartCancellation.unspan.
Local Definition change_right := common_start_change_right.
Local Definition id_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition normalization_type W B u a b l h :=
  eqq W B a b (common_start W B u a b l (chain W B u a b l h)) h.
Definition common_start_prefix_normalization W B u a b l h :=
  gencoh id_context (normalization_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;B;u;a;b;l;h].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Ltac check_template Sigma Gamma D C args W_type :=
  let typed := fresh "typed" in
  assert (typed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 32 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact typed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Lemma common_start_prefix_normalization_typed Sigma Gamma W B u a b l h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma h (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma (common_start_prefix_normalization W B u a b l h)
    (normalization_type W B u a b l h)).
Proof.
  intros W_type B_type u_type a_type b_type l_type h_type.
  set (D := tel_ctx id_context).
  set (C := normalization_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;l;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition round_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 3) (v 4) (common_start (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7)].
Local Definition first_part W B u a b l r h beta :=
  let k := common_start W B u a b l r in
  let R := chain W B u a b l k in let H := chain W B u a b l h in
  compose W B u b r R H (reverse_path_comparison W B u b R r (unspan W B u a b l r))
    (prefix W B u a b l k h beta).
Local Definition round_type W B u a b l r h beta :=
  let k := common_start W B u a b l r in
  let H := chain W B u a b l h in
  let K := common_start W B u a b l H in
  eqT (eqq W B a b k h)
    (compose W B a b k K h
      (change_right W B u a b l r H (first_part W B u a b l r h beta))
      (common_start_prefix_normalization W B u a b l h))
    beta.
Definition common_start_prefix_round_trip W B u a b l r h beta :=
  gencoh round_context (round_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;u;a;b;l;r;h;beta].
Lemma common_start_prefix_round_trip_typed Sigma Gamma W B u a b l r h beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma h (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma beta (eqq W B a b (common_start W B u a b l r) h)) ->
  derivable Sigma (j_tm Gamma (common_start_prefix_round_trip W B u a b l r h beta)
    (round_type W B u a b l r h beta)).
Proof.
  intros W_type B_type u_type a_type b_type l_type r_type h_type beta_type.
  set (D := tel_ctx round_context).
  set (C := round_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta;h;r;l;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition comparison_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6)
     (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
       (common_start (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)))].
Local Definition comparison_type W B u a b l r s E :=
  let k := common_start W B u a b l r in
  let h := common_start W B u a b l s in
  let H := chain W B u a b l h in
  let K := common_start W B u a b l H in
  eqT (eqq W B a b k h)
    (change_right W B u a b l r s (compose W B u b r H s E (unspan W B u a b l s)))
    (compose W B a b k K h (change_right W B u a b l r H E)
      (common_start_prefix_normalization W B u a b l h)).
Local Definition factor W B u a b l r s E :=
  gencoh comparison_context (comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;u;a;b;l;r;s;E].
Local Lemma factor_typed Sigma Gamma W B u a b l r s E :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma s (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u b r (chain W B u a b l (common_start W B u a b l s)))) ->
  derivable Sigma (j_tm Gamma (factor W B u a b l r s E) (comparison_type W B u a b l r s E)).
Proof.
  intros W_type B_type u_type a_type b_type l_type r_type s_type E_type.
  set (D := tel_ctx comparison_context).
  set (C := comparison_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [E;s;r;l;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Definition common_start_recover_right W B u a b l r s beta :=
  let h := common_start W B u a b l s in
  let H := chain W B u a b l h in
  compose W B u b r H s (first_part W B u a b l r h beta) (unspan W B u a b l s).

Theorem common_start_recover_right_round_trip Sigma Gamma W B u a b l r s beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma s (eqm W B u b)) ->
  let k := common_start W B u a b l r in let h := common_start W B u a b l s in
  derivable Sigma (j_tm Gamma beta (eqq W B a b k h)) ->
  let E := common_start_recover_right W B u a b l r s beta in
  derivable Sigma (j_tm Gamma E (eqq W B u b r s)) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (eqT (eqq W B a b k h) (change_right W B u a b l r s E) beta)).
Proof.
  intros checked W_type B_type u_type a_type b_type l_type r_type s_type k h beta_type E.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type B_type u_type a_type b_type l_type r_type) as k_type.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type B_type u_type a_type b_type l_type s_type) as h_type.
  fold k in k_type. fold h in h_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type u_type a_type b_type l_type k_type)
    as R_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type u_type a_type b_type l_type h_type)
    as H_type.
  pose proof (CommonStartCancellation.unspan_typed _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type r_type) as unspan_r.
  pose proof (CommonStartCancellation.unspan_typed _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type s_type) as unspan_s.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type u_type b_type R_type r_type unspan_r) as rev.
  pose proof (CommonStartCancellation.prefix_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type k_type h_type beta_type) as pref.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type b_type r_type R_type H_type rev pref) as initial.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type b_type r_type H_type s_type initial unspan_s) as E_type.
  split; [exact E_type|].
  pose proof (factor_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type r_type s_type initial) as f.
  pose proof (common_start_prefix_round_trip_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type r_type h_type beta_type) as g.
  unfold comparison_type in f. unfold round_type in g. cbv zeta in f, g.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked f))) as [left_type middle_type].
  eexists. exact (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type k_type h_type left_type middle_type beta_type f g).
Qed.

Local Definition raw_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (v 7)].
Local Definition raw_round_type W B u a b l r s E :=
  eqT (eqq W B u b r s)
    (common_start_recover_right W B u a b l r s (change_right W B u a b l r s E)) E.
Definition common_start_recover_raw_round_trip W B u a b l r s E :=
  coh (tel_ctx raw_context) (raw_round_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [E;s;r;l;b;a;u;B;W].
Theorem common_start_recover_raw_round_trip_typed Sigma Gamma W B u a b l r s E :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma s (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u b r s)) ->
  derivable Sigma (j_tm Gamma (common_start_recover_raw_round_trip W B u a b l r s E)
    (raw_round_type W B u a b l r s E)).
Proof.
  intros W_type B_type u_type a_type b_type l_type r_type s_type E_type.
  set (D := tel_ctx raw_context).
  set (C := raw_round_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [E;s;r;l;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
