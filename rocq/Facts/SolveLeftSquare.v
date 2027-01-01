(* Cancel a common prefix from a pasted unary map equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition CanonicalCylinderPostcomposition
  Presupposition PullbackConeComparison ResultTypeFormation RunSound SubstitutionJudgment TermFormation
  UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition unprefix W B a b c l word := chain W B b a c (reverse_map_equality W B a b l) word.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (v 7)].
Local Definition congruence_type W B a b c l h h' :=
  eqq W B b c (unprefix W B a b c l h) (unprefix W B a b c l h').
Local Definition congruence W B a b c l h h' same :=
  gencoh parameters (congruence_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;B;a;b;c;l;h;h';same].
Local Definition cancel_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition cancel_type W B a b c l r :=
  eqq W B b c (unprefix W B a b c l (chain W B a b c l r)) r.
Local Definition cancel W B a b c l r :=
  gencoh cancel_parameters (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;B;a;b;c;l;r].

Local Ltac solve_template Sigma Gamma D C args W_type :=
  let formed := fresh in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 36 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  let result := lazymatch goal with |- ?goal => goal end in
  replace result with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 28); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma congruence_typed Sigma Gamma W B a b c l h h' same :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT W B)) -> derivable Sigma (j_tm Gamma l (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma h (eqm W B a c)) -> derivable Sigma (j_tm Gamma h' (eqm W B a c)) ->
  derivable Sigma (j_tm Gamma same (eqq W B a c h h')) ->
  derivable Sigma (j_tm Gamma (congruence W B a b c l h h' same) (congruence_type W B a b c l h h')).
Proof.
  intros W_type B_type a_type b_type c_type l_type h_type h'_type same_type.
  set (D := tel_ctx parameters).
  set (C := congruence_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [same;h';h;l;c;b;a;B;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Local Lemma cancel_typed Sigma Gamma W B a b c l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT W B)) -> derivable Sigma (j_tm Gamma l (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W B b c)) ->
  derivable Sigma (j_tm Gamma (cancel W B a b c l r) (cancel_type W B a b c l r)).
Proof.
  intros W_type B_type a_type b_type c_type l_type r_type.
  set (D := tel_ctx cancel_parameters).
  set (C := cancel_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;c;b;a;B;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Definition solve_left_type W B a b c l h r := eqq W B b c (unprefix W B a b c l h) r.
Definition solve_left W B a b c l h r same :=
  let h' := chain W B a b c l r in
  PullbackConeComparison.square_chain W B b c (unprefix W B a b c l h) (unprefix W B a b c l h') r
    (congruence W B a b c l h h' same) (cancel W B a b c l r).

Theorem solve_left_typed Sigma Gamma W B a b c l h r same :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT W B)) -> derivable Sigma (j_tm Gamma l (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma h (eqm W B a c)) -> derivable Sigma (j_tm Gamma r (eqm W B b c)) ->
  derivable Sigma (j_tm Gamma same (eqq W B a c h (chain W B a b c l r))) ->
  derivable Sigma (j_tm Gamma (solve_left W B a b c l h r same) (solve_left_type W B a b c l h r)).
Proof.
  intros checked W_type B_type a_type b_type c_type l_type h_type r_type same_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type c_type l_type r_type) as h'_type.
  pose proof (congruence_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type c_type l_type h_type h'_type same_type) as h_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked h_eq))) as [before after].
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type b_type c_type before after r_type h_eq
    (cancel_typed _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type c_type l_type r_type)).
Qed.
