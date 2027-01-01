(* Factor a common-start base comparison through its two raw square inputs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping CylinderEvaluationPostcomposition
  DiagonalPathComparison PullbackConeComparison RunSound SubstitutionJudgment TermFormation Presupposition.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition compose := PullbackConeComparison.square_chain.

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

Local Definition right_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (v 7)].
Local Definition right_type W B u a b l r r' :=
  eqq W B a b (common_start W B u a b l r) (common_start W B u a b l r').
Definition common_start_change_right W B u a b l r r' F :=
  gencoh right_context (right_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;B;u;a;b;l;r;r';F].
Lemma common_start_change_right_typed Sigma Gamma W B u a b l r r' F :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) ->
  derivable Sigma (j_tm Gamma r (eqm W B u b)) -> derivable Sigma (j_tm Gamma r' (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r r')) ->
  derivable Sigma (j_tm Gamma (common_start_change_right W B u a b l r r' F) (right_type W B u a b l r r')).
Proof.
  intros W_type B_type u_type a_type b_type l_type r_type r'_type F_type.
  set (D := tel_ctx right_context).
  set (C := right_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [F;r';r;l;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition left_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)].
Local Definition left_type W B u a b r l l' :=
  eqq W B a b (common_start W B u a b l r) (common_start W B u a b l' r).
Definition common_start_change_left W B u a b r l l' E :=
  gencoh left_context (left_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;B;u;a;b;r;l;l';E].
Lemma common_start_change_left_typed Sigma Gamma W B u a b r l l' E :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma l' (eqm W B u a)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l l')) ->
  derivable Sigma (j_tm Gamma (common_start_change_left W B u a b r l l' E) (left_type W B u a b r l l')).
Proof.
  intros W_type B_type u_type a_type b_type r_type l_type l'_type E_type.
  set (D := tel_ctx left_context).
  set (C := left_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [E;l';l;r;b;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition prefix_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 3) (v 5)].
Local Definition prefix_type W B u w a b S l r :=
  eqq W B a b (common_start W B u a b (chain W B u w a S l) (chain W B u w b S r))
    (common_start W B w a b l r).
Definition common_start_drop_prefix W B u w a b S l r :=
  gencoh prefix_context (prefix_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;u;w;a;b;S;l;r].
Lemma common_start_drop_prefix_typed Sigma Gamma W B u w a b S l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l (eqm W B w a)) -> derivable Sigma (j_tm Gamma r (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma (common_start_drop_prefix W B u w a b S l r) (prefix_type W B u w a b S l r)).
Proof.
  intros W_type B_type u_type w_type a_type b_type S_type l_type r_type.
  set (D := tel_ctx prefix_context).
  set (C := prefix_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;S;b;a;w;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Definition common_start_factored_square W B u w a b S l0 l1 r0 r1 E F :=
  let R := chain W B u w b S r1 in let L := chain W B u w a S l1 in
  let h0 := common_start W B u a b l0 r0 in let h1 := common_start W B w a b l1 r1 in
  let i := common_start W B u a b l0 R in let j := common_start W B u a b L R in
  compose W B a b h0 i h1 (common_start_change_right W B u a b l0 r0 R F)
    (compose W B a b i j h1 (common_start_change_left W B u a b R l0 L E)
      (common_start_drop_prefix W B u w a b S l1 r1)).

Local Definition square_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 3) (v 5);
   eqq (v 0) (v 1) (v 2) (v 4) (v 7) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 8));
   eqq (v 0) (v 1) (v 2) (v 5) (v 9) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 10))].
Local Definition agreement_type W B u w a b S l0 l1 r0 r1 E F :=
  eqT (eqq W B a b (common_start W B u a b l0 r0) (common_start W B w a b l1 r1))
    (common_start_comparison W B u w a b S l0 l1 r0 r1 E F)
    (common_start_factored_square W B u w a b S l0 l1 r0 r1 E F).
Definition common_start_square_factorization W B u w a b S l0 l1 r0 r1 E F :=
  gencoh square_context (agreement_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) [W;B;u;w;a;b;S;l0;l1;r0;r1;E;F].
Theorem common_start_square_factorization_typed Sigma Gamma W B u w a b S l0 l1 r0 r1 E F :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l0 (eqm W B u a)) -> derivable Sigma (j_tm Gamma l1 (eqm W B w a)) ->
  derivable Sigma (j_tm Gamma r0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma r1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l0 (chain W B u w a S l1))) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r0 (chain W B u w b S r1))) ->
  derivable Sigma (j_tm Gamma (common_start_square_factorization W B u w a b S l0 l1 r0 r1 E F)
    (agreement_type W B u w a b S l0 l1 r0 r1 E F)).
Proof.
  intros W_type B_type u_type w_type a_type b_type S_type l0_type l1_type r0_type r1_type E_type F_type.
  set (D := tel_ctx square_context).
  set (C := agreement_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [F;E;r1;r0;l1;l0;S;b;a;w;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
