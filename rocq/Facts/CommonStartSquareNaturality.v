(* Naturality of normalization in the two raw paths of a commuting square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  CommonStartCancellation CommonStartSquareFactorization CylinderEvaluationPostcomposition
  DiagonalPathComparison Presupposition PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import PullbackSquarePastingLaws.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition compose := PullbackConeComparison.square_chain.
Local Definition prefix := CommonStartCancellation.prefix_comparison.
Local Definition next := common_start_change_right.
Local Definition start := common_start.
Local Ltac check_template Sigma Gamma D C args W_type :=
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply (checked_pasting_coherence Sigma Gamma D C args 32 27);
  [vm_compute; reflexivity | vm_compute; reflexivity |];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Definition common_start_square_tail W B u w a b S l0 l1 r E :=
  let R := chain W B u w b S r in let L := chain W B u w a S l1 in
  let i := start W B u a b l0 R in let j := start W B u a b L R in
  let h := start W B w a b l1 r in
  compose W B a b i j h (common_start_change_left W B u a b R l0 L E)
    (common_start_drop_prefix W B u w a b S l1 r).
Local Definition shared :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 3) (v 5)].
Local Definition initial_square :=
  eqq (v 0) (v 1) (v 2) (v 4) (v 7) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 8)).
Local Definition change_right_context :=
  shared ++ [eqm (v 0) (v 1) (v 3) (v 5);initial_square;
    eqq (v 0) (v 1) (v 2) (v 5) (v 9) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 10));
    eqq (v 0) (v 1) (v 3) (v 5) (v 10) (v 11)].
Definition common_start_square_change_right_type W B u w a b S l0 l1 r0 r1 s1 E F R :=
  let i := start W B u a b l0 r0 in let j := start W B w a b l1 r1 in
  let k := start W B w a b l1 s1 in
  let r := chain W B u w b S r1 in let s := chain W B u w b S s1 in
  let d := start W B u a b l0 s in
  eqT (eqq W B a b i k)
    (compose W B a b i j k (common_start_comparison W B u w a b S l0 l1 r0 r1 E F)
      (next W B w a b l1 r1 s1 R))
    (compose W B a b i d k
      (next W B u a b l0 r0 s
        (compose W B u b r0 r s F (prefix W B u w b S r1 s1 R)))
      (common_start_square_tail W B u w a b S l0 l1 s1 E)).
Definition common_start_square_change_right W B u w a b S l0 l1 r0 r1 s1 E F R :=
  coh (tel_ctx change_right_context)
    (common_start_square_change_right_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) [R;F;E;s1;r1;r0;l1;l0;S;b;a;w;u;B;W].
Theorem common_start_square_change_right_typed Sigma Gamma W B u w a b S l0 l1 r0 r1 s1 E F R :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l0 (eqm W B u a)) -> derivable Sigma (j_tm Gamma l1 (eqm W B w a)) ->
  derivable Sigma (j_tm Gamma r0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma r1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma s1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l0 (chain W B u w a S l1))) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r0 (chain W B u w b S r1))) ->
  derivable Sigma (j_tm Gamma R (eqq W B w b r1 s1)) ->
  derivable Sigma (j_tm Gamma (common_start_square_change_right W B u w a b S l0 l1 r0 r1 s1 E F R)
    (common_start_square_change_right_type W B u w a b S l0 l1 r0 r1 s1 E F R)).
Proof.
  intros W_type B_type u_type w_type a_type b_type S_type l0_type l1_type r0_type r1_type s1_type E_type F_type R_type.
  set (D := tel_ctx change_right_context).
  set (C := common_start_square_change_right_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [R;F;E;s1;r1;r0;l1;l0;S;b;a;w;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition change_left_context :=
  shared ++ [eqm (v 0) (v 1) (v 2) (v 5);initial_square;
    eqq (v 0) (v 1) (v 2) (v 5) (v 11) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 10));
    eqq (v 0) (v 1) (v 2) (v 5) (v 9) (v 11)].
Definition common_start_square_change_left_type W B u w a b S l0 l1 r0 s1 s0 E F L :=
  let i := start W B u a b l0 r0 in let j := start W B u a b l0 s0 in
  let k := start W B w a b l1 s1 in
  let s := chain W B u w b S s1 in let d := start W B u a b l0 s in
  eqT (eqq W B a b i k)
    (compose W B a b i j k (next W B u a b l0 r0 s0 L)
      (common_start_comparison W B u w a b S l0 l1 s0 s1 E F))
    (compose W B a b i d k
      (next W B u a b l0 r0 s (compose W B u b r0 s0 s L F))
      (common_start_square_tail W B u w a b S l0 l1 s1 E)).
Definition common_start_square_change_left W B u w a b S l0 l1 r0 s1 s0 E F L :=
  coh (tel_ctx change_left_context)
    (common_start_square_change_left_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) [L;F;E;s0;s1;r0;l1;l0;S;b;a;w;u;B;W].
Theorem common_start_square_change_left_typed Sigma Gamma W B u w a b S l0 l1 r0 s1 s0 E F L :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l0 (eqm W B u a)) -> derivable Sigma (j_tm Gamma l1 (eqm W B w a)) ->
  derivable Sigma (j_tm Gamma r0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma s1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma s0 (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l0 (chain W B u w a S l1))) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b s0 (chain W B u w b S s1))) ->
  derivable Sigma (j_tm Gamma L (eqq W B u b r0 s0)) ->
  derivable Sigma (j_tm Gamma (common_start_square_change_left W B u w a b S l0 l1 r0 s1 s0 E F L)
    (common_start_square_change_left_type W B u w a b S l0 l1 r0 s1 s0 E F L)).
Proof.
  intros W_type B_type u_type w_type a_type b_type S_type l0_type l1_type r0_type s1_type s0_type E_type F_type L_type.
  set (D := tel_ctx change_left_context).
  set (C := common_start_square_change_left_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [L;F;E;s0;s1;r0;l1;l0;S;b;a;w;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
