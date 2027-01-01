(* Cancel the shared first leg in a comparison between two common-start paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition DiagonalIdentityComparison DiagonalRestrictedLegs PullbackFormation RelativeZeroProjectionBeta RelativeZeroBaseComparison CoherenceSound
  ContractionReflexivityTyping CylinderEvaluationPostcomposition DiagonalPathComparison
  Presupposition ProductProjectionTyping ResultTypeFormation PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition compare := PullbackConeComparison.square_chain.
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

Definition common_start_cancel W X u a b l r s e :=
  let h := common_start W X u a b l r in let k := common_start W X u a b l s in
  let H := chain W X u a b l h in let K := chain W X u a b l k in
  compare W X u b r H s (reverse_path_comparison W X u b H r (unspan W X u a b l r))
    (compare W X u b H K s (prefix_comparison W X u a b l h k e) (unspan W X u a b l s)).

Theorem common_start_cancel_typed Sigma Gamma W X u a b l r s e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma r (eqm W X u b)) -> derivable Sigma (j_tm Gamma s (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b (common_start W X u a b l r) (common_start W X u a b l s))) ->
  derivable Sigma (j_tm Gamma (common_start_cancel W X u a b l r s e) (eqq W X u b r s)).
Proof.
  intros checked W_type X_type u_type a_type b_type l_type r_type s_type e_type.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type u_type a_type b_type l_type r_type) as h_type.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type u_type a_type b_type l_type s_type) as k_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type X_type u_type a_type b_type l_type h_type) as H_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type X_type u_type a_type b_type l_type k_type) as K_type.
  pose proof (unspan_typed _ _ _ _ _ _ _ _ _ W_type X_type u_type a_type b_type l_type r_type) as unspan_r.
  pose proof (unspan_typed _ _ _ _ _ _ _ _ _ W_type X_type u_type a_type b_type l_type s_type) as unspan_s.
  pose proof (prefix_comparison_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type u_type a_type b_type l_type
    h_type k_type e_type) as comparison.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type X_type u_type b_type H_type r_type unspan_r) as rev.
  unfold common_start_cancel.
  eapply PullbackConeComparison.square_chain_typed; try eassumption.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type u_type b_type H_type K_type s_type comparison unspan_s).
Qed.

Local Opaque diagonal_restricted_first diagonal_restricted_second common_start thenm pull_sg.
Section DiagonalLeg.
Context (first : bool) (W X B p a b : tm).
Local Definition P := pull_sg X X B p p.
Local Definition D := gen P 0.
Local Definition d := diagonal X B p.
Local Definition f := thenm W X D a d.
Local Definition g := thenm W X D b d.
Local Definition q := gen P (if first then 1 else 2).
Local Definition u := thenm W D X f q.
Definition diagonal_restricted_leg z :=
  if first then diagonal_restricted_first X B p W b f z else diagonal_restricted_second X B p W b f z.

Theorem diagonal_restricted_leg_comparison Sigma Gamma k z e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma k (eqm W D f g)) -> derivable Sigma (j_tm Gamma z (eqm W D f g)) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b (normalized_projection first W X B p a b k)
    (normalized_projection first W X B p a b z))) ->
  exists c, derivable Sigma (j_tm Gamma c
    (eqq W X u b (diagonal_restricted_leg k) (diagonal_restricted_leg z))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type k_type z_type e_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as f_type.
  fold f in f_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type f_type) as refl_type.
  destruct (diagonal_restricted_legs_typed X B p W a f (reflT (mapT W D) f) Sigma Gamma
    checked X_type B_type p_type W_type a_type f_type refl_type) as [l0 [l1 _]].
  destruct (diagonal_restricted_legs_typed X B p W b f k Sigma Gamma
    checked X_type B_type p_type W_type b_type f_type k_type) as [k0 [k1 _]].
  destruct (diagonal_restricted_legs_typed X B p W b f z Sigma Gamma
    checked X_type B_type p_type W_type b_type f_type z_type) as [z0 [z1 _]].
  assert (q_type : derivable Sigma (j_tm Gamma q (mapT D X))).
  { unfold q. destruct first.
    - now apply pull_first_projection_typed.
    - exact (Logic.proj1 (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
        checked X_type X_type B_type p_type p_type)). }
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type f_type q_type) as u_type.
  unfold diagonal_restricted_leg, u, q. unfold u, q in u_type.
  destruct first.
  - unfold normalized_projection, relative_zero_first_path in e_type. cbv iota in e_type.
    cbv [RelativeZeroBaseComparison.u RelativeZeroBaseComparison.la RelativeZeroBaseComparison.lb
      RelativeZeroBaseComparison.reflx RelativeZeroBaseComparison.x RelativeZeroBaseComparison.d
      RelativeZeroBaseComparison.D RelativeZeroBaseComparison.q0 RelativeZeroBaseComparison.P] in e_type.
    exists (common_start_cancel W X (thenm W D X f (gen P 1)) a b
      (diagonal_restricted_first X B p W a f (reflT (mapT W D) f))
      (diagonal_restricted_first X B p W b f k) (diagonal_restricted_first X B p W b f z) e).
    exact (common_start_cancel_typed _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type u_type a_type b_type l0 k0 z0 e_type).
  - unfold normalized_projection, relative_zero_second_path in e_type. cbv iota in e_type.
    cbv [RelativeZeroBaseComparison.w RelativeZeroBaseComparison.ra RelativeZeroBaseComparison.rb
      RelativeZeroBaseComparison.reflx RelativeZeroBaseComparison.x RelativeZeroBaseComparison.d
      RelativeZeroBaseComparison.D RelativeZeroBaseComparison.q1 RelativeZeroBaseComparison.P] in e_type.
    exists (common_start_cancel W X (thenm W D X f (gen P 2)) a b
      (diagonal_restricted_second X B p W a f (reflT (mapT W D) f))
      (diagonal_restricted_second X B p W b f k) (diagonal_restricted_second X B p W b f z) e).
    exact (common_start_cancel_typed _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type u_type a_type b_type l1 k1 z1 e_type).
Qed.
End DiagonalLeg.
