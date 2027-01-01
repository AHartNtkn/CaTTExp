(* Two ways through the same projected cone square give equal base paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution ConeSubstitution PasteSubstitution PostcompositionSubstitution ContractionReflexivity
  ContractionReflexivityTyping CylinderEvaluationPostcomposition DiagonalRetractionPasting Presupposition ProductProjectionTyping
  PullbackConeComparison RunSound SphereBridgeTyping SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post := DiagonalRetractionPasting.post.

Definition common_start W X u a b l r :=
  glue (mH W X) [u;a;b] [(0,1,l);(0,2,r)] 1 2.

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

Local Definition natural_context :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 6)].
Local Definition natural_type W X B p u a b l r :=
  let U := thenm W X B u p in let A := thenm W X B a p in let C := thenm W X B b p in
  eqq W B A C (post W X B a b p (common_start W X u a b l r))
    (common_start W B U A C (post W X B u a p l) (post W X B u b p r)).
Definition posted_common_start W X B p u a b l r :=
  gencoh natural_context (natural_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;B;p;u;a;b;l;r].

Local Lemma sub_common_start f W X u a b l r :
  sub f (common_start W X u a b l r) =
  common_start (sub f W) (sub f X) (sub f u) (sub f a) (sub f b) (sub f l) (sub f r).
Proof. unfold common_start. now rewrite subst_glue, subst_mH. Qed.

Local Lemma sub_post f W X B a b p h :
  sub f (post W X B a b p h) =
  post (sub f W) (sub f X) (sub f B) (sub f a) (sub f b) (sub f p) (sub f h).
Proof.
  unfold post, DiagonalRetractionPasting.post.
  change (term (sub_cel f (postc (Cel (Hm W X a b) h) B p)) =
    term (postc (Cel (Hm (sub f W) (sub f X) (sub f a) (sub f b)) (sub f h)) (sub f B) (sub f p))).
  now rewrite postc_substitution, subst_hm by discriminate.
Qed.

Local Lemma natural_type_substitution f W X B p u a b l r :
  sub_ty f (natural_type W X B p u a b l r) =
  natural_type (sub f W) (sub f X) (sub f B) (sub f p)
    (sub f u) (sub f a) (sub f b) (sub f l) (sub f r).
Proof.
  unfold natural_type. cbv zeta.
  now rewrite subst_eqq, !sub_post, !sub_common_start, !sub_post, !subst_thenm.
Qed.

Lemma posted_common_start_typed Sigma Gamma W X B p u a b l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) -> derivable Sigma (j_tm Gamma r (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma (posted_common_start W X B p u a b l r) (natural_type W X B p u a b l r)).
Proof.
  intros W_type X_type B_type p_type u_type a_type b_type l_type r_type.
  set (D := tel_ctx natural_context).
  set (C := natural_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;b;a;u;p;B;X;W]).
  replace (natural_type W X B p u a b l r) with (C[^ args]).
  2: unfold C; rewrite natural_type_substitution; reflexivity.
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition square_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 3) (v 5);
   eqq (v 0) (v 1) (v 2) (v 4) (v 7) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 8));
   eqq (v 0) (v 1) (v 2) (v 5) (v 9) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 10))].
Local Definition square_type W B u v' a b l0 l1 r0 r1 :=
  eqq W B a b (common_start W B u a b l0 r0) (common_start W B v' a b l1 r1).
Definition common_start_comparison W B u v' a b z l0 l1 r0 r1 E F :=
  gencoh square_context (square_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8) (v 9) (v 10))
    [W;B;u;v';a;b;z;l0;l1;r0;r1;E;F].

Lemma common_start_comparison_typed Sigma Gamma W B u v' a b z l0 l1 r0 r1 E F :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma v' (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma z (eqm W B u v')) ->
  derivable Sigma (j_tm Gamma l0 (eqm W B u a)) -> derivable Sigma (j_tm Gamma l1 (eqm W B v' a)) ->
  derivable Sigma (j_tm Gamma r0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma r1 (eqm W B v' b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l0 (chain W B u v' a z l1))) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r0 (chain W B u v' b z r1))) ->
  derivable Sigma (j_tm Gamma (common_start_comparison W B u v' a b z l0 l1 r0 r1 E F)
    (square_type W B u v' a b l0 l1 r0 r1)).
Proof.
  intros W_type B_type u_type v_type a_type b_type z_type l0_type l1_type r0_type r1_type E_type F_type.
  set (D := tel_ctx square_context).
  set (C := square_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 5) (v 4) (v 3) (v 2)).
  set (args := [F;E;r1;r0;l1;l0;z;b;a;v';u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition unit_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition unit_type W B u a l :=
  eqq W B u a l (chain W B u a a l (reflT (mapT W B) a)).
Definition path_chain_right_unit W B u a l :=
  gencoh unit_context (unit_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;B;u;a;l].
Lemma path_chain_right_unit_typed Sigma Gamma W B u a l :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) ->
  derivable Sigma (j_tm Gamma (path_chain_right_unit W B u a l) (unit_type W B u a l)).
Proof.
  intros W_type B_type u_type a_type l_type.
  set (D := tel_ctx unit_context).
  set (C := unit_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [l;a;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition reverse_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Definition reverse_path_comparison W B a b l r e :=
  gencoh reverse_context (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)) [W;B;a;b;l;r;e].
Lemma reverse_path_comparison_typed Sigma Gamma W B a b l r e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B a b)) -> derivable Sigma (j_tm Gamma r (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b l r)) ->
  derivable Sigma (j_tm Gamma (reverse_path_comparison W B a b l r e) (eqq W B a b r l)).
Proof.
  intros W_type B_type a_type b_type l_type r_type e_type.
  set (D := tel_ctx reverse_context).
  set (C := eqq (v 6) (v 5) (v 4) (v 3) (v 1) (v 2)).
  set (args := [e;r;l;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition start_context := tel_ctx
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4)].
Local Lemma start_template Sigma :
  derivable Sigma (j_tm start_context (common_start (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (eqm (v 6) (v 5) (v 3) (v 2))).
Proof.
  change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
  apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity.
Qed.
Theorem common_start_typed Sigma Gamma W X u a b l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) -> derivable Sigma (j_tm Gamma r (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma (common_start W X u a b l r) (eqm W X a b)).
Proof.
  intros checked W_type X_type u_type a_type b_type l_type r_type.
  assert (args : derivable Sigma (j_sub Gamma [r;l;b;a;u;X;W] start_context)).
  { apply substitution_iff. split.
    - exact (term_context _ _ _ _ (start_template Sigma)).
    - unfold start_context. repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  exact (substitute_complete_term Sigma checked _ _ _ _ _ args (start_template Sigma)).
Qed.
