From CaTTExp.Kernel Require Import Judgments.
From Stdlib Require Import List.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping
  NamedTermSubstitution PasteSubstitution PostcompositionSubstitution
  CylinderEvaluationPostcomposition DiagonalPathComparison DiagonalRetractionPasting
  EqualityTelescopeFormation ProductProjectionTyping ResultTypeFormation SphereBridgeTyping
  PostUnaryEqComparison Presupposition PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition chain := cylinder_endpoint_chain.
Local Definition square_chain := PullbackConeComparison.square_chain.

Local Definition reflexive_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition reflexive_type W X u w a l r :=
  eqq W X a a (common_start W X u a a l l) (common_start W X w a a r r).
Definition common_start_reflexive_comparison W X u w a l r :=
  gencoh reflexive_context (reflexive_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;X;u;w;a;l;r].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_template Sigma Gamma D C args W_type :=
  let typed := fresh "typed" in
  assert (typed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 35 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact typed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Theorem common_start_reflexive_comparison_typed Sigma Gamma W X u w a l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma w (mapT W X)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) -> derivable Sigma (j_tm Gamma r (eqm W X w a)) ->
  derivable Sigma (j_tm Gamma (common_start_reflexive_comparison W X u w a l r)
    (reflexive_type W X u w a l r)).
Proof.
  intros W_type X_type u_type w_type a_type l_type r_type.
  set (D := tel_ctx reflexive_context).
  set (C := reflexive_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;a;w;u;X;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition base_reflexive_context :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3))
     (thenm (v 0) (v 1) (v 2) (v 5) (v 3));
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3))
     (thenm (v 0) (v 1) (v 2) (v 6) (v 3))
     (post (v 0) (v 1) (v 2) (v 4) (v 6) (v 3) (v 7))
     (chain (v 0) (v 2)
       (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3))
       (thenm (v 0) (v 1) (v 2) (v 6) (v 3))
       (v 9) (post (v 0) (v 1) (v 2) (v 5) (v 6) (v 3) (v 8)))].

Local Definition base_reflexive_type W X B p u w a l r z e :=
  let U := thenm W X B u p in let V := thenm W X B w p in let A := thenm W X B a p in
  let l' := post W X B u a p l in let r' := post W X B w a p r in
  let L := common_start W X u a a l l in let R := common_start W X w a a r r in
  let L' := common_start W B U A A l' l' in let R' := common_start W B V A A r' r' in
  let Lp := post W X B a a p L in let Rp := post W X B a a p R in
  let H := common_start_reflexive_comparison W X u w a l r in
  let K := square_chain W B A A Lp L' Rp (posted_common_start W X B p u a a l l)
    (square_chain W B A A L' R' Rp (common_start_comparison W B U V A A z l' r' l' r' e e)
      (reverse_path_comparison W B A A Rp R' (posted_common_start W X B p w a a r r))) in
  eqT (eqq W B A A Lp Rp) (term (post_unary_eq_comparison W X B a a L R H p)) K.


Local Definition projected_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7))].
Local Definition projected_type W B u w a z l r e :=
  eqT (reflexive_type W B u w a l r)
    (common_start_reflexive_comparison W B u w a l r)
    (common_start_comparison W B u w a a z l r l r e e).

Definition projected_common_start_reflexivity W B u w a z l r e :=
  gencoh projected_context (projected_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;u;w;a;z;l;r;e].
Lemma projected_common_start_reflexivity_typed Sigma Gamma W B u w a z l r e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma z (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B w a)) ->
  derivable Sigma (j_tm Gamma e (eqq W B u a l (chain W B u w a z r))) ->
  derivable Sigma (j_tm Gamma (projected_common_start_reflexivity W B u w a z l r e)
    (projected_type W B u w a z l r e)).
Proof.
  intros W_type B_type u_type w_type a_type z_type l_type r_type e_type.
  set (D := tel_ctx projected_context).
  set (C := projected_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;r;l;z;a;w;u;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition posted_context := firstn 9 base_reflexive_context.
Local Definition posted_type W X B p u w a l r :=
  let U := thenm W X B u p in let V := thenm W X B w p in let A := thenm W X B a p in
  let l' := post W X B u a p l in let r' := post W X B w a p r in
  let L := common_start W X u a a l l in let R := common_start W X w a a r r in
  let L' := common_start W B U A A l' l' in let R' := common_start W B V A A r' r' in
  let Lp := post W X B a a p L in let Rp := post W X B a a p R in
  let H := common_start_reflexive_comparison W X u w a l r in
  let K := square_chain W B A A Lp L' Rp (posted_common_start W X B p u a a l l)
    (square_chain W B A A L' R' Rp (common_start_reflexive_comparison W B U V A l' r')
      (reverse_path_comparison W B A A Rp R' (posted_common_start W X B p w a a r r))) in
  eqT (eqq W B A A Lp Rp) (term (post_unary_eq_comparison W X B a a L R H p)) K.


Local Ltac cell_ends H checked ltype rtype :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked H))) as [ltype rtype].

Local Lemma posted_type_formed Sigma Gamma W X B p u w a l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma w (mapT W X)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) -> derivable Sigma (j_tm Gamma r (eqm W X w a)) ->
  derivable Sigma (j_ty Gamma (posted_type W X B p u w a l r)).
Proof.
  intros checked W_type X_type B_type p_type u_type w_type a_type l_type r_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type w_type p_type) as V_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    u_type a_type l_type p_type) as l'_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    w_type a_type r_type p_type) as r'_type.
  pose proof (common_start_reflexive_comparison_typed _ _ _ _ _ _ _ _ _
    W_type X_type u_type w_type a_type l_type r_type) as orig.
  cell_ends orig checked L_type R_type.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type a_type L_type R_type orig) as posted.
  cbv zeta in posted. rewrite post_unary_eq_comparison_type in posted.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type a_type l_type l_type) as nL.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type w_type a_type a_type r_type r_type) as nR.
  cell_ends nL checked Lp_type L'_type.
  cell_ends nR checked Rp_type R'_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type A_type A_type Rp_type R'_type nR) as nR_rev.
  pose proof (common_start_reflexive_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type U_type V_type A_type l'_type r'_type) as center.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type A_type L'_type R'_type Rp_type center nR_rev) as right.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type A_type Lp_type L'_type Rp_type nL right) as pasted.
  unfold posted_type. cbv zeta.
  eapply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked posted)).
  - exact posted.
  - exact pasted.
Qed.

Local Lemma sub_common_start f W X u a b l r :
  sub f (common_start W X u a b l r) =
  common_start (sub f W) (sub f X) (sub f u) (sub f a) (sub f b) (sub f l) (sub f r).
Proof. unfold common_start. now rewrite subst_glue, subst_mH. Qed.

Local Lemma sub_post f W X B a b p h :
  sub f (post W X B a b p h) =
  post (sub f W) (sub f X) (sub f B) (sub f a) (sub f b) (sub f p) (sub f h).
Proof.
  unfold post, DiagonalRetractionPasting.post.
  pose proof (f_equal term (postc_substitution f (Hm W X a b) h B p ltac:(discriminate))) as action.
  change (sub f (term (postc (Cel (Hm W X a b) h) B p)) =
    term (postc (Cel (sub_hom f (Hm W X a b)) (sub f h)) (sub f B) (sub f p))) in action.
  now rewrite subst_hm in action.
Qed.

Local Lemma sub_square_chain f W X a b l m r h k :
  sub f (square_chain W X a b l m r h k) =
  square_chain (sub f W) (sub f X) (sub f a) (sub f b) (sub f l) (sub f m) (sub f r) (sub f h) (sub f k).
Proof. unfold square_chain, PullbackConeComparison.square_chain. now rewrite subst_gencoh. Qed.
Local Lemma sub_posted_common_start f W X B p u a b l r :
  sub f (posted_common_start W X B p u a b l r) =
  posted_common_start (sub f W) (sub f X) (sub f B) (sub f p) (sub f u) (sub f a) (sub f b) (sub f l) (sub f r).
Proof. unfold posted_common_start. now rewrite subst_gencoh. Qed.
Local Lemma sub_reflexive_comparison f W X u w a l r :
  sub f (common_start_reflexive_comparison W X u w a l r) =
  common_start_reflexive_comparison (sub f W) (sub f X) (sub f u) (sub f w) (sub f a) (sub f l) (sub f r).
Proof. unfold common_start_reflexive_comparison. now rewrite subst_gencoh. Qed.
Local Lemma sub_reverse_comparison f W B a b l r e :
  sub f (reverse_path_comparison W B a b l r e) =
  reverse_path_comparison (sub f W) (sub f B) (sub f a) (sub f b) (sub f l) (sub f r) (sub f e).
Proof. unfold reverse_path_comparison. now rewrite subst_gencoh. Qed.

Local Opaque common_start postc thenm reverse_path_comparison posted_common_start common_start_reflexive_comparison.
Local Lemma sub_posted_type f W X B p u w a l r :
  sub_ty f (posted_type W X B p u w a l r) =
  posted_type (sub f W) (sub f X) (sub f B) (sub f p) (sub f u) (sub f w) (sub f a) (sub f l) (sub f r).
Proof.
  unfold posted_type. cbv zeta.
  rewrite subst_eqT, subst_eqq.
  change (sub f (term (post_unary_eq_comparison W X B a a
    (common_start W X u a a l l) (common_start W X w a a r r)
    (common_start_reflexive_comparison W X u w a l r) p))) with
    (term (sub_cel f (post_unary_eq_comparison W X B a a
    (common_start W X u a a l l) (common_start W X w a a r r)
    (common_start_reflexive_comparison W X u w a l r) p))).
  rewrite post_unary_eq_comparison_substitution.
  rewrite !sub_square_chain, sub_reverse_comparison, !sub_posted_common_start,
    !sub_reflexive_comparison, !sub_common_start, !sub_post, !sub_common_start, !subst_thenm.
  reflexivity.
Qed.

Local Transparent common_start postc thenm reverse_path_comparison posted_common_start common_start_reflexive_comparison.
Local Definition posted_template_type :=
  posted_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Definition posted_common_start_reflexivity W X B p u w a l r :=
  coh (tel_ctx posted_context) posted_template_type [r;l;a;w;u;p;B;X;W].
Lemma posted_common_start_reflexivity_typed Sigma Gamma W X B p u w a l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma w (mapT W X)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) -> derivable Sigma (j_tm Gamma r (eqm W X w a)) ->
  derivable Sigma (j_tm Gamma (posted_common_start_reflexivity W X B p u w a l r)
    (posted_type W X B p u w a l r)).
Proof.
  intros checked W_type X_type B_type p_type u_type w_type a_type l_type r_type.
  assert (formed : derivable Sigma (j_ty (tel_ctx posted_context) posted_template_type)).
  { unfold posted_template_type. apply posted_type_formed; [exact checked|..].
    all: change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 20 [] _ empty_context); vm_compute; reflexivity. }
  unfold posted_common_start_reflexivity.
  replace (posted_type W X B p u w a l r) with (posted_template_type[^ [r;l;a;w;u;p;B;X;W]]).
  2: unfold posted_template_type; rewrite sub_posted_type; reflexivity.
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 30); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Local Definition sandwich W X a b l u w r left middle right :=
  square_chain W X a b l u r left (square_chain W X a b u w r middle right).
Local Definition composition_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 7);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)) (v 9) (v 11);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 7)) (v 12)
     (sandwich (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))].
Local Definition composition_type W X a b l u w r left right middle eq :=
  eqT (eqq W X a b l r) eq (sandwich W X a b l u w r left middle right).
Definition sandwich_comparison W X a b l u w r left middle right new eq compare identified :=
  gencoh composition_context
    (composition_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 10) (v 11) (v 12))
    [W;X;a;b;l;u;w;r;left;middle;right;new;eq;compare;identified].
Lemma sandwich_comparison_typed Sigma Gamma W X a b l u w r left middle right new eq compare identified :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) -> derivable Sigma (j_tm Gamma u (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma w (eqm W X a b)) -> derivable Sigma (j_tm Gamma r (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma left (eqq W X a b l u)) -> derivable Sigma (j_tm Gamma middle (eqq W X a b u w)) ->
  derivable Sigma (j_tm Gamma right (eqq W X a b w r)) -> derivable Sigma (j_tm Gamma new (eqq W X a b u w)) ->
  derivable Sigma (j_tm Gamma eq (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma compare (eqT (eqq W X a b u w) middle new)) ->
  derivable Sigma (j_tm Gamma identified (eqT (eqq W X a b l r) eq (sandwich W X a b l u w r left middle right))) ->
  derivable Sigma (j_tm Gamma (sandwich_comparison W X a b l u w r left middle right new eq compare identified)
    (composition_type W X a b l u w r left right new eq)).
Proof.
  intros W_type X_type a_type b_type l_type u_type w_type r_type left_type middle_type right_type new_type eq_type compare_type identified_type.
  set (D := tel_ctx composition_context).
  set (C := composition_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 2)).
  set (args := [identified;compare;eq;new;right;middle;left;r;w;u;l;b;a;X;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
