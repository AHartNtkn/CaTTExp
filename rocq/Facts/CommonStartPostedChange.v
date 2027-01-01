(* Naturality of common-start comparison under unary postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  CommonStartSquareFactorization DiagonalPathComparison DiagonalRetractionPasting
  DiagonalPathSubstitution CommonStartReflexiveComparison ConeSubstitution NamedTermSubstitution PasteSubstitution PostUnaryEqComparison Presupposition PullbackConeComparison
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition sent W X B p a b r s e :=
  term (post_unary_eq_comparison W X B a b r s e p).
Local Definition parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 4) (v 6);
   eqq (v 0) (v 1) (v 4) (v 6) (v 8) (v 9)].
Local Definition naturality_type W X B p u a b l r s e :=
  let U := thenm W X B u p in let A := thenm W X B a p in let C := thenm W X B b p in
  let L := post W X B u a p l in let R := post W X B u b p r in let S := post W X B u b p s in
  let h := common_start W X u a b l r in let k := common_start W X u a b l s in
  let H := post W X B a b p h in let K := post W X B a b p k in
  let I := common_start W B U A C L R in let J := common_start W B U A C L S in
  eqT (eqq W B A C H J)
    (PullbackConeComparison.square_chain W B A C H I J
      (posted_common_start W X B p u a b l r)
      (common_start_change_right W B U A C L R S (sent W X B p u b r s e)))
    (PullbackConeComparison.square_chain W B A C H K J
      (sent W X B p a b h k (common_start_change_right W X u a b l r s e))
      (posted_common_start W X B p u a b l s)).
Definition common_start_posted_change W X B p u a b l r s e :=
  coh (tel_ctx parameters) (naturality_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [e;s;r;l;b;a;u;p;B;X;W].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma sub_change f W B u a b l r s E :
  sub f (common_start_change_right W B u a b l r s E) =
  common_start_change_right (sub f W) (sub f B) (sub f u) (sub f a) (sub f b)
    (sub f l) (sub f r) (sub f s) (sub f E).
Proof. unfold common_start_change_right; now rewrite subst_gencoh. Qed.
Local Lemma sub_sent f W X B p a b r s E :
  sub f (sent W X B p a b r s E) =
  sent (sub f W) (sub f X) (sub f B) (sub f p) (sub f a) (sub f b) (sub f r) (sub f s) (sub f E).
Proof.
  unfold sent.
  change (term (sub_cel f (post_unary_eq_comparison W X B a b r s E p)) =
    term (post_unary_eq_comparison (sub f W) (sub f X) (sub f B)
      (sub f a) (sub f b) (sub f r) (sub f s) (sub f E) (sub f p))).
  now rewrite post_unary_eq_comparison_substitution.
Qed.
Local Lemma naturality_substitution f W X B p u a b l r s e :
  sub_ty f (naturality_type W X B p u a b l r s e) =
  naturality_type (sub f W) (sub f X) (sub f B) (sub f p) (sub f u) (sub f a) (sub f b)
    (sub f l) (sub f r) (sub f s) (sub f e).
Proof.
  unfold naturality_type; cbv zeta.
  rewrite subst_eqT, subst_eqq, !CommonStartReflexiveComparison.sub_square_chain,
    !CommonStartReflexiveComparison.sub_posted_common_start.
  rewrite !sub_change, !sub_sent, !sub_change,
    !CommonStartReflexiveComparison.sub_common_start,
    !CommonStartReflexiveComparison.sub_post, !CommonStartReflexiveComparison.sub_common_start, !subst_thenm.
  reflexivity.
Qed.
Local Opaque naturality_type.
Theorem common_start_posted_change_typed Sigma Gamma W X B p u a b l r s e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma r (eqm W X u b)) -> derivable Sigma (j_tm Gamma s (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma e (eqq W X u b r s)) ->
  derivable Sigma (j_tm Gamma (common_start_posted_change W X B p u a b l r s e)
    (naturality_type W X B p u a b l r s e)).
Proof.
  intros W_type X_type B_type p_type u_type a_type b_type l_type r_type s_type e_type.
  set (D := tel_ctx parameters).
  set (C := naturality_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;s;r;l;b;a;u;p;B;X;W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). vm_compute. reflexivity. }
  replace (naturality_type W X B p u a b l r s e) with (C[^ args]).
  2: unfold C; rewrite naturality_substitution; reflexivity.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
