(* A comparison of two readback cones induces a comparison of their paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DiagonalIdentityComparison DiagonalPathComparison DiagonalPathReadback
  Presupposition ProductProjectionTyping PullbackConeComparison PullbackFormation ResultTypeFormation
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)].
Local Definition comparison_type W D c f g k z target :=
  eqq W D f g
    (chain W D f c g (reverse_map_equality W D c f k) target)
    (chain W D f c g (reverse_map_equality W D c f z) target).
Local Definition comparison W D c f g k z target e :=
  gencoh parameters (comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;D;c;f;g;k;z;target;e].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma comparison_typed Sigma Gamma W D c f g k z target e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma c (mapT W D)) -> derivable Sigma (j_tm Gamma f (mapT W D)) ->
  derivable Sigma (j_tm Gamma g (mapT W D)) ->
  derivable Sigma (j_tm Gamma k (eqm W D c f)) -> derivable Sigma (j_tm Gamma z (eqm W D c f)) ->
  derivable Sigma (j_tm Gamma target (eqm W D c g)) -> derivable Sigma (j_tm Gamma e (eqq W D c f k z)) ->
  derivable Sigma (j_tm Gamma (comparison W D c f g k z target e) (comparison_type W D c f g k z target)).
Proof.
  intros W_type D_type c_type f_type g_type k_type z_type target_type e_type.
  set (D0 := tel_ctx parameters).
  set (C := comparison_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [e;target;z;k;g;f;c;D;W]).
  assert (formed : derivable Sigma (j_ty D0 C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D0 C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 22); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
Section Comparison.
Context (W X B p b f : tm).
Local Definition D := pull X X B p p.
Local Definition g := thenm W X D b (diagonal X B p).
Local Definition center := DiagonalPathReadback.center W X B p b.
Local Definition cone := diagonal_path_readback_leg W X B p b f.
Local Definition path := diagonal_path_readback W X B p b f.
Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Theorem diagonal_path_readback_change Sigma Gamma k z e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W D)) ->
  derivable Sigma (j_tm Gamma k (eqm W D f g)) -> derivable Sigma (j_tm Gamma z (eqm W D f g)) ->
  derivable Sigma (j_tm Gamma e (eqq W D center f (cone k) (cone z))) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqq W D f g k z)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type k_type z_type e_type.
  endpoints checked e_type cone_k_type cone_z_type.
  endpoints checked cone_k_type center_type unused_map.
  endpoints checked k_type unused_f_map g_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type g_type) as refl_type.
  pose proof (diagonal_path_readback_leg_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type g_type refl_type) as target_type.
  pose proof (comparison_typed _ _ _ _ _ _ _ _ _ _ _ W_type D_type center_type f_type g_type
    cone_k_type cone_z_type target_type e_type) as comparison_type.
  destruct (diagonal_path_readback_agrees _ _ _ _ _ _ _ _ _ checked W_type X_type B_type p_type b_type f_type k_type)
    as [before before_type].
  destruct (diagonal_path_readback_agrees _ _ _ _ _ _ _ _ _ checked W_type X_type B_type p_type b_type f_type z_type)
    as [after after_type].
  endpoints checked before_type path_k_type ignored.
  endpoints checked after_type path_z_type ignored'.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _ W_type D_type f_type g_type
    path_k_type k_type before_type) as start.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type D_type f_type g_type k_type path_k_type path_z_type start comparison_type) as middle.
  eexists. exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type D_type f_type g_type k_type path_z_type z_type middle after_type).
Qed.
End Comparison.
