(* Contract a morphism from the supplied cone to the universal cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations LiftRenaming MorphismPrefixFormation MorphismTelescopeFormation
  Presupposition PullbackFormation PullbackMorphismFormation RecordedSignatureFormation RecordedSignatureSyntax ResidualFormation RenamingSound
  SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Section PullbackCone.
Context (E S X p t W e x square : tm).
Local Definition P := pull_sg E S X p t.
Local Definition args := [square; x; e; W].
Local Definition U := gen P 0.
Local Definition center := into_pull E S X p t W e x square.
Local Definition T := mor_ctx P args (gens P) (one_mor Last (entries P) args).
Local Definition motive := eqT (wk_ty 4 (mapT W U)) (wk 4 center) (var 3).

Definition pullback_cone_to_center h :=
  con (ordinary_motive (eLift P args)) motive (reflT (mapT W U) center) h.

Local Lemma motive_instance h : length h = 4 ->
  motive[^ h] = eqm W U center (nth 3 h (var 0)).
Proof.
  destruct h as [|h3 [|h2 [|h1 [|h0 [|extra tail]]]]]; intro width; try discriminate.
  unfold motive. rewrite ConeSubstitution.subst_eqT.
  change (eqm ((wk (length [h3; h2; h1; h0]) W)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) U)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) center)[! [h3; h2; h1; h0]]) h0 = eqm W U center h0).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem pullback_cone_to_center_typed Σ Γ h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W S)) ->
  derivable Σ (j_tm Γ square (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Σ (j_args Γ h T) ->
  derivable Σ (j_tm Γ (pullback_cone_to_center h) (eqm W U center (nth 3 h (var 0)))).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type square_type h_type.
  pose proof (into_pull_typed Σ Γ E S X p t W e x square
    registry E_type S_type X_type p_type t_type W_type e_type x_type square_type) as center_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  assert (signature : last_signature_over Σ Γ (entries P)) by (unfold P; now apply pull_signature_formed).
  pose proof (generated_structure_typed Σ Γ Last _ signature) as universal.
  change (derivable Σ (j_args Γ (gens P) (sg_ctx (entries P)))) in universal.
  apply signature_over_iff in signature as signature_premises.
  pose proof (Forall_inv (Forall_inv_tail signature_premises)) as formed_signature.
  change (derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ))) in formed_signature.
  assert (args_typed : derivable Σ (j_args Γ args (sg_ctx (entries P)))).
  { apply term_derivation_iff in center_type as [ps [computed checked]].
    unfold into_pull in computed. fold P args in computed.
    rewrite LiftRenaming.lift_row in computed.
    change (0 <? sg_mor P) with true in computed.
    pose proof (f_equal (option_map fst) computed) as exact_premises.
    cbn [option_map fst] in exact_premises.
    injection exact_premises as <-.
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))). }
  destruct (operation_morphism_context_and_identity Σ registry _ (pullback_operation_entries E S X p t))
    as [form_morphism _].
  pose proof (form_morphism Γ Last args (gens P) formed_signature args_typed universal) as frame.
  change (derivable Σ (j_ctx (T ++ Γ))) in frame.
  assert (width : length T = 4) by reflexivity.
  assert (map_type : derivable Σ (j_ty Γ (mapT W U))).
  { apply maps_formation_iff. repeat split; try assumption.
    - exact (term_context _ _ _ _ W_type).
    - now constructor. }
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame W_type) as shifted_W.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame U_type) as shifted_U.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame center_type) as shifted_center.
  rewrite width in shifted_W, shifted_U, shifted_center.
  assert (motive_type : derivable Σ (j_ty (T ++ Γ) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap; [|exact shifted_center|].
    - apply maps_formation_iff. repeat split; try assumption. now constructor.
    - apply variable_derivable; [exact frame|].
      replace (mapT W U) with (mapT (wk 0 W) (wk 0 U)) by now rewrite !wk_zero.
      reflexivity. }
  assert (point_type : derivable Σ (j_tm Γ (reflT (mapT W U) center) (motive[^ lifts P args 4]))).
  { rewrite motive_instance by reflexivity.
    change (derivable Σ (j_tm Γ (refl_at 1 (mapT W U) center) (eqm W U center center))).
    apply (refl_at_typed Σ Γ 1 (mapT W U) center center).
    exact (equality_type_formation_at_last_gap Σ Γ (mapT W U) center center map_type center_type center_type). }
  pose proof (arguments_length _ _ _ _ h_type) as h_width. rewrite width in h_width.
  rewrite <- (motive_instance h h_width).
  unfold pullback_cone_to_center.
  apply arguments_premises_iff in args_typed as (ps & computed & checked).
  eapply derive.
  - apply r_tm. cbn [rule_tm motive_tel contracts_to].
    change (subst_ok Γ args (sg_ctx (entries P)) = Some ps) in computed.
    rewrite computed. reflexivity.
  - apply Forall_app. split.
    + change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ ps)).
      now apply Forall_app.
    + change (Forall (derivable Σ) [j_ty (T ++ Γ) motive; j_side (s_maps motive);
        j_tm Γ (reflT (mapT W U) center) (motive[^ lifts P args 4]); j_args Γ h T]).
      constructor; [exact motive_type|].
      constructor; [eapply derive; [apply r_side; exact I|constructor]|now repeat constructor].
Qed.
Theorem pullback_cone_morphism_arguments_typed Σ Γ h0 h1 h2 h3 :
  definitions_ok Σ -> last_signature_over Σ Γ (entries P) ->
  let ones := one_mor Last (entries P) args in
  derivable Σ (j_tm Γ h0 (mor_ty Last (entries P) 0 args (gens P) [] ones)) ->
  derivable Σ (j_tm Γ h1 (mor_ty Last (entries P) 1 args (gens P) [h0] ones)) ->
  derivable Σ (j_tm Γ h2 (mor_ty Last (entries P) 2 args (gens P) [h1; h0] ones)) ->
  derivable Σ (j_tm Γ h3 (mor_ty Last (entries P) 3 args (gens P) [h2; h1; h0] ones)) ->
  derivable Σ (j_args Γ [h3; h2; h1; h0] T).
Proof.
  intros registry signature ones h0_type h1_type h2_type h3_type.
  apply signature_over_iff in signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (operation_signature_scopes Σ Γ Last _ registry (pullback_operation_entries E S X p t) formed)
    as (placed & scope & display).
  assert (instantiate : forall j h, j < 4 -> length h = j ->
    (numbered_morphism_type P args (gens P) ones j)[^ h] = mor_ty Last (entries P) j args (gens P) h ones).
  { intros j h inside width. unfold numbered_morphism_type.
    change (dir_of P) with Last. change P with (Sg Last (entries P)) at 1.
    apply (instantiate_indexed_morphism_type (length Γ)); try assumption;
      try (change (j < 4); exact inside); try reflexivity. }
  change (derivable Σ (j_args Γ [h3; h2; h1; h0] (morphism_prefix P args (gens P) ones 4))).
  repeat rewrite morphism_prefix_extend.
  change (morphism_prefix P args (gens P) ones 0) with ([] : list ty).
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h3_type].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h2_type].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h1_type].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h0_type].
  apply arguments_empty_iff. exact (term_context _ _ _ _ h0_type).
Qed.
End PullbackCone.
