(* Thm 6 for the residual contraction, with any list of inputs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityTelescopeFormation
  InverseResidualSubstitution Presupposition RenamingInduction RenamingSound RenamingSyntax ResidualFormation
  SourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma residual_point_part lf A C Ws t f :
  (res_part lf (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0))[^ [f]] =
  res_part lf A C Ws t 1 f.
Proof.
  rewrite residual_part_substitution.
  assert (cancel : forall x, sub (at_ [f]) (wk 1 x) = x).
  { exact (SourceSubstitution.subst_args_cancel_wk [f]). }
  assert (cancel_inputs : sub_args (at_ [f]) (wks 1 Ws) = Ws).
  { unfold sub_args, wks. rewrite map_map. transitivity (map (fun x => x) Ws).
    - now apply map_ext.
    - apply map_id. }
  now rewrite !cancel, cancel_inputs.
Qed.

Theorem residual_contraction_point_typing Σ Γ lf A C Ws t T δ :
  telescope_contracts Σ Γ (eRes lf A C Ws t) T δ -> derivable Σ (j_args Γ δ T).
Proof.
  intros [K row inputs]. cbn [contracts_to] in row. injection row as <-.
  cbn [telescope point_ premises] in *.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_empty_iff.
      exact (type_context Σ Γ _ (Forall_inv inputs)).
    + assert (identity : forall i, at_ [] i = var i).
      { intro i. unfold at_. rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r. }
      rewrite (sub_ty_identity _ _ identity).
      eapply derive; [apply r_tm; reflexivity|exact inputs].
  - fold (res_part lf (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0)).
    rewrite residual_point_part.
    eapply derive; [apply r_tm; reflexivity|exact inputs].
Qed.

Local Lemma weaken_residual_input (lf : bool) A C Ws :
  wk_ty 1 (maps (if lf then A :: Ws else Ws ++ [A]) C) =
  maps (if lf then wk 1 A :: wks 1 Ws else wks 1 Ws ++ [wk 1 A]) (wk 1 C).
Proof.
  destruct lf; [reflexivity|].
  change (maps (wks 1 (Ws ++ [A])) (wk 1 C) = maps (wks 1 Ws ++ [wk 1 A]) (wk 1 C)).
  unfold wks. now rewrite map_app.
Qed.

Local Lemma weaken_residual_target lf A C Ws :
  wk_ty 1 (maps Ws (resid lf A C)) = maps (wks 1 Ws) (resid lf (wk 1 A) (wk 1 C)).
Proof.
  change (maps (wks 1 Ws) (wk 1 (resid lf A C)) = maps (wks 1 Ws) (resid lf (wk 1 A) (wk 1 C))).
  now rewrite !wk_as_sub, residual_object_substitution.
Qed.

Theorem residual_telescope_formation Σ Γ lf A C Ws t T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eRes lf A C Ws t) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contracted. split.
  2: exact (residual_contraction_point_typing Σ Γ lf A C Ws t T δ contracted).
  destruct contracted as [K row inputs]. cbn [contracts_to] in row. injection row as <-.
  cbn [telescope premises app] in *.
  set (R := maps Ws (resid lf A C)).
  assert (formed_R : derivable Σ (j_ty Γ R)).
  { exact (residual_object_rule_formation Σ Γ lf A C Ws t R _ checked eq_refl inputs). }
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend Σ Γ R formed_R) as extended.
  apply ContractionReflexivityTyping.reflexivity_context_extend.
  apply residual_part_formation; [exact checked| | |].
  - rewrite <- weaken_residual_input.
    pose proof (derivable_renaming_aligned Σ checked _ (Forall_inv inputs) Γ (R :: Γ) []
      (Nat.add 1) eq_refl (typed_renaming_weaken Σ Γ [R] extended)) as image.
    cbn [ren_prefix app length] in image.
    now rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add 1))) in image.
  - rewrite <- weaken_residual_input.
    exact (weaken_typed_term_aligned Σ Γ [R] t _ checked extended (Forall_inv (Forall_inv_tail inputs))).
  - rewrite <- weaken_residual_target.
    exact (variable_derivable Σ (R :: Γ) 0 R extended eq_refl).
Qed.

Theorem residual_contraction_beta_formation Σ Γ lf A C Ws t D p B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (conb (eRes lf A C Ws t) D p) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked.
  apply contraction_beta_formation_from_point; [exact checked|].
  exact (residual_contraction_point_typing Σ Γ lf A C Ws t).
Qed.
