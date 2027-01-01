(* Projection equations of the raw absolute diagonal at n = -1. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax CompleteSubstitution
  ConePartsSubstitution ConeSubstitution PasteSubstitution Presupposition RunSound
  SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Definition absolute_prop_delta C := delta 1 1 C.
Definition absolute_prop_leg (first : bool) C :=
  gen (parallel_sg 1 1 C) (if first then 1 else 2).
Definition absolute_prop_delta_projection (first : bool) C :=
  cone_beta (parallel_sg 1 1 C) [id_ob C;id_ob C;C] (if first then 1 else 2).

Definition absolute_prop_delta_projection_type first C :=
  eqT (maps [C] C)
    (thenm C (absolute_parallel_apex 1 1 C) C
      (absolute_prop_delta C) (absolute_prop_leg first C))
    (id_ob C).

Local Lemma absolute_prop_delta_projection_template first :
  derivable [] (j_tm [star] (absolute_prop_delta_projection first (var 0))
    (absolute_prop_delta_projection_type first (var 0))).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  destruct first; apply (run_sound [] 35 [] _ empty); vm_compute; reflexivity.
Qed.

Local Lemma absolute_prop_delta_projection_substitution first rho C :
  sub rho (absolute_prop_delta_projection first C) =
  absolute_prop_delta_projection first (sub rho C).
Proof.
  assert (shape : parallel_sg 1 1 C =
    Sg Last [field (maps [var 1] (wk 2 C)) [Some 1];
      field (maps [var 0] (wk 1 C)) [Some 1]; carrier]) by reflexivity.
  assert (signature_action :
    sub_sg rho (Sg Last [field (maps [var 1] (wk 2 C)) [Some 1];
      field (maps [var 0] (wk 1 C)) [Some 1]; carrier]) =
    parallel_sg 1 1 (sub rho C)).
  { rewrite <- shape. apply absolute_parallel_substitution. }
  destruct first; unfold absolute_prop_delta_projection; rewrite shape at 1.
  - pose proof (cone_beta_selected_substitution rho Last
      [field (maps [var 1] (wk 2 C)) [Some 1]] [id_ob C] []
      (maps [var 0] (wk 1 C)) (wk 1 C) (id_ob C) [C]
      eq_refl ltac:(first [apply carrier_cone_base | eapply carrier_cone_field; [apply carrier_cone_base | reflexivity | cbn; lia | cbn; lia]])
      eq_refl ltac:(cbn; lia) ltac:(cbn; lia) eq_refl) as action.
    cbv zeta in action. cbn [app length] in action. rewrite action,signature_action.
    change (sub_args rho [id_ob C;id_ob C;C]) with
      [sub rho (id_ob C);sub rho (id_ob C);sub rho C].
    now rewrite !subst_identity.
  - pose proof (cone_beta_selected_substitution rho Last [] []
      [field (maps [var 0] (wk 1 C)) [Some 1]] (maps [var 1] (wk 2 C)) (wk 2 C)
      (id_ob C) [id_ob C;C]
      eq_refl ltac:(first [apply carrier_cone_base | eapply carrier_cone_field; [apply carrier_cone_base | reflexivity | cbn; lia | cbn; lia]])
      eq_refl ltac:(cbn; lia) ltac:(cbn; lia) eq_refl) as action.
    cbv zeta in action. cbn [app length] in action. rewrite action,signature_action.
    change (sub_args rho [id_ob C;id_ob C;C]) with
      [sub rho (id_ob C);sub rho (id_ob C);sub rho C].
    now rewrite !subst_identity.
Qed.

Lemma absolute_prop_delta_substitution rho C :
  sub rho (absolute_prop_delta C) = absolute_prop_delta (sub rho C).
Proof.
  unfold absolute_prop_delta,delta. cbn [Nat.sub].
  change (sub rho (lft (parallel_sg 1 1 C) [id_ob C;id_ob C;C] 0)) with
    (lft (sub_sg rho (parallel_sg 1 1 C)) [sub rho (id_ob C);sub rho (id_ob C);sub rho C] 0).
  now rewrite absolute_parallel_substitution, !subst_identity.
Qed.

Local Lemma absolute_prop_delta_projection_type_substitution first rho C :
  sub_ty rho (absolute_prop_delta_projection_type first C) =
  absolute_prop_delta_projection_type first (sub rho C).
Proof.
  unfold absolute_prop_delta_projection_type.
  rewrite subst_eqT, subst_thenm, subst_identity, absolute_prop_delta_substitution.
  unfold absolute_parallel_apex,absolute_prop_leg.
  repeat change (sub rho (gen ?P ?i)) with (gen (sub_sg rho P) i).
  now rewrite !absolute_parallel_substitution.
Qed.

Theorem absolute_prop_delta_projection_typed Sigma Gamma first C :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (absolute_prop_delta_projection first C)
    (absolute_prop_delta_projection_type first C)).
Proof.
  intros checked Ct.
  pose proof (derivable_registry_extension [] Sigma _ (absolute_prop_delta_projection_template first)) as template.
  assert (args : derivable Sigma (j_sub Gamma [C] [star])).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|exact Ct].
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args template) as actual.
  now rewrite absolute_prop_delta_projection_substitution,absolute_prop_delta_projection_type_substitution in actual.
Qed.

Local Lemma absolute_prop_delta_template :
  derivable [] (j_tm [star] (absolute_prop_delta (var 0))
    (maps [var 0] (absolute_parallel_apex 1 1 (var 0)))).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 35 [] _ empty). vm_compute. reflexivity.
Qed.

Theorem absolute_prop_delta_typed Sigma Gamma C :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (absolute_prop_delta C) (maps [C] (absolute_parallel_apex 1 1 C))).
Proof.
  intros checked Ct.
  pose proof (derivable_registry_extension [] Sigma _ absolute_prop_delta_template) as template.
  assert (args : derivable Sigma (j_sub Gamma [C] [star])).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|exact Ct].
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args template) as actual.
  change (derivable Sigma (j_tm Gamma (sub (at_ [C]) (absolute_prop_delta (var 0)))
    (maps [C] (gen (sub_sg (at_ [C]) (parallel_sg 1 1 (var 0))) 0)))) in actual.
  now rewrite absolute_prop_delta_substitution, absolute_parallel_substitution in actual.
Qed.
