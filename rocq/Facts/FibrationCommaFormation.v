(* Formation of the comma of a projection and its cone lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution InverseResidualSubstitution
  PasteSubstitution Presupposition PullConeSubstitution RunSound SignatureOverCellPartsSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Abbreviation v := var.
Local Definition comma_parameters := [mapT (v 1) (v 0); star; star].
Local Definition lift_parameters o s :=
  [arrv o s (v 2) (v 4) (thenm (v 2) (v 5) (v 4) (v 1) (v 3)) (v 0);
   mapT (v 1) (v 3); mapT (v 0) (v 3); star] ++ comma_parameters.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma comma_template o s :
  let E := v 2 in let X := v 1 in let p := v 0 in
  let Q := comma_sg o s E X p in let T := gen Q 0 in
  derivable [] (j_tm comma_parameters T star) /\
  derivable [] (j_tm comma_parameters (gen Q 1) (mapT T E)) /\
  derivable [] (j_tm comma_parameters (gen Q 2) (mapT T X)) /\
  derivable [] (j_tm comma_parameters (gen Q 3)
    (arrv o s T X (thenm T E X (gen Q 1) p) (gen Q 2))).
Proof.
  cbn zeta. repeat split; apply (run_sound [] 35 [] _ empty_context).
  all: destruct o, s; vm_compute; reflexivity.
Qed.

Local Lemma comma_cell_type_substitution f o s W X a b :
  sub_ty f (arrv o s W X a b) =
  arrv o s (sub f W) (sub f X) (sub f a) (sub f b).
Proof. now destruct o. Qed.

Theorem fibration_comma_typed Σ Γ o s E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let Q := comma_sg o s E X p in let T := gen Q 0 in
  derivable Σ (j_tm Γ T star) /\
  derivable Σ (j_tm Γ (gen Q 1) (mapT T E)) /\
  derivable Σ (j_tm Γ (gen Q 2) (mapT T X)) /\
  derivable Σ (j_tm Γ (gen Q 3) (arrv o s T X (thenm T E X (gen Q 1) p) (gen Q 2))).
Proof.
  intros checked total base projection Q T.
  destruct (comma_template o s) as (first & second & third & fourth).
  pose proof (derivable_registry_extension [] Σ _ first) as template.
  assert (args : derivable Σ (j_sub Γ [p; X; E] comma_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ total). }
  assert (run : forall t A, derivable [] (j_tm comma_parameters t A) ->
    derivable Σ (j_tm Γ (t[! [p; X; E]]) (A[^ [p; X; E]]))).
  { intros t A typed. eapply substitute_complete_term; [exact checked|exact args|].
    now apply (derivable_registry_extension [] Σ). }
  specialize (run _ _ first) as a.
  specialize (run _ _ second) as b.
  specialize (run _ _ third) as c.
  specialize (run _ _ fourth) as d.
  cbv zeta in a, b, c, d.
  unfold mapT in b, c. rewrite InverseResidualSubstitution.subst_maps in b, c.
  rewrite comma_cell_type_substitution, PasteSubstitution.subst_thenm in d.
  cbn [sub_args map] in b, c.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in a.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in b.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in c.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in d.
  exact (conj a (conj b (conj c d))).
Qed.

Local Lemma first_beta_substitution f variance side E X p args :
  length args = 4 ->
  sub f (cone_beta (comma_sg variance side E X p) args 1) =
  cone_beta (comma_sg variance side (sub f E) (sub f X) (sub f p)) (sub_args f args) 1.
Proof.
  intro width. rewrite <- FibrationSubstitution.comma_sig_substitution.
  apply PullConeSubstitution.cone_beta_carrier_cone_substitution.
  - apply SignatureOverCellPartsSubstitution.comma_signature_carrier_cone.
  - rewrite width. now destruct variance, side.
  - destruct variance, side; change (0 < 1 < 4); lia.
Qed.

Local Lemma comma_lift_template o s :
  let E := v 6 in let X := v 5 in let p := v 4 in
  let W := v 3 in let e := v 2 in let f := v 1 in let phi := v 0 in
  let Q := comma_sg o s E X p in let args := [phi; f; e; W] in
  derivable [] (j_tm (lift_parameters o s) (lft Q args 0) (mapT W (gen Q 0))) /\
  derivable [] (j_tm (lift_parameters o s) (cone_beta Q args 1)
    (eqm W E (thenm W (gen Q 0) E (lft Q args 0) (gen Q 1)) e)) /\
  derivable [] (j_tm (lift_parameters o s) (cone_beta Q args 2)
    (eqm W X (thenm W (gen Q 0) X (lft Q args 0) (gen Q 2)) f)).
Proof.
  cbn zeta. repeat split.
  - apply (run_sound [] 50 [] _ empty_context). destruct o, s; vm_compute; reflexivity.
  - apply (run_sound [] 50 [] _ empty_context). destruct o, s; vm_compute; reflexivity.
  - apply (run_sound [] 50 [] _ empty_context). destruct o, s; vm_compute; reflexivity.
Qed.

Theorem fibration_comma_lift_typed Σ Γ o s E X p W e f phi :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ f (mapT W X)) ->
  derivable Σ (j_tm Γ phi (arrv o s W X (thenm W E X e p) f)) ->
  let Q := comma_sg o s E X p in let args := [phi; f; e; W] in
  derivable Σ (j_tm Γ (lft Q args 0) (mapT W (gen Q 0))) /\
  derivable Σ (j_tm Γ (cone_beta Q args 1)
    (eqm W E (thenm W (gen Q 0) E (lft Q args 0) (gen Q 1)) e)) /\
  derivable Σ (j_tm Γ (cone_beta Q args 2)
    (eqm W X (thenm W (gen Q 0) X (lft Q args 0) (gen Q 2)) f)).
Proof.
  intros checked total base project source first second arrow Q args.
  destruct (comma_lift_template o s) as (map_template & first_template & second_template).
  pose proof (derivable_registry_extension [] Σ _ map_template) as template.
  assert (arguments : derivable Σ (j_sub Γ [phi; f; e; W; p; X; E] (lift_parameters o s))).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - destruct o; repeat (apply arguments_ext_iff; split; [|assumption]);
        apply arguments_empty_iff; exact (term_context _ _ _ _ total). }
  assert (run : forall t A, derivable [] (j_tm (lift_parameters o s) t A) ->
    derivable Σ (j_tm Γ (t[! [phi; f; e; W; p; X; E]]) (A[^ [phi; f; e; W; p; X; E]]))).
  { intros t A typed. eapply substitute_complete_term; [exact checked|exact arguments|].
    now apply (derivable_registry_extension [] Σ). }
  specialize (run _ _ map_template) as a.
  specialize (run _ _ first_template) as b.
  specialize (run _ _ second_template) as c.
  cbv zeta in a, b, c.
  unfold mapT in a. rewrite InverseResidualSubstitution.subst_maps in a.
  rewrite first_beta_substitution in b by reflexivity.
  rewrite SignatureOverCellPartsSubstitution.comma_cone_beta_substitution in c by reflexivity.
  rewrite subst_eqm, subst_thenm in b, c.
  rewrite !SignatureOverCellPartsSubstitution.lft_comma_substitution in a, b, c.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in a.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in b.
  repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in c.
  exact (conj a (conj b c)).
Qed.
