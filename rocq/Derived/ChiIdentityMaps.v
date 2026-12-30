(* The fibration comparison and its reverse map at an identity lift. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution FibrationSubstitution NamedTermSubstitution
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import InvertibleUnaryLift.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chi_parameters sign side :=
  [arrv sign side (v 2) (v 5) (v 1) (v 0); mapT (v 1) (v 4); mapT (v 0) (v 3); star;
   mapT (v 1) (v 0); star; star].

Definition chi_map_type sign side E X p T u u' a :=
  mapT (gen (Lsg sign side T E u') 0) (gen (Rsg sign side E X p T u u' a) 0).

Local Lemma chi_map_type_substitution f sign side E X p T u u' a :
  sub_ty f (chi_map_type sign side E X p T u u' a) =
  chi_map_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold chi_map_type, mapT. cbn [sub_ty tr_ty map tr_tm]. fold sub sub_sg.
  now rewrite lsg_substitution, rsg_substitution.
Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma chi_map_template Σ sign side :
  derivable Σ (j_tm (chi_parameters sign side) (chi sign side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (chi_map_type sign side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 60 [] _ empty_context). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem chi_map_typed Σ Γ sign side E X p T u u' a :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_tm Γ a (arrv sign side T E u u')) ->
  derivable Σ (j_tm Γ (chi sign side E X p T u u' a) (chi_map_type sign side E X p T u u' a)).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed u'_typed a_typed.
  pose proof (chi_map_template Σ sign side) as template.
  assert (input : derivable Σ (j_sub Γ [a; u'; u; T; p; X; E] (chi_parameters sign side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold chi_parameters. destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ E_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  now rewrite FibrationSubstitution.chi_substitution, chi_map_type_substitution in instance.
Qed.

Definition identity_chi_reverse sign side E X p T u :=
  let R := Rsg sign side E X p T u u (identity_lift_arrow side T E u) in
  lft (Lsg sign side T E u) [gen R 3; gen R 2; gen R 1; gen R 0] 0.

Definition identity_chi_reverse_type sign side E X p T u :=
  let R := Rsg sign side E X p T u u (identity_lift_arrow side T E u) in
  mapT (gen R 0) (gen (Lsg sign side T E u) 0).

Local Lemma identity_chi_reverse_substitution f sign side E X p T u :
  sub f (identity_chi_reverse sign side E X p T u) =
  identity_chi_reverse sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u).
Proof.
  unfold identity_chi_reverse. cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite lsg_substitution, !rsg_substitution. unfold identity_lift_arrow. now rewrite subst_idt.
Qed.

Local Lemma identity_chi_reverse_type_substitution f sign side E X p T u :
  sub_ty f (identity_chi_reverse_type sign side E X p T u) =
  identity_chi_reverse_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u).
Proof.
  unfold identity_chi_reverse_type, mapT. cbn [sub_ty tr_ty map tr_tm]. fold sub sub_sg.
  rewrite lsg_substitution, rsg_substitution. unfold identity_lift_arrow. now rewrite subst_idt.
Qed.

Local Definition reverse_parameters := [mapT (v 0) (v 3); star; mapT (v 1) (v 0); star; star].

Local Lemma reverse_template Σ sign side :
  derivable Σ (j_tm reverse_parameters (identity_chi_reverse sign side (v 4) (v 3) (v 2) (v 1) (v 0))
    (identity_chi_reverse_type sign side (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 60 [] _ empty_context). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem identity_chi_reverse_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ (identity_chi_reverse sign side E X p T u) (identity_chi_reverse_type sign side E X p T u)).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed.
  pose proof (reverse_template Σ sign side) as template.
  assert (input : derivable Σ (j_sub Γ [u; T; p; X; E] reverse_parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold reverse_parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ E_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  now rewrite identity_chi_reverse_substitution, identity_chi_reverse_type_substitution in instance.
Qed.
