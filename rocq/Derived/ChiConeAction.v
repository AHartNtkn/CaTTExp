(* The pointwise action of χ on the entries of a left cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution
  NamedTermSubstitution PasteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityCancellation InvertibleUnaryLift.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_cone_arguments sign side E X p T u u' a W t z m :=
  let tu := thenm W T E t u in let tu' := thenm W T E t u' in
  let j := pre W t (celv sign side T E u u' a) in
  let w := celv sign side W E tu' z m in
  [distr sign side W E tu tu' (term j) z m X p; term (postc w X p); term (thenv sign j w); z; t; W].

Definition chi_cone_lift sign side E X p T u u' a W t z m :=
  lft (Rsg sign side E X p T u u' a) (chi_cone_arguments sign side E X p T u u' a W t z m) 0.

Lemma chi_at_generators sign side E X p T u u' a :
  let L := Lsg sign side T E u' in chi sign side E X p T u u' a =
    chi_cone_lift sign side E X p T u u' a (gen L 0) (gen L 1) (gen L 2) (gen L 3).
Proof. reflexivity. Qed.

Lemma chi_cone_arguments_substitution f sign side E X p T u u' a W t z m :
  sub_args f (chi_cone_arguments sign side E X p T u u' a W t z m) =
  chi_cone_arguments sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u)
    (sub f u') (sub f a) (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold chi_cone_arguments. cbv zeta.
  pose proof (pre_celv_substitution f sign side W t T E u u' a) as whisked.
  assert (posted := f_equal term (postc_celv_substitution f sign side W E (thenm W T E t u') z m X p)).
  assert (composed := f_equal term (thenv_one_substitution f sign
    (pre W t (celv sign side T E u u' a))
    (celv sign side W E (thenm W T E t u') z m)
    (pre_celv_dimension _ _ _ _ _ _ _ _ _) (celv_dimension _ _ _ _ _ _ _))).
  cbn [sub_cel term] in posted, composed.
  cbn [sub_args map]. fold sub.
  rewrite FibrationSubstitution.distr_substitution, posted, composed.
  rewrite whisked, celv_substitution, !subst_thenm.
  pose proof (f_equal term whisked) as head. cbn [sub_cel term] in head.
  now rewrite head.
Qed.

Lemma chi_cone_lift_substitution f sign side E X p T u u' a W t z m :
  sub f (chi_cone_lift sign side E X p T u u' a W t z m) =
  chi_cone_lift sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold chi_cone_lift.
  change (lft (sub_sg f (Rsg sign side E X p T u u' a))
    (sub_args f (chi_cone_arguments sign side E X p T u u' a W t z m)) 0 =
    lft (Rsg sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a))
      (chi_cone_arguments sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
        (sub f W) (sub f t) (sub f z) (sub f m)) 0).
  now rewrite rsg_substitution, chi_cone_arguments_substitution.
Qed.

Local Definition cone_parameters sign side := tel_ctx
  [star; star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 0);
    arrv sign side (v 3) (v 0) (v 4) (v 5);
    star; mapT (v 7) (v 3); mapT (v 7) (v 0);
    arrv sign side (v 7) (v 0) (thenm (v 7) (v 3) (v 0) (v 8) (v 5)) (v 9)].

Local Lemma chi_cone_lift_template Σ sign side :
  derivable Σ (j_tm (cone_parameters sign side)
    (chi_cone_lift sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (mapT (v 3) (gen (Rsg sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4)) 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 60 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem chi_cone_lift_typed Σ Γ sign side E X p T u u' a W t z m :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_tm Γ a (arrv sign side T E u u')) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv sign side W E (thenm W T E t u') z)) ->
  derivable Σ (j_tm Γ (chi_cone_lift sign side E X p T u u' a W t z m)
    (mapT W (gen (Rsg sign side E X p T u u' a) 0))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed u'_typed a_typed W_typed t_typed z_typed m_typed.
  pose proof (chi_cone_lift_template Σ sign side) as template.
  set (args := [m; z; t; W; a; u'; u; T; p; X; E]).
  assert (input : derivable Σ (j_sub Γ args (cone_parameters sign side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, cone_parameters. destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ E_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as typed.
  rewrite chi_cone_lift_substitution in typed.
  change (derivable Σ (j_tm Γ (chi_cone_lift sign side E X p T u u' a W t z m)
    (mapT W (gen (sub_sg (at_ args) (Rsg sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4))) 0)))) in typed.
  now rewrite rsg_substitution in typed.
Qed.

Definition chi_cone_image sign side E X p T u W t z m :=
  chi_cone_arguments sign side E X p T u u (identity_lift_arrow side T E u) W t z m.

Definition chi_into_right sign side E X p T u W t z m :=
  chi_cone_lift sign side E X p T u u (identity_lift_arrow side T E u) W t z m.

Local Lemma identity_R_substitution f sign side E X p T u :
  sub_sg f (identity_chi_right sign side E X p T u) =
  identity_chi_right sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u).
Proof. unfold identity_chi_right, identity_lift_arrow. now rewrite rsg_substitution, subst_idt. Qed.

Local Lemma into_right_substitution f sign side E X p T u W t z m :
  sub f (chi_into_right sign side E X p T u W t z m) =
  chi_into_right sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u)
    (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold chi_into_right.
  now rewrite chi_cone_lift_substitution, ChiIdentityCancellation.identity_lift_arrow_substitution.
Qed.

Theorem chi_into_right_typed Σ Γ sign side E X p T u W t z m :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ t (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv sign side W E (thenm W T E t u) z)) ->
  derivable Σ (j_tm Γ (chi_into_right sign side E X p T u W t z m)
    (mapT W (gen (identity_chi_right sign side E X p T u) 0))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed W_typed t_typed z_typed m_typed.
  assert (identity_type : derivable Σ (j_tm Γ (identity_lift_arrow side T E u) (arrv sign side T E u u))).
  { destruct sign; exact (identity_lift_arrow_typed Σ Γ side T E u T_typed E_typed u_typed). }
  exact (chi_cone_lift_typed Σ Γ sign side E X p T u u _ W t z m checked E_typed X_typed p_typed
    T_typed u_typed u_typed identity_type W_typed t_typed z_typed m_typed).
Qed.
