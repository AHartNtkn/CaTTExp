(* Reindex the outgoing arrow in the left cone of a restricted χ. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution NamedTermSubstitution
  PasteSubstitution PostcompositionSubstitution Presupposition PullbackLiftTotalArrow RunSound
  SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRestrictionEquation.
Import ListNotations.
Local Abbreviation v := var.

Definition restricted_chi_left variance side E T u V h :=
  Lsg variance side V E (thenm V T E h u).

Definition chi_left_restriction_arguments variance side E T u V h W t z m :=
  [restrict_m variance side E T u V h W t z m; z; thenm W V T t h; W].

Definition chi_left_restriction variance side E T u V h :=
  let L := restricted_chi_left variance side E T u V h in
  lft (Lsg variance side T E u)
    (chi_left_restriction_arguments variance side E T u V h (gen L 0) (gen L 1) (gen L 2) (gen L 3)) 0.

Local Definition chi_left_restriction_type variance side E T u V h :=
  mapT (gen (restricted_chi_left variance side E T u V h) 0) (gen (Lsg variance side T E u) 0).

Lemma restrict_m_substitution f variance side E T u V h W t z m :
  sub f (restrict_m variance side E T u V h W t z m) =
  restrict_m variance side (sub f E) (sub f T) (sub f u) (sub f V) (sub f h)
    (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold restrict_m, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.reassociate, ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_,
    PullbackLiftTotalArrow.move_lift_leg.
  destruct variance; rewrite move_unary_arrow_substitution, !subst_thenm, subst_assoc3, subst_reflT;
    reflexivity.
Qed.

Local Lemma restricted_chi_left_substitution f variance side E T u V h :
  sub_sg f (restricted_chi_left variance side E T u V h) =
  restricted_chi_left variance side (sub f E) (sub f T) (sub f u) (sub f V) (sub f h).
Proof. unfold restricted_chi_left. now rewrite lsg_substitution, subst_thenm. Qed.

Lemma chi_left_restriction_substitution f variance side E T u V h :
  sub f (chi_left_restriction variance side E T u V h) =
  chi_left_restriction variance side (sub f E) (sub f T) (sub f u) (sub f V) (sub f h).
Proof.
  unfold chi_left_restriction, chi_left_restriction_arguments.
  cbv zeta. cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite lsg_substitution, restrict_m_substitution, subst_thenm.
  cbn [sub tr_tm]. fold sub_sg.
  now rewrite !restricted_chi_left_substitution.
Qed.

Local Lemma chi_left_restriction_type_substitution f variance side E T u V h :
  sub_ty f (chi_left_restriction_type variance side E T u V h) =
  chi_left_restriction_type variance side (sub f E) (sub f T) (sub f u) (sub f V) (sub f h).
Proof.
  unfold chi_left_restriction_type, mapT. cbn [sub_ty tr_ty map tr_tm]. fold sub sub_sg.
  now rewrite restricted_chi_left_substitution, lsg_substitution.
Qed.

Local Definition parameters := tel_ctx [star; star; mapT (v 1) (v 0); star; mapT (v 3) (v 1)].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma template variance side :
  derivable [] (j_tm parameters
    (chi_left_restriction variance side (v 4) (v 3) (v 2) (v 1) (v 0))
    (chi_left_restriction_type variance side (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof. destruct variance, side; apply (run_sound [] 58 [] _ empty_context); vm_compute; reflexivity. Qed.

Theorem chi_left_restriction_typed Sigma Gamma variance side E T u V h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma (chi_left_restriction variance side E T u V h)
    (chi_left_restriction_type variance side E T u V h)).
Proof.
  intros registry E_type T_type u_type V_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ (template variance side)) as formed.
  assert (input : derivable Sigma (j_sub Gamma [h; V; u; T; E] parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ formed)|].
    unfold parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input formed) as result.
  now rewrite chi_left_restriction_substitution, chi_left_restriction_type_substitution in result.
Qed.
