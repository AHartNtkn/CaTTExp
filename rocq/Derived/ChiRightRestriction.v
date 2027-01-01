From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Maps from a right χ cone reindexed along a map of arrow domains. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution FibrationSubstitution FibrationUnaryWhiskering
  PasteSubstitution Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition arrow_context variance side := tel_ctx (arrow_parameters variance side).
Local Definition cone_context variance side := tel_ctx (cone_parameters variance side).
Local Definition extended_cone_context variance side :=
  comparison_type variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) :: cone_context variance side.

Local Definition lift_template variance side :=
  let E := v 15 in let X := v 14 in let p := v 13 in let T := v 12 in
  let u := v 11 in let u' := v 10 in let a := v 9 in let V := v 8 in let h := v 7 in
  let W := v 6 in let t := v 5 in let z := v 4 in let m := v 3 in let k := v 2 in
  lft (Rsg variance side E X p T u u' a)
    [v 0; restrict_k variance side E X p T u' V h W t z k;
     restrict_m variance side E T u V h W t z m; z; thenm W V T t h; W] 0.

Local Lemma extended_cone_context_typed variance side :
  derivable [] (j_ctx (extended_cone_context variance side)).
Proof.
  pose proof (cone_comparison_typed variance side) as comparison.
  assert (registry : definitions_ok []) by constructor.
  pose proof (Logic.proj2 (term_presupposition [] _ _ _ registry comparison)) as formed.
  unfold extended_cone_context.
  eapply derive; [apply r_ext|].
  now constructor; [exact formed|constructor].
Qed.

Local Lemma lift_template_typed variance side :
  derivable [] (j_tm (extended_cone_context variance side) (lift_template variance side)
    (mapT (v 6) (gen (Rsg variance side (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)) 0))).
Proof.
  pose proof (extended_cone_context_typed variance side) as formed.
  destruct variance, side; apply (run_sound [] 100 _ _ formed); vm_compute; reflexivity.
Qed.

Local Definition generic_restricted variance side :=
  restricted_chi_right variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Definition generator_arguments variance side :=
  let R := generic_restricted variance side in
  [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0;
   v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8].

Local Lemma arrow_context_typed variance side :
  derivable [] (j_ctx (arrow_context variance side)).
Proof. destruct variance, side; apply (run_sound [] 75 [] _ empty_context); vm_compute; reflexivity. Qed.

Local Lemma generator_arguments_typed variance side :
  derivable [] (j_sub (arrow_context variance side) (generator_arguments variance side) (cone_context variance side)).
Proof.
  apply substitution_iff. split; [exact (cone_context_typed variance side)|].
  pose proof (arrow_context_typed variance side) as formed.
  destruct variance, side; apply (run_sound [] 110 _ _ formed); vm_compute; reflexivity.
Qed.

Local Definition generic_restriction variance side :=
  let args := generator_arguments variance side in
  let comparison := cone_comparison variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) in
  (lift_template variance side)[! ((comparison[! args]) :: args)].

Local Lemma restriction_template_typed variance side :
  derivable [] (j_tm (arrow_context variance side) (generic_restriction variance side)
    (mapT (gen (generic_restricted variance side) 0)
      (gen (Rsg variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) 0))).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (generator_arguments_typed variance side) as substitution.
  pose proof (substitute_complete_term [] registry _ _ _ _ _ substitution (cone_comparison_typed variance side))
    as comparison.
  set (args := generator_arguments variance side).
  set (cmp := cone_comparison variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  assert (input : derivable [] (j_sub (arrow_context variance side) ((cmp[! args]) :: args)
    (extended_cone_context variance side))).
  { apply substitution_iff. split; [exact (extended_cone_context_typed variance side)|].
    unfold extended_cone_context. apply arguments_ext_iff. split; [|exact comparison].
    exact (Logic.proj2 (Logic.proj1 (substitution_iff [] _ _ _) substitution)). }
  pose proof (substitute_complete_term [] registry _ _ _ _ _ input (lift_template_typed variance side)) as result.
  change (derivable [] (j_tm (arrow_context variance side) (generic_restriction variance side)
    (mapT (gen (generic_restricted variance side) 0)
      (gen (sub_sg (at_ ((cmp[! args]) :: args)) (Rsg variance side (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9))) 0)))) in result.
  now rewrite rsg_substitution in result.
Qed.

Definition chi_right_restriction variance side E X p T u u' a V h :=
  (generic_restriction variance side)[! [h; V; a; u'; u; T; p; X; E]].

Local Lemma restricted_chi_right_substitution f variance side E X p T u u' a V h :
  sub_sg f (restricted_chi_right variance side E X p T u u' a V h) =
  restricted_chi_right variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f V) (sub f h).
Proof.
  unfold restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
  now rewrite rsg_substitution, UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
Qed.

Theorem chi_right_restriction_typed Sigma Gamma variance side E X p T u u' a V h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma (chi_right_restriction variance side E X p T u u' a V h)
    (mapT (gen (restricted_chi_right variance side E X p T u u' a V h) 0)
      (gen (Rsg variance side E X p T u u' a) 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ (restriction_template_typed variance side)) as template.
  set (args := [h; V; a; u'; u; T; p; X; E]).
  assert (input : derivable Sigma (j_sub Gamma args (arrow_context variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, arrow_context, arrow_parameters. destruct variance;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  change (derivable Sigma (j_tm Gamma (chi_right_restriction variance side E X p T u u' a V h)
    (mapT (gen (sub_sg (at_ args) (generic_restricted variance side)) 0)
      (gen (sub_sg (at_ args) (Rsg variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2))) 0)))) in result.
  unfold generic_restricted in result.
  now rewrite restricted_chi_right_substitution, rsg_substitution in result.
Qed.
