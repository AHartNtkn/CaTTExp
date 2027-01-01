(* Transport an equation along two endpoint loops equal to reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ConeSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation PasteSubstitution
  LiftArrowTransformEquations Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section Unit.
Context (variance : sign) (side : side) (W X a b l r z : tm).
Definition move_unit_type := eqT (arrv variance side W X a b) z (move variance side W X a b a b l r z).
End Unit.

Local Definition unit_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 3);
    arrv variance side (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2));
    eqq (v 0) (v 1) (v 3) (v 3) (v 5) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition unit_template variance side := lower_ty 9
  (move_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Definition move_unit variance side W X a b l r z L R :=
  coh (tel_ctx (unit_parameters variance side)) (unit_template variance side) [R;L;z;r;l;b;a;X;W].
Local Lemma unit_coherent variance side : side_holds (s_coherent (tel_ctx (unit_parameters variance side)) (unit_template variance side)).
Proof. apply (coherent_b_sound 75). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma unit_formed variance side : derivable [] (j_ty (tel_ctx (unit_parameters variance side)) (unit_template variance side)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Section Equation.
Context (variance : sign) (side : side) (W X a b l r x y e L R : tm).
Local Abbreviation m z := (move variance side W X a b a b l r z).
Local Definition transported := lift_transport_arrow_equation variance side W X a b a b l r x y e.
Local Definition pasted := glue (view (arrv variance side W X a b)) [x;m x;y;m y]
  [(0,1,move_unit variance side W X a b l r x L R);(0,2,e);(2,3,move_unit variance side W X a b l r y L R)] 1 3.
Definition transport_unit_equation_type :=
  eqT (eqT (arrv variance side W X a b) (m x) (m y)) transported pasted.
End Equation.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 3);
    arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 2) (v 3);
    eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 6) (v 7);
    eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2));
    eqq (v 0) (v 1) (v 3) (v 3) (v 5) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition template variance side := lower_ty 11
  (transport_unit_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)).
Local Lemma comparison_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 100). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma comparison_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 140 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition transport_unit_equation variance side W X a b l r x y e L R :=
  coh (tel_ctx (parameters variance side)) (template variance side) [R;L;e;y;x;r;l;b;a;X;W].

Local Lemma unit_substitution f variance side W X a b l r z L R :
  sub f (move_unit variance side W X a b l r z L R) =
  move_unit variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f l) (sub f r) (sub f z)
    (sub f L) (sub f R).
Proof. reflexivity. Qed.

Local Lemma comparison_substitution f variance side W X a b l r x y e L R :
  sub_ty f (transport_unit_equation_type variance side W X a b l r x y e L R) =
  transport_unit_equation_type variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f l) (sub f r)
    (sub f x) (sub f y) (sub f e) (sub f L) (sub f R).
Proof.
  unfold transport_unit_equation_type, transported, pasted.
  rewrite !subst_eqT, !equation_transport_substitution, !move_arrow_substitution,
    !subst_glue, <- !view_substitution.
  cbn [sub_args map].
  now rewrite !move_arrow_substitution, !FibrationUnaryWhiskering.whisker_type_substitution, !unit_substitution.
Qed.

Theorem transport_unit_equation_typed Sigma Gamma variance side W X a b l r x y e L R :
  let A := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (transport_unit_equation variance side W X a b l r x y e L R)
    (transport_unit_equation_type variance side W X a b l r x y e L R)).
Proof.
  intros A W_type X_type a_type b_type l_type r_type x_type y_type e_type L_type R_type.
  set (values := [W;X;a;b;l;r;x;y;e;L;R]).
  set (args := rev values).
  replace (transport_unit_equation_type variance side W X a b l r x y e L R)
    with ((template variance side)[^args]).
  2: { unfold template, args. change 11 with (length values).
       rewrite template_lower_instance, comparison_substitution. reflexivity. }
  pose proof (derivable_registry_extension [] Sigma _ (comparison_formed variance side)) as formed.
  unfold transport_unit_equation. fold args.
  apply reflexivity_apply_coherence; [exact formed|apply comparison_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, values, parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
