(* Identify the kernel whisker of an equation with the unary comparison used in the right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationUnaryWhiskering GenericTemplateInstantiation
  Presupposition RunSound PasteSubstitution SimultaneousWhiskDiskSyntax SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Definition pre_whiskered_directed_equation variance side W U X j a b x y r :=
  term (pre W j (Cel (view (eqT (arrv variance side U X a b) x y)) r)).
Lemma pre_whiskered_directed_equation_type variance side W U X j a b x y r :
  ty_of (hom_of (pre W j (Cel (view (eqT (arrv variance side U X a b) x y)) r))) =
  pre_lift_arrow_equation_type variance side W U X j a b x y.
Proof.
  set (H := view (arrv variance side U X a b)).
  destruct variance, side;
    change (view (eqT _ x y)) with (with_face H Eq x y).
  all: unfold pre.
  all: assert (shape : hom_of (whisk [Some ([W], j)] None (Cel (with_face H Eq x y) r)) =
      whisk_result_hom [Some ([W], j)] (with_face H Eq x y))
      by exact (f_equal hom_of (whisk_disk_exact [U] X (gap_of H) (faces (with_face H Eq x y))
        [Some ([W], j)] r eq_refl)).
  all: rewrite shape, whisk_result_hom_snoc.
  all: reflexivity.
Qed.

Definition pre_whiskered_directed_equation_comparison_type variance side W U X j a b x y r :=
  eqT (pre_lift_arrow_equation_type variance side W U X j a b x y)
    (pre_whiskered_directed_equation variance side W U X j a b x y r)
    (pre_lift_arrow_equation variance side W U X j a b x y r).
Local Definition raw_parameters variance side :=
  [star;star;star;mapT (v 2) (v 0);mapT (v 0) (v 1);mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 4) (v 5);arrv variance side (v 0) (v 1) (v 4) (v 5);
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 5)) (v 6) (v 7)].
Local Definition raw_template variance side :=
  lower_ty 9 (pre_lift_arrow_equation_type variance side (v 2) (v 0) (v 1) (v 3)
    (v 4) (v 5) (v 6) (v 7)).
Local Lemma raw_shape variance side W U X j a b x y r :
  pre_whiskered_directed_equation variance side W U X j a b x y r =
  let args := match variance with Cocart => [r;y;x;b;a;j;W;X;U] | Cart => [r;y;x;a;b;j;W;X;U] end in
  coh (tel_ctx (raw_parameters Cocart side)) (raw_template Cocart side) args.
Proof.
  destruct variance, side; cbv zeta;
    match goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Local Lemma pre_whiskered_directed_equation_substitution f variance side W U X j a b x y r :
  sub f (pre_whiskered_directed_equation variance side W U X j a b x y r) =
  pre_whiskered_directed_equation variance side (sub f W) (sub f U) (sub f X) (sub f j)
    (sub f a) (sub f b) (sub f x) (sub f y) (sub f r).
Proof. rewrite !raw_shape. now destruct variance. Qed.

Local Lemma pre_lift_arrow_equation_substitution f variance side W U X j a b x y r :
  sub f (pre_lift_arrow_equation variance side W U X j a b x y r) =
  pre_lift_arrow_equation variance side (sub f W) (sub f U) (sub f X) (sub f j)
    (sub f a) (sub f b) (sub f x) (sub f y) (sub f r).
Proof. reflexivity. Qed.

Local Lemma pre_whiskered_comparison_type_substitution f variance side W U X j a b x y r :
  sub_ty f (pre_whiskered_directed_equation_comparison_type variance side W U X j a b x y r) =
  pre_whiskered_directed_equation_comparison_type variance side (sub f W) (sub f U) (sub f X) (sub f j)
    (sub f a) (sub f b) (sub f x) (sub f y) (sub f r).
Proof.
  unfold pre_whiskered_directed_equation_comparison_type, pre_lift_arrow_equation_type.
  now rewrite !subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, !PasteSubstitution.subst_thenm,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    pre_whiskered_directed_equation_substitution, pre_lift_arrow_equation_substitution.
Qed.

Local Definition parameters := UnaryWhiskeringEquations.prefix_parameters.
Local Definition template variance side := lower_ty 9
  (pre_whiskered_directed_equation_comparison_type variance side (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8)).
Local Lemma comparison_coherent variance side :
  side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 75). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma comparison_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition pre_whiskered_directed_equation_comparison variance side W U X j a b x y r :=
  coh (tel_ctx (parameters variance side)) (template variance side) [r;y;x;b;a;j;X;U;W].
Theorem pre_whiskered_directed_equation_comparison_typed Sigma Gamma variance side W U X j a b x y r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U X)) -> derivable Sigma (j_tm Gamma b (mapT U X)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side U X a b)) ->
  derivable Sigma (j_tm Gamma y (arrv variance side U X a b)) ->
  derivable Sigma (j_tm Gamma r (eqT (arrv variance side U X a b) x y)) ->
  derivable Sigma (j_tm Gamma (pre_whiskered_directed_equation_comparison variance side W U X j a b x y r)
    (pre_whiskered_directed_equation_comparison_type variance side W U X j a b x y r)).
Proof.
  intros W_type U_type X_type j_type a_type b_type x_type y_type r_type.
  set (parameters' := [W;U;X;j;a;b;x;y;r]).
  set (args := rev parameters').
  replace (pre_whiskered_directed_equation_comparison_type variance side W U X j a b x y r)
    with ((template variance side)[^args]) by (unfold template, args; rewrite template_lower_instance, pre_whiskered_comparison_type_substitution; reflexivity).
  unfold pre_whiskered_directed_equation_comparison. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (comparison_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply comparison_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, parameters', parameters, UnaryWhiskeringEquations.prefix_parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
