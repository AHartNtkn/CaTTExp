(* Agreement with reflexivity for transport of an equality of arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ConeSubstitution DirectedArrowEquality FibrationUnaryWhiskering PasteSubstitution LiftArrowTransformEquations PullbackLiftTotalArrow
  PullbackSquarePastingLaws Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation transport := lift_transport_arrow_equation.

Local Definition endpoint_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3)].
Local Definition arrow_type variance side := arrv variance side (v 0) (v 1) (v 2) (v 3).
Local Definition arrow_refl_type variance side W E a b A B l r z :=
  let result_type := arrv variance side W E A B in
  let image := move variance side W E a b A B l r z in
  eqT (eqT result_type image image)
    (transport variance side W E a b A B l r z z (reflT (arrv variance side W E a b) z))
    (reflT result_type image).

Local Definition refl_parameters variance side := endpoint_parameters ++ [arrow_type variance side].
Definition transported_arrow_refl variance side W E a b A B l r z :=
  coh (tel_ctx (refl_parameters variance side))
    (arrow_refl_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [z; r; l; B; A; b; a; E; W].

Local Lemma arrow_refl_type_substitution f variance side W E a b A B l r z :
  sub_ty f (arrow_refl_type variance side W E a b A B l r z) =
  arrow_refl_type variance side (sub f W) (sub f E) (sub f a) (sub f b)
    (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  unfold arrow_refl_type. cbv zeta.
  now rewrite !subst_eqT, !equation_transport_substitution, !subst_reflT,
    !move_arrow_substitution, !FibrationUnaryWhiskering.whisker_type_substitution.
Qed.

Theorem transported_arrow_refl_typed Sigma Gamma variance side W E a b A B l r z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (transported_arrow_refl variance side W E a b A B l r z)
    (arrow_refl_type variance side W E a b A B l r z)).
Proof.
  intros W_type E_type a_type b_type A_type B_type l_type r_type z_type.
  set (D := tel_ctx (refl_parameters variance side)).
  set (C := arrow_refl_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; r; l; B; A; b; a; E; W]).
  assert (instance : C[^ args] = arrow_refl_type variance side W E a b A B l r z).
  { unfold C. rewrite arrow_refl_type_substitution. reflexivity. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 83 62).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Definition equation_parameters variance side :=
  let A := arrow_type variance side in
  endpoint_parameters ++
    [A; A; eqT A (v 8) (v 9); eqT A (v 8) (v 9); eqT (eqT A (v 8) (v 9)) (v 10) (v 11)].
Local Definition transported_equation_congruence_type variance side W E a b A B l r z w e e' :=
  let on := move variance side W E a b A B l r in
  let act := transport variance side W E a b A B l r z w in
  eqT (eqT (arrv variance side W E A B) (on z) (on w)) (act e) (act e').

Definition transported_equation_congruence variance side W E a b A B l r z w e e' c :=
  coh (tel_ctx (equation_parameters variance side))
    (transported_equation_congruence_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
      (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)) [c; e'; e; w; z; r; l; B; A; b; a; E; W].

Local Lemma equation_congruence_type_substitution f variance side W E a b A B l r z w e e' :
  sub_ty f (transported_equation_congruence_type variance side W E a b A B l r z w e e') =
  transported_equation_congruence_type variance side (sub f W) (sub f E) (sub f a) (sub f b)
    (sub f A) (sub f B) (sub f l) (sub f r) (sub f z) (sub f w) (sub f e) (sub f e').
Proof.
  unfold transported_equation_congruence_type. cbv zeta.
  now rewrite !subst_eqT, !equation_transport_substitution,
    !move_arrow_substitution, !FibrationUnaryWhiskering.whisker_type_substitution.
Qed.

Theorem transported_equation_congruence_typed Sigma Gamma variance side W E a b A B l r z w e e' c :
  let C := arrv variance side W E a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma z C) -> derivable Sigma (j_tm Gamma w C) ->
  derivable Sigma (j_tm Gamma e (eqT C z w)) -> derivable Sigma (j_tm Gamma e' (eqT C z w)) ->
  derivable Sigma (j_tm Gamma c (eqT (eqT C z w) e e')) ->
  derivable Sigma (j_tm Gamma (transported_equation_congruence variance side W E a b A B l r z w e e' c)
    (transported_equation_congruence_type variance side W E a b A B l r z w e e')).
Proof.
  intros arrow W_type E_type a_type b_type A_type B_type l_type r_type z_type w_type e_type e'_type c_type.
  set (D := tel_ctx (equation_parameters variance side)).
  set (C := transported_equation_congruence_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [c; e'; e; w; z; r; l; B; A; b; a; E; W]).
  assert (instance : C[^ args] = transported_equation_congruence_type variance side W E a b A B l r z w e e').
  { unfold C. rewrite equation_congruence_type_substitution. reflexivity. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 89 65).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Definition chain_parameters variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let B := eqT A (v 4) (v 5) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); A; A; B; B; B;
   eqT B (v 6) (v 7); eqT B (v 7) (v 8)].

Local Definition equation_chain variance side W E a b x y c d f h k :=
  coh (tel_ctx (chain_parameters variance side))
    (eqT (eqT (arrv variance side (v 10) (v 9) (v 8) (v 7)) (v 6) (v 5)) (v 4) (v 2))
    [k; h; f; d; c; y; x; b; a; E; W].

Local Lemma equation_chain_typed Sigma Gamma variance side W E a b x y c d f h k :
  let A := arrv variance side W E a b in let B := eqT A x y in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma c B) -> derivable Sigma (j_tm Gamma d B) -> derivable Sigma (j_tm Gamma f B) ->
  derivable Sigma (j_tm Gamma h (eqT B c d)) -> derivable Sigma (j_tm Gamma k (eqT B d f)) ->
  derivable Sigma (j_tm Gamma (equation_chain variance side W E a b x y c d f h k) (eqT B c f)).
Proof.
  intros A B W_type E_type a_type b_type x_type y_type c_type d_type f_type h_type k_type.
  set (D := tel_ctx (chain_parameters variance side)).
  set (args := [k; h; f; d; c; y; x; b; a; E; W]).
  set (C := eqT (eqT (arrv variance side (v 10) (v 9) (v 8) (v 7)) (v 6) (v 5)) (v 4) (v 2)).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 77 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (arguments : derivable Sigma (j_sub Gamma args D)).
  { apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  assert (instance : C[^ args] = eqT B c f).
  { unfold C. rewrite !subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution. reflexivity. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |exact arguments].
  apply (coherent_b_sound 68). destruct variance, side; vm_compute; reflexivity.
Qed.

Section Double.
Context (variance : sign) (side : side) (W E a b A B l r L R z : tm).
Local Abbreviation source := (arrv variance side W E a b).
Local Abbreviation target := (arrv variance side W E A B).
Local Definition image := move variance side W E a b A B l r z.
Local Definition result := move variance side W E A B a b L R image.
Local Definition eq_image := transport variance side W E a b A B l r z z (reflT source z).
Local Abbreviation backward := (transport variance side W E A B a b L R image image).

Definition double_transported_arrow_refl :=
  equation_chain variance side W E a b result result (backward eq_image) (backward (reflT target image))
    (reflT source result)
    (transported_equation_congruence variance side W E A B a b L R image image eq_image (reflT target image)
      (transported_arrow_refl variance side W E a b A B l r z))
    (transported_arrow_refl variance side W E A B a b L R image).
Definition double_transported_arrow_refl_type :=
  eqT (eqT source result result) (backward eq_image) (reflT source result).

Theorem double_transported_arrow_refl_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma L (eqm W E a A)) -> derivable Sigma (j_tm Gamma R (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma z source) ->
  derivable Sigma (j_tm Gamma double_transported_arrow_refl double_transported_arrow_refl_type).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type z_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a b A B l r z
    W_type E_type a_type b_type A_type B_type l_type r_type z_type) as image_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E A B a b L R image
    W_type E_type A_type B_type a_type b_type L_type R_type image_type) as result_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E a b z registry z_type) as z_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E A B image registry image_type) as image_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E a b result registry result_type) as result_refl.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E a b A B l r z z
    (reflT source z) registry W_type E_type a_type b_type A_type B_type l_type r_type z_refl) as image_equation.
  pose proof (transported_arrow_refl_typed Sigma Gamma variance side W E a b A B l r z
    W_type E_type a_type b_type A_type B_type l_type r_type z_type) as normalize_image.
  pose proof (transported_equation_congruence_typed Sigma Gamma variance side W E A B a b L R image image
    eq_image (reflT target image) _ W_type E_type A_type B_type a_type b_type L_type R_type
    image_type image_type image_equation image_refl normalize_image) as replace_image.
  pose proof (transported_arrow_refl_typed Sigma Gamma variance side W E A B a b L R image
    W_type E_type A_type B_type a_type b_type L_type R_type image_type) as normalize_result.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E A B a b L R image image
    eq_image registry W_type E_type A_type B_type a_type b_type L_type R_type image_equation) as double_image.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E A B a b L R image image
    (reflT target image) registry W_type E_type A_type B_type a_type b_type L_type R_type image_refl) as double_refl.
  exact (equation_chain_typed Sigma Gamma variance side W E a b result result _ _ _ _ _ W_type E_type a_type b_type
    result_type result_type double_image double_refl result_refl replace_image normalize_result).
Qed.
End Double.
