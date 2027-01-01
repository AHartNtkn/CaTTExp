(* Transport preserves a paste of four directed equations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedArrowEquality FibrationUnaryWhiskering LiftArrowTransformEquations PasteSubstitution Presupposition PullbackLiftTotalArrow
  PullbackSquarePastingLaws SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Definition params variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   A; A; A; A; A; eqT A (v 8) (v 9); eqT A (v 9) (v 10); eqT A (v 10) (v 11); eqT A (v 11) (v 12)].
Definition transported_four_paste_type variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3 :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W E a b A B l r in
  let action := lift_transport_arrow_equation variance side W E a b A B l r in
  let source := arrv variance side W E a b in
  let target := arrv variance side W E A B in
  let raw := glue (view source) [x0;x1;x2;x3;x4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4 in
  let split := glue (view target) [move x0;move x1;move x2;move x3;move x4]
    [(0,1,action x0 x1 e0);(1,2,action x1 x2 e1);(2,3,action x2 x3 e2);(3,4,action x3 x4 e3)] 0 4 in
  eqT (eqT target (move x0) (move x4)) (action x0 x4 raw) split.

Local Definition template variance side := transported_four_paste_type variance side
  (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
  (v 4) (v 3) (v 2) (v 1) (v 0).

Definition transported_four_paste variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3 :=
  coh (tel_ctx (params variance side)) (template variance side)
    [e3;e2;e1;e0;x4;x3;x2;x1;x0;r;l;B;A;b;a;E;W].

Local Lemma transported_four_paste_substitution f variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3 :
  sub_ty f (transported_four_paste_type variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3) =
  transported_four_paste_type variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f x0) (sub f x1) (sub f x2) (sub f x3) (sub f x4)
    (sub f e0) (sub f e1) (sub f e2) (sub f e3).
Proof.
  unfold transported_four_paste_type. cbv zeta.
  rewrite !subst_eqT, !equation_transport_substitution, !move_arrow_substitution, !subst_glue, <- !view_substitution.
  cbn [sub_args map]. rewrite !equation_transport_substitution, !move_arrow_substitution,
    !FibrationUnaryWhiskering.whisker_type_substitution.
  reflexivity.
Qed.

Theorem transported_four_paste_typed Sigma Gamma variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3 :
  let C := arrv variance side W E a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma x0 C) -> derivable Sigma (j_tm Gamma x1 C) ->
  derivable Sigma (j_tm Gamma x2 C) -> derivable Sigma (j_tm Gamma x3 C) -> derivable Sigma (j_tm Gamma x4 C) ->
  derivable Sigma (j_tm Gamma e0 (eqT C x0 x1)) -> derivable Sigma (j_tm Gamma e1 (eqT C x1 x2)) ->
  derivable Sigma (j_tm Gamma e2 (eqT C x2 x3)) -> derivable Sigma (j_tm Gamma e3 (eqT C x3 x4)) ->
  derivable Sigma (j_tm Gamma (transported_four_paste variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3)
   (transported_four_paste_type variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3)).
Proof.
  intros C W_type E_type a_type b_type A_type B_type l_type r_type x0_type x1_type x2_type x3_type x4_type
    e0_type e1_type e2_type e3_type.
  set (D := tel_ctx (params variance side)).
  set (T := template variance side).
  set (args := [e3;e2;e1;e0;x4;x3;x2;x1;x0;r;l;B;A;b;a;E;W]).
  replace (transported_four_paste_type variance side W E a b A B l r x0 x1 x2 x3 x4 e0 e1 e2 e3)
    with (T[^ args]) by (unfold T, template; rewrite transported_four_paste_substitution; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 110 90).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
