(* Type preservation for moving a right-cone equation and its two arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ProductProjectionTyping ConeSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation
  PasteSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting PullbackLiftTotalArrow Presupposition RunSound SubstitutionJudgment TermFormation
  UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightConeRebase.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := post_lift_cell.
Local Abbreviation post_path := PullbackEndpointProjectionPasting.post_path.

Section Equation.
Context (variance : sign) (side : side) (W E X p a b c A B C left middle right old new m k : tm).
Local Definition on f := thenm W E X f p.
Local Definition old_prefix := post variance side W E X a b old p.
Local Definition new_prefix := post variance side W E X A B new p.
Local Definition moved_m := move variance side W E a c A C left right m.
Local Definition moved_k := move variance side W X (on b) (on c) (on B) (on C)
  (post_path W E X p B b middle) (post_path W E X p C c right) k.
Local Definition old_equation_type := right_cone_equation variance side W E X p a b c old_prefix m k.
Definition moved_right_equation_type := right_cone_equation variance side W E X p A B C new_prefix moved_m moved_k.
End Equation.

Local Lemma equation_type_substitution f variance side W E X p a b c j m k :
  sub_ty f (right_cone_equation variance side W E X p a b c j m k) =
  right_cone_equation variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b) (sub f c)
    (sub f j) (sub f m) (sub f k).
Proof.
  unfold right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on.
  rewrite subst_eqT, UnaryWhiskeringEquations.post_lift_cell_substitution, ChiRightConeRebase.prefix_compose_substitution, FibrationUnaryWhiskering.whisker_type_substitution.
  now rewrite !subst_thenm.
Qed.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 7) (v 4); eqm (v 0) (v 1) (v 8) (v 5); eqm (v 0) (v 1) (v 9) (v 6);
   arrv variance side (v 0) (v 1) (v 4) (v 5); arrv variance side (v 0) (v 1) (v 7) (v 8);
   moved_prefix_equality variance side (v 0) (v 1) (v 4) (v 5) (v 7) (v 8) (v 10) (v 11) (v 13) (v 14);
   arrv variance side (v 0) (v 1) (v 4) (v 6);
   arrv variance side (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3))
     (thenm (v 0) (v 1) (v 2) (v 6) (v 3));
   old_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 13) (v 16) (v 17)].
Local Definition frame variance side := tel_ctx (parameters variance side).

Local Definition transported variance side :=
  move_cone_equation variance side (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition transported_type variance side :=
  moved_right_equation_type variance side (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 4) (v 2) (v 1).
Local Lemma empty_typed : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_formed variance side : derivable [] (j_ctx (frame variance side)).
Proof. destruct variance, side; apply (run_sound [] 105 [] _ empty_typed); vm_compute; reflexivity. Qed.
Local Lemma transported_typed variance side :
  derivable [] (j_tm (frame variance side) (transported variance side) (transported_type variance side)).
Proof.
  pose proof (frame_formed variance side) as frame_type.
  destruct variance, side; apply (run_sound [] 120 _ _ frame_type); vm_compute; reflexivity.
Qed.

Theorem move_cone_equation_typed Sigma Gamma variance side W E X p a b c A B C left middle right old new prefix m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma A (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma C (mapT W E)) ->
  derivable Sigma (j_tm Gamma left (eqm W E A a)) -> derivable Sigma (j_tm Gamma middle (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma right (eqm W E C c)) ->
  derivable Sigma (j_tm Gamma old (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma new (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma prefix (moved_prefix_equality variance side W E a b A B left middle old new)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a c)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (thenm W E X b p) (thenm W E X c p))) ->
  derivable Sigma (j_tm Gamma r (old_equation_type variance side W E X p a b c old m k)) ->
  derivable Sigma (j_tm Gamma (move_cone_equation variance side W E X p a b c A B C
    left middle right old new prefix m k r)
    (moved_right_equation_type variance side W E X p a b c A B C left middle right new m k)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type c_type A_type B_type C_type
    left_type middle_type right_type old_type new_type prefix_type m_type k_type r_type.
  set (args := [r; k; m; prefix; new; old; right; middle; left; C; B; A; c; b; a; p; X; E; W]).
  assert (input : derivable Sigma (j_sub Gamma args (frame variance side))).
  { apply substitution_iff. split.
    - exact (derivable_registry_extension [] Sigma _ (frame_formed variance side)).
    - unfold args, frame, parameters.
      apply arguments_ext_iff. split.
      2: { change [k; m; prefix; new; old; right; middle; left; C; B; A; c; b; a; p; X; E; W]
             with (rev [W; E; X; p; a; b; c; A; B; C; left; middle; right; old; new; prefix; m; k]).
           rewrite template_lower_instance.
           unfold old_equation_type, old_prefix.
           now rewrite equation_type_substitution, UnaryWhiskeringEquations.post_lift_cell_substitution. }
      do 2 (apply arguments_ext_iff; split; [|destruct variance, side; assumption]).
      apply arguments_ext_iff. split.
      2: { change [new; old; right; middle; left; C; B; A; c; b; a; p; X; E; W]
             with (rev [W; E; X; p; a; b; c; A; B; C; left; middle; right; old; new]).
           rewrite template_lower_instance. unfold moved_prefix_equality.
           now rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, move_arrow_substitution. }
      repeat (apply arguments_ext_iff; split; [|destruct variance, side; assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (derivable_registry_extension [] Sigma _ (transported_typed variance side)) as template.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  unfold transported, transported_type in result.
  rewrite move_cone_equation_substitution in result.
  unfold moved_right_equation_type, moved_m, moved_k, new_prefix, on, PullbackEndpointProjectionPasting.post_path in result.
  rewrite equation_type_substitution, move_arrow_substitution, move_arrow_substitution,
    UnaryWhiskeringEquations.post_lift_cell_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm in result.
  exact result.
Qed.
