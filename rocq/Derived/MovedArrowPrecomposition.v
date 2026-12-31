(* Precomposition commutes with changing the endpoints of a directed unary cell. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationUnaryWhiskering GenericTemplateInstantiation
  PasteSubstitution Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 0) (v 1);
   mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 1) (v 2) (v 6) (v 4); eqm (v 1) (v 2) (v 7) (v 5);
   arrv variance side (v 1) (v 2) (v 4) (v 5)].

Definition moved_arrow_precomposition_type variance side W U E f a b A B l r z :=
  let on t := thenm W U E f t in
  let pre := pre_lift_cell variance side W U E f in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side in
  eqT (arrv variance side W E (on A) (on B))
    (pre A B (move U E a b A B l r z))
    (move W E (on a) (on b) (on A) (on B) (wh W U E f A a l) (wh W U E f B b r) (pre a b z)).

Definition moved_arrow_precomposition variance side W U E f a b A B l r z :=
  gencoh (parameters variance side)
    (moved_arrow_precomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; f; a; b; A; B; l; r; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma precomposition_type_substitution sigma variance side W U E f a b A B l r z :
  sub_ty sigma (moved_arrow_precomposition_type variance side W U E f a b A B l r z) =
  moved_arrow_precomposition_type variance side (sub sigma W) (sub sigma U) (sub sigma E)
    (sub sigma f) (sub sigma a) (sub sigma b) (sub sigma A) (sub sigma B)
    (sub sigma l) (sub sigma r) (sub sigma z).
Proof.
  unfold moved_arrow_precomposition_type. cbv zeta.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  destruct variance; cbn [PullbackLiftTotalArrow.move_lift_leg];
    rewrite !move_unary_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
      !subst_wh, !subst_thenm; reflexivity.
Qed.

Theorem moved_arrow_precomposition_typed Sigma Gamma variance side W U E f a b A B l r z :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U E)) ->
  derivable Sigma (j_tm Gamma b (mapT U E)) ->
  derivable Sigma (j_tm Gamma A (mapT U E)) ->
  derivable Sigma (j_tm Gamma B (mapT U E)) ->
  derivable Sigma (j_tm Gamma l (eqm U E A a)) ->
  derivable Sigma (j_tm Gamma r (eqm U E B b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side U E a b)) ->
  derivable Sigma (j_tm Gamma (moved_arrow_precomposition variance side W U E f a b A B l r z)
    (moved_arrow_precomposition_type variance side W U E f a b A B l r z)).
Proof.
  intros W_type U_type E_type f_type a_type b_type A_type B_type l_type r_type z_type.
  set (D := tel_ctx (parameters variance side)).
  set (args := [W; U; E; f; a; b; A; B; l; r; z]).
  set (C := lower_ty (length args) (moved_arrow_precomposition_type variance side
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : C[^ rev args] = moved_arrow_precomposition_type variance side W U E f a b A B l r z).
  { unfold C. rewrite template_lower_instance, precomposition_type_substitution. reflexivity. }
  rewrite <- shape.
  change (derivable Sigma (j_tm Gamma (coh D C (rev args)) (C[^ rev args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
