(* The last χ cone entry after reindexing its two directed entries. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution DirectedArrowEquality FibrationSubstitution FibrationUnaryWhiskering
  GenericTemplateInstantiation PasteSubstitution
  LiftArrowTransformEquations Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment
  TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightConeRebase.
Import ListNotations.
Local Abbreviation v := var.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg.
Local Definition seq_ := ChiRestrictionEquation.seq_.
Local Definition post := post_lift_cell.

Section TransportDistributivity.
Context (variance : sign) (side : side) (W E X p a b c A B C l r last pre out pre' prefix_path : tm).
Local Definition on f := thenm W E X f p.
Local Definition path f g h := term (postc (Cel (Hm W E f g) h) X p).
Local Definition mr := path B b r.
Local Definition mc := path C c last.
Local Definition moved_prefix := move variance side W E a b A B l r pre.
Local Definition moved_out := move variance side W E b c B C r last out.
Local Definition moved_pair := move variance side W E a c A C l last (seq_ variance side W E a b c pre out).
Local Definition mapped_out := post variance side W E X b c out p.
Local Definition mapped_prefix' := post variance side W E X A B pre' p.
Local Definition mapped_out' := post variance side W E X B C moved_out p.
Local Definition mapped_moved_out := move variance side W X (on b) (on c) (on B) (on C) mr mc mapped_out.
Local Definition composition := seq_ variance side W E A B C pre' moved_out.
Local Definition original := distr variance side W E A B pre' C moved_out X p.
Local Definition mapped_comparison :=
  move_cone_equation variance side W E X p a b c A B C l r last pre pre' prefix_path
    (seq_ variance side W E a b c pre out) mapped_out (distr variance side W E a b pre c out X p).
Local Definition m_comparison :=
  directed_arrow_equality_chain variance side W E A C moved_pair
    (seq_ variance side W E A B C moved_prefix moved_out) composition
    (ChiRestrictionEquation.chi_transport_composite variance side W E a b c A B C l r last pre out)
    (ChiRestrictionEquation.chi_compose_comparison variance side W E A B C moved_prefix pre' moved_out prefix_path).
Local Definition k_comparison :=
  directed_arrow_equality_reverse variance side W X (on B) (on C) mapped_out' mapped_moved_out
    (lift_moved_arrow_postcomposition variance side W E X b c B C r last out p).
Local Definition rebased :=
  rebase_right_cone_equation variance side W E X p A B C mapped_prefix'
    moved_pair composition mapped_moved_out mapped_out' mapped_comparison m_comparison k_comparison.
Definition last_cone_equation_type :=
  eqT (right_cone_equation variance side W E X p A B C mapped_prefix' composition mapped_out') rebased original.
End TransportDistributivity.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 7) (v 4); eqm (v 0) (v 1) (v 8) (v 5); eqm (v 0) (v 1) (v 9) (v 6);
   arrv variance side (v 0) (v 1) (v 4) (v 5); arrv variance side (v 0) (v 1) (v 5) (v 6);
   arrv variance side (v 0) (v 1) (v 7) (v 8);
   eqT (arrv variance side (v 0) (v 1) (v 7) (v 8))
     (move variance side (v 0) (v 1) (v 4) (v 5) (v 7) (v 8) (v 10) (v 11) (v 13)) (v 15)].
Local Definition goal_type variance side := lower_ty 17
  (last_cone_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
    (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16)).
Local Definition branch variance side := tel_ctx (parameters variance side).
Local Definition comparison variance side := coh (branch variance side) (goal_type variance side) (vs 0 17).

Local Lemma empty_typed : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma branch_typed variance side : derivable [] (j_ctx (branch variance side)).
Proof. destruct variance, side; apply (run_sound [] 95 [] _ empty_typed); vm_compute; reflexivity. Qed.

Local Lemma comparison_once variance side :
  derivable [] (j_tm (branch variance side) (comparison variance side) (goal_type variance side)).
Proof.
  pose proof (branch_typed variance side) as context.
  destruct variance, side; apply (run_sound [] 115 _ _ context); vm_compute; reflexivity.
Qed.

Definition last_cone_equation_comparison variance side W E X p a b c A B C l r last pre out pre' prefix_path :=
  (comparison variance side)[! [prefix_path; pre'; out; pre; last; r; l; C; B; A; c; b; a; p; X; E; W]].

Local Lemma last_cone_type_substitution f variance side W E X p a b c A B C l r last pre out pre' prefix_path :
  sub_ty f (last_cone_equation_type variance side W E X p a b c A B C l r last pre out pre' prefix_path) =
  last_cone_equation_type variance side (sub f W) (sub f E) (sub f X) (sub f p)
    (sub f a) (sub f b) (sub f c) (sub f A) (sub f B) (sub f C) (sub f l) (sub f r) (sub f last)
    (sub f pre) (sub f out) (sub f pre') (sub f prefix_path).
Proof.
  unfold last_cone_equation_type, rebased. rewrite !subst_eqT, rebase_right_cone_equation_substitution.
  unfold m_comparison, k_comparison, mapped_comparison, original, right_cone_equation,
    ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on. rewrite subst_eqT.
  rewrite arrow_chain_substitution, arrow_reverse_substitution, move_cone_equation_substitution,
    FibrationSubstitution.distr_substitution, FibrationUnaryWhiskering.whisker_type_substitution.
  rewrite composite_transport_substitution, compose_comparison_substitution, moved_arrow_post_substitution.
  unfold composition, mapped_prefix', mapped_out', mapped_moved_out, moved_prefix, moved_out, moved_pair, mapped_out,
    post, mr, mc, path, on.
  rewrite !ChiRightConeRebase.prefix_compose_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution,
    !move_arrow_substitution, !ChiRightConeRebase.prefix_compose_substitution,
    !UnaryWhiskeringEquations.post_lift_cell_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_thenm, !FibrationSubstitution.distr_substitution, !move_arrow_substitution.
  reflexivity.
Qed.

Theorem last_cone_equation_comparison_typed Sigma Gamma variance side W E X p a b c A B C l r last pre out pre' prefix_path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma A (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma C (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma last (eqm W E C c)) ->
  derivable Sigma (j_tm Gamma pre (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma out (arrv variance side W E b c)) ->
  derivable Sigma (j_tm Gamma pre' (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma prefix_path (moved_prefix_equality variance side W E a b A B l r pre pre')) ->
  derivable Sigma (j_tm Gamma
    (last_cone_equation_comparison variance side W E X p a b c A B C l r last pre out pre' prefix_path)
    (last_cone_equation_type variance side W E X p a b c A B C l r last pre out pre' prefix_path)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type c_type A_type B_type C_type l_type r_type last_type
    pre_type out_type pre'_type prefix_type.
  pose proof (derivable_registry_extension [] Sigma _ (comparison_once variance side)) as template.
  set (args := [prefix_path; pre'; out; pre; last; r; l; C; B; A; c; b; a; p; X; E; W]).
  assert (input : derivable Sigma (j_sub Gamma args (branch variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, branch, parameters. destruct variance;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  assert (instance : sub_ty (at_ args) (goal_type variance side) =
    last_cone_equation_type variance side W E X p a b c A B C l r last pre out pre' prefix_path).
  { unfold args, goal_type.
    change 17 with (length [W; E; X; p; a; b; c; A; B; C; l; r; last; pre; out; pre'; prefix_path]).
    change (at_ [prefix_path; pre'; out; pre; last; r; l; C; B; A; c; b; a; p; X; E; W]) with
      (at_ (rev [W; E; X; p; a; b; c; A; B; C; l; r; last; pre; out; pre'; prefix_path])).
    rewrite template_lower_instance, last_cone_type_substitution. reflexivity. }
  now rewrite instance in result.
Qed.
