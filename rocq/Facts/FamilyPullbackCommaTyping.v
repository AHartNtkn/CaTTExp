(* The comma comparison induced by base change of a projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FamilyPullbackLifts
  FibrationCommaFormation FibrationPremiseTyping PasteSubstitution
  Presupposition ProductProjectionTyping PullbackFormation RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition cell_parameters o s :=
  tel_ctx [star; star; star; star; star; mapT (v 0) (v 1);
    mapT (v 1) (v 2); mapT (v 1) (v 3); mapT (v 2) (v 4); mapT (v 3) (v 4);
    eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 8)) (thenm (v 1) (v 3) (v 4) (v 7) (v 9));
    mapT (v 0) (v 3);
    arrv o s (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 5) (v 7)) (v 11)].

Local Definition cell_type o s W B E S X g e p t f :=
  arrv o s W X (thenm W E X (thenm W B E g e) p) (thenm W S X f t).

Local Lemma cell_template o s :
  derivable [] (j_tm (cell_parameters o s)
    (pullback_comma_cell o s (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
      (v 4) (v 3) (v 2) (v 1) (v 0))
    (cell_type o s (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 1))).
Proof.
  apply (run_sound [] 50 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct o, s.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
Qed.

Local Lemma pullback_comma_cell_typed Σ Γ o s W B E S X g e q p t square f phi :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ g (mapT W B)) ->
  derivable Σ (j_tm Γ e (mapT B E)) ->
  derivable Σ (j_tm Γ q (mapT B S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ square (eqm B X (thenm B E X e p) (thenm B S X q t))) ->
  derivable Σ (j_tm Γ f (mapT W S)) ->
  derivable Σ (j_tm Γ phi (arrv o s W S (thenm W B S g q) f)) ->
  derivable Σ (j_tm Γ (pullback_comma_cell o s W B E S X g e q p t square f phi)
    (cell_type o s W B E S X g e p t f)).
Proof.
  intros registry W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type f_type phi_type.
  pose proof (derivable_registry_extension [] Σ _ (cell_template o s)) as template.
  assert (args : derivable Σ (j_sub Γ [phi; f; square; t; p; q; e; g; X; S; E; B; W] (cell_parameters o s))).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - destruct o; repeat (apply arguments_ext_iff; split; [|assumption]);
        apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite pullback_comma_cell_substitution in instance.
  unfold cell_type in instance.
  destruct o; cbn [arrv cellT sub_ty tr_ty] in instance; fold sub in instance;
    rewrite !subst_thenm in instance; exact instance.
Qed.

Theorem family_pullback_comma_typed Σ Γ o s E S X p t :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  let P := pull_sg E S X p t in
  let Q := comma_sg o s (gen P 0) S (gen P 2) in
  let R := comma_sg o s E X p in
  let W := gen Q 0 in let T := gen R 0 in
  let h := pullback_comma_map o s E S X p t in
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ T star) /\
  derivable Σ (j_tm Γ (gen Q 2) (mapT W S)) /\
  derivable Σ (j_tm Γ (gen R 2) (mapT T X)) /\
  derivable Σ (j_tm Γ h (mapT W T)) /\
  derivable Σ (j_tm Γ (cone_beta R (pullback_comma_args o s E S X p t) 1)
    (eqm W E (thenm W T E h (gen R 1)) (thenm W (gen P 0) E (gen Q 1) (gen P 1)))) /\
  derivable Σ (j_tm Γ (cone_beta R (pullback_comma_args o s E S X p t) 2)
    (eqm W X (thenm W T X h (gen R 2)) (thenm W S X (gen Q 2) t))).
Proof.
  intros registry total source base projection change_base P Q R W T h.
  pose proof (pull_typed Σ Γ E S X p t registry total source base projection change_base) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry total source base projection change_base) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base projection change_base)
    as [q_type square_type].
  destruct (fibration_comma_typed Σ Γ o s (gen P 0) S (gen P 2) registry B_type source q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (fibration_comma_typed Σ Γ o s E X p registry total base projection)
    as (T_type & _ & b_type & _).
  pose proof (thenm_typed Σ Γ W (gen P 0) E (gen Q 1) (gen P 1) W_type B_type total g_type e_type)
    as into_total.
  pose proof (thenm_typed Σ Γ W S X (gen Q 2) t W_type source base f_type change_base) as into_base.
  pose proof (pullback_comma_cell_typed Σ Γ o s W (gen P 0) E S X (gen Q 1) (gen P 1) (gen P 2)
    p t (gen P 3) (gen Q 2) (gen Q 3) registry W_type B_type total source base
    g_type e_type q_type projection change_base square_type f_type phi_type) as cell.
  destruct (fibration_comma_lift_typed Σ Γ o s E X p W _ _ _ registry total base projection W_type
    into_total into_base cell) as (comma_map & total_comparison & base_comparison).
  repeat split; assumption.
Qed.

Theorem family_pullback_lift_targets_typed Σ Γ o s E S X p t a k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  let R := comma_sg o s E X p in
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ k (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  let P := pull_sg E S X p t in let Q := comma_sg o s (gen P 0) S (gen P 2) in
  let W := gen Q 0 in let lift := pullback_lift_target o s E S X p t a k in
  derivable Σ (j_tm Γ lift (mapT W (gen P 0))) /\
  derivable Σ (j_tm Γ (pullback_lift_target_over o s E S X p t a k)
    (eqm W S (thenm W (gen P 0) S lift (gen P 2)) (gen Q 2))) /\
  derivable Σ (j_tm Γ (pullback_lift_target_to_total o s E S X p t a k)
    (eqm W E (thenm W (gen P 0) E lift (gen P 1))
      (thenm W (gen R 0) E (pullback_comma_map o s E S X p t) a))).
Proof.
  intros registry total source base project change_base R lift over P Q W target.
  destruct (family_pullback_comma_typed Σ Γ o s E S X p t registry total source base project change_base)
    as (W_type & R_type & target_type & old_target_type & comma_map & _ & comma_over).
  now apply family_pullback_lift_targets_from_comma.
Qed.

Theorem ordinary_family_pullback_lift_targets_typed Σ Γ o s S X t G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X o s G]) ->
  let F := Fam o s G in let w := pulled S t X F in
  let E := fam_total F in let p := fam_map F in
  let a := part_of G 2 in let k := part_of G 3 in
  let R := comma_sg o s E X p in let Q := comma_sg o s (val_total w) S (val_map w) in
  let W := gen Q 0 in
  let lift := pullback_lift_target o s E S X p t a k in
  derivable Σ (j_tm Γ (val_total w) star) /\
  derivable Σ (j_tm Γ (val_map w) (mapT (val_total w) S)) /\
  derivable Σ (j_tm Γ lift (mapT W (val_total w))) /\
  derivable Σ (j_tm Γ (pullback_lift_target_over o s E S X p t a k)
    (eqm W S (thenm W (val_total w) S lift (val_map w)) (gen Q 2))) /\
  derivable Σ (j_tm Γ (pullback_lift_target_to_total o s E S X p t a k)
    (eqm W E (thenm W (val_total w) E lift (gen (pull_sg E S X p t) 1))
      (thenm W (gen R 0) E (pullback_comma_map o s E S X p t) a))).
Proof.
  intros registry base_typed source change_base parts F w E p a k R Q W lift.
  pose proof (fun i => fibration_part_typed Σ Γ X o s G i parts) as part_typed.
  assert (total : derivable Σ (j_tm Γ E star)) by (apply (part_typed 0); cbv; lia).
  assert (project : derivable Σ (j_tm Γ p (mapT E X))) by (apply (part_typed 1); cbv; lia).
  assert (a_typed : derivable Σ (j_tm Γ a (mapT (gen R 0) E))) by (apply (part_typed 2); cbv; lia).
  assert (k_typed : derivable Σ (j_tm Γ k (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))))
    by (apply (part_typed 3); cbv; lia).
  pose proof (pull_typed Σ Γ E S X p t registry total source base_typed project change_base) as pulled.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base_typed project change_base)
    as [projection _].
  destruct (family_pullback_lift_targets_typed Σ Γ o s E S X p t a k
    registry total source base_typed project change_base a_typed k_typed) as (target & over & comparing).
  repeat split; assumption.
Qed.
