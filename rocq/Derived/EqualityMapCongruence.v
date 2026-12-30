(* Equality contraction for map-valued expressions with one varying input. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivity ContractionReflexivityTyping
  EqualityTelescopeFormation FiniteSubstitution JudgmentPresentations OrdinaryMorphismFormation PasteSubstitution
  Presupposition ProductProjectionTyping RenamingSound ResidualFormation SourceSubstitution Substitution SubstitutionJudgment
  TypedRenaming TypedSubstitutionLaws TypingScope.
Import ListNotations.

Definition equality_path_type (outward : bool) g A x y :=
  if outward then cell Eq g A x y else cell Eq g A y x.

Definition equality_path_frame outward g A x :=
  [equality_path_type outward g (wk_ty 1 A) (wk 1 x) (var 0); A].

Definition equality_path_point g A x := [refl_at g A x; x].

Lemma equality_path_contraction Σ Γ outward g A x :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> side_holds (s_gap Eq g A) ->
  telescope_contracts Σ Γ (ePt outward g A x) (equality_path_frame outward g A x) (equality_path_point g A x).
Proof.
  intros base input gap. apply telescope_contracts_iff.
  eexists. split; [reflexivity|]. split; [destruct outward; reflexivity|].
  split; [reflexivity|]. cbn [premises]. repeat constructor; try assumption.
  eapply derive; [apply r_side; exact gap|constructor].
Qed.

Lemma equality_path_arguments Σ Γ outward g A x y r :
  derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ r (equality_path_type outward g A x y)) ->
  derivable Σ (j_args Γ [r; y] (equality_path_frame outward g A x)).
Proof.
  intros y_typed r_typed. unfold equality_path_frame.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_empty_iff. exact (term_context _ _ _ _ y_typed).
    + replace (A[^ []]) with A; [exact y_typed|].
      symmetry. apply sub_ty_identity. intro i. unfold at_.
      rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
  - assert (type_sub : (wk_ty 1 A)[^ [y]] = A).
    { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var A).
      - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [y] (var i)).
      - apply sub_ty_identity. intro i. reflexivity. }
    assert (term_sub : (wk 1 x)[! [y]] = x).
    { exact (SourceSubstitution.subst_args_cancel_wk [y] x). }
    destruct outward.
    + change (derivable Σ (j_tm Γ r (cell Eq g ((wk_ty 1 A)[^ [y]]) ((wk 1 x)[! [y]]) y))).
      now rewrite type_sub, term_sub.
    + change (derivable Σ (j_tm Γ r (cell Eq g ((wk_ty 1 A)[^ [y]]) y ((wk 1 x)[! [y]])))).
      now rewrite type_sub, term_sub.
Qed.

Theorem equality_path_eliminate_typed Σ Γ outward g A x C p y r :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_ty (equality_path_frame outward g A x ++ Γ) C) -> side_holds (s_cells C) ->
  derivable Σ (j_tm Γ p (C[^ equality_path_point g A x])) ->
  derivable Σ (j_tm Γ y A) -> derivable Σ (j_tm Γ r (equality_path_type outward g A x y)) ->
  derivable Σ (j_tm Γ (con (ordinary_motive (ePt outward g A x)) C p [r; y]) (C[^ [r; y]])).
Proof.
  intros base input gap formed cells point y_typed r_typed.
  destruct (equality_path_contraction Σ Γ outward g A x base input gap)
    as [K computed premises].
  injection computed as <-. eapply derive; [apply r_tm; reflexivity|].
  apply Forall_app. split; [exact premises|].
  change (Forall (derivable Σ) [j_ty (equality_path_frame outward g A x ++ Γ) C; j_side (s_cells C);
    j_tm Γ p (C[^ equality_path_point g A x]); j_args Γ [r; y] (equality_path_frame outward g A x)]).
  constructor; [exact formed|]. constructor.
  - eapply derive; [apply r_side; exact cells|constructor].
  - constructor; [exact point|]. constructor; [|constructor].
    now apply equality_path_arguments.
Qed.

Local Lemma at_cons_identity x n i : i < S n -> at_ (x :: ids n) i = at_ [x] i.
Proof.
  destruct i as [|i]; [reflexivity|]. intro inside.
  change (at_ (ids n) i = at_ [] i). rewrite at_ids by lia.
  unfold at_. rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
Qed.

Lemma substitute_bound_term Σ Γ A B F x :
  definitions_ok Σ -> derivable Σ (j_tm Γ x A) ->
  derivable Σ (j_tm (A :: Γ) F B) ->
  derivable Σ (j_tm Γ (F[! [x]]) (B[^ [x]])).
Proof.
  intros checked x_typed F_typed.
  pose proof (term_context _ _ _ _ F_typed) as formed.
  pose proof (TypedRenaming.context_head Σ Γ A formed) as A_formed.
  pose proof (type_context _ _ _ A_formed) as source.
  assert (substitution : derivable Σ (j_sub Γ (x :: ids (length Γ)) (A :: Γ))).
  { apply (substitution_ext_iff Σ Γ (ids (length Γ)) Γ x A formed).
    split; [now apply typed_substitution_identity|].
    now rewrite (typed_ty_identity Σ checked Γ A A_formed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ substitution F_typed) as typed.
  pose proof (checked_term_scope Σ checked _ _ _ F_typed) as scope.
  destruct scope as (_ & F_scope & B_scope).
  assert (F_sub : F[! x :: ids (length Γ)] = F[! [x]]).
  { eapply sub_tm_agree; [exact F_scope|]. intros i inside. now apply at_cons_identity. }
  assert (B_sub : B[^ x :: ids (length Γ)] = B[^ [x]]).
  { eapply sub_ty_agree; [exact B_scope|]. intros i inside. now apply at_cons_identity. }
  now rewrite F_sub, B_sub in typed.
Qed.

Local Definition map_path_motive W U F x :=
  eqm (wk 2 W) (wk 2 U) (wk 2 (F[! [x]])) (wk 1 F).

Definition map_path_congruence outward g W U A F x y r :=
  con (ordinary_motive (ePt outward g A x)) (map_path_motive W U F x)
    (refl_at 1 (mapT W U) (F[! [x]])) [r; y].

Local Lemma map_path_instance W U F x y r :
  (map_path_motive W U F x)[^ [r; y]] = eqm W U (F[! [x]]) (F[! [y]]).
Proof.
  unfold map_path_motive. rewrite subst_eqm.
  change 2 with (length [r; y]) at 1 2 3.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  rewrite substitute_weakened_morphism_term. f_equal.
Qed.

Theorem map_path_congruence_typed Σ Γ outward g W U A F x y r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_ty Γ A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm (A :: Γ) F (wk_ty 1 (mapT W U))) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ r (equality_path_type outward g A x y)) ->
  derivable Σ (j_tm Γ (map_path_congruence outward g W U A F x y r)
    (eqm W U (F[! [x]]) (F[! [y]]))).
Proof.
  intros checked W_typed U_typed A_formed gap body x_typed y_typed r_typed.
  pose proof (equality_path_contraction Σ Γ outward g A x A_formed x_typed gap) as contract.
  destruct (equality_telescope_formation Σ Γ outward g A x _ _ checked contract) as [formed _].
  pose proof (substitute_bound_term Σ Γ A (wk_ty 1 (mapT W U)) F x checked x_typed body) as source.
  change (derivable Σ (j_tm Γ (F[! [x]]) (mapT ((wk 1 W)[! [x]]) ((wk 1 U)[! [x]])))) in source.
  rewrite !SourceSubstitution.subst_args_cancel_wk in source.
  set (T := equality_path_frame outward g A x).
  assert (map_formed : derivable Σ (j_ty Γ (mapT W U))).
  { apply maps_formation_iff. split; [exact (type_context _ _ _ A_formed)|].
    split; [exact U_typed|now constructor]. }
  assert (motive : derivable Σ (j_ty (T ++ Γ) (map_path_motive W U F x))).
  { unfold map_path_motive.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed W_typed) as W_frame.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed U_typed) as U_frame.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed source) as source_frame.
    set (B := equality_path_type outward g (wk_ty 1 A) (wk 1 x) (var 0)).
    change (derivable Σ (j_ctx ([B] ++ (A :: Γ)))) in formed.
    pose proof (weaken_typed_term_aligned Σ (A :: Γ) [B] _ _ checked formed body) as target_frame.
    change (derivable Σ (j_tm (T ++ Γ) (wk 1 F)
      (mapT (wk 1 (wk 1 W)) (wk 1 (wk 1 U))))) in target_frame.
    rewrite !wk_add in target_frame.
    apply equality_type_formation_at_last_gap; [|exact source_frame|exact target_frame].
    apply maps_formation_iff. split; [exact formed|]. split; [exact U_frame|now constructor]. }
  assert (point : derivable Σ (j_tm Γ (refl_at 1 (mapT W U) (F[! [x]]))
    ((map_path_motive W U F x)[^ equality_path_point g A x]))).
  { unfold equality_path_point. rewrite map_path_instance.
    apply (refl_at_typed Σ Γ 1 (mapT W U) (F[! [x]]) (F[! [x]])).
    exact (equality_type_formation_at_last_gap Σ Γ (mapT W U) _ _ map_formed source source). }
  rewrite <- (map_path_instance W U F x y r).
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.

Theorem equality_path_beta_typed Σ Γ outward g A x C p :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_ty (equality_path_frame outward g A x ++ Γ) C) -> side_holds (s_cells C) ->
  derivable Σ (j_tm Γ p (C[^ equality_path_point g A x])) ->
  derivable Σ (j_tm Γ (conb (ordinary_motive (ePt outward g A x)) C p)
    (eqT (C[^ equality_path_point g A x])
      (con (ordinary_motive (ePt outward g A x)) C p (equality_path_point g A x)) p)).
Proof.
  intros base input gap formed cells point.
  destruct (equality_path_contraction Σ Γ outward g A x base input gap) as [K computed premises].
  injection computed as <-. eapply derive; [apply r_tm; reflexivity|].
  apply Forall_app. split; [exact premises|].
  change (Forall (derivable Σ) [j_ty (equality_path_frame outward g A x ++ Γ) C; j_side (s_cells C);
    j_tm Γ p (C[^ equality_path_point g A x])]).
  constructor; [exact formed|]. constructor.
  - eapply derive; [apply r_side; exact cells|constructor].
  - now repeat constructor.
Qed.

Lemma equality_path_type_instance B y r :
  (wk_ty 1 B)[^ [r; y]] = B[^ [y]].
Proof. unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity. Qed.

Definition equality_path_transport outward g A B x z y r :=
  con (ordinary_motive (ePt outward g A x)) (wk_ty 1 B) z [r; y].

Theorem equality_path_transport_typed Σ Γ outward g A B x z y r :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_ty (A :: Γ) B) -> side_holds (s_cells (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ z (B[^ [x]])) ->
  derivable Σ (j_tm Γ y A) -> derivable Σ (j_tm Γ r (equality_path_type outward g A x y)) ->
  derivable Σ (j_tm Γ (equality_path_transport outward g A B x z y r) (B[^ [y]])) /\
  derivable Σ (j_tm Γ (conb (ordinary_motive (ePt outward g A x)) (wk_ty 1 B) z)
    (eqT (B[^ [x]]) (equality_path_transport outward g A B x z x (refl_at g A x)) z)).
Proof.
  intros checked base x_typed gap family cells start y_typed r_typed.
  pose proof (equality_path_contraction Σ Γ outward g A x base x_typed gap) as contract.
  destruct (equality_telescope_formation Σ Γ outward g A x _ _ checked contract) as [formed _].
  assert (motive : derivable Σ (j_ty (equality_path_frame outward g A x ++ Γ) (wk_ty 1 B))).
  { set (b := equality_path_type outward g (wk_ty 1 A) (wk 1 x) (var 0)).
    change (derivable Σ (j_ctx ([b] ++ A :: Γ))) in formed.
    pose proof (derivable_renaming_aligned Σ checked _ family (A :: Γ) ([b] ++ A :: Γ) []
      (Nat.add 1) eq_refl (typed_renaming_weaken Σ (A :: Γ) [b] formed)) as image.
    change (derivable Σ (j_ty (equality_path_frame outward g A x ++ Γ)
      (ren_ty (up_ren 0 (Nat.add 1)) B))) in image.
    now rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add 1))) in image. }
  assert (point : derivable Σ (j_tm Γ z ((wk_ty 1 B)[^ equality_path_point g A x]))).
  { unfold equality_path_point. now rewrite equality_path_type_instance. }
  split.
  - rewrite <- (equality_path_type_instance B y r). now apply equality_path_eliminate_typed.
  - pose proof (equality_path_beta_typed Σ Γ outward g A x (wk_ty 1 B) z base x_typed gap motive cells point) as beta.
    unfold equality_path_point in beta. now rewrite equality_path_type_instance in beta.
Qed.
