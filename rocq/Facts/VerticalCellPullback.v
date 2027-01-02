(* The vertical directed cell object, as a pullback of the target degeneracy. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsolutePositiveSectionCandidate DirectedCellModel DirectedLevelPost GroupoidEvaluation
  ConePartsSubstitution ConeSubstitution PullbackFormation SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition cell_post_map g k X B p :=
  let W := cell_object g (S k) X in
  let pair := ends g (S k) X in
  let e := term (ev g (S k) X) in
  let args := directed_face_args (S k) W (directed_level_post_ends g W X B pair p) in
  lft (cell_sg g (S k) B) (term (directed_level_post g (S k) W X B pair p e) :: args) 0.

Theorem cell_post_map_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (cell_post_map g k X B p)
    (maps [cell_object g (S k) X] (cell_object g (S k) B))).
Proof.
  intros checked gap Xt Bt pt. unfold cell_post_map. cbv zeta.
  destruct (universal_directed_face_types Sigma Gamma g k X checked gap Xt) as [Wt lower].
  cbv zeta in Wt,lower.
  apply directed_cell_model_lift_typed; try assumption.
  - intros j inside. destruct (lower j inside) as [left right]. split;
      eapply directed_level_post_typed; eassumption.
  - eapply directed_level_post_typed; try eassumption. now apply groupoid_evaluation_typed.
Qed.

Definition cell_degeneracy_args g k X :=
  let x := match k with
    | 0 => Cel (Hom (Some ([X],X)) g []) (id_ob X)
    | S _ => ev g k X
    end in
  let s := match k with 0 => [X] | S _ => absolute_cell_prefix g k X end in
  term (idc x) :: term x :: term x :: s.

Definition cell_degeneracy_map g k X :=
  lft (cell_sg g (S k) X) (cell_degeneracy_args g k X) 0.

Lemma cell_degeneracy_args_typed Sigma Gamma g k X :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_args Gamma (cell_degeneracy_args g k X)
    (sg_ctx (entries (cell_sg g (S k) X)))).
Proof.
  intros checked gap Xt.
  pose proof (AbsolutePositiveDelta.raw_positive_delta_args Sigma Gamma g k X checked gap Xt) as full.
  cbv zeta in full.
  rewrite absolute_parallel_entries_step, <- absolute_cell_entries in full.
  apply arguments_ext_iff in full as [model _].
  change (derivable Sigma (j_args Gamma (cell_degeneracy_args g k X)
    (sg_ctx (entries (cell_sg g (S k) X))))) in model.
  exact model.
Qed.

Lemma cell_degeneracy_args_apex g k X :
  last (cell_degeneracy_args g k X) (var 0) = cell_object g k X.
Proof.
  assert (apex : last (cell_degeneracy_args g k X) (var 0) = cell_object g k X).
  { unfold cell_degeneracy_args. destruct k as [|k]; [reflexivity|].
    change (last (term (idc (ev g (S k) X)) :: term (ev g (S k) X) ::
      term (ev g (S k) X) :: absolute_cell_prefix g (S k) X) (var 0) = cell_object g (S k) X).
    change (last ([term (idc (ev g (S k) X)); term (ev g (S k) X);
      term (ev g (S k) X)] ++ absolute_cell_prefix g (S k) X) (var 0) = cell_object g (S k) X).
    rewrite ConePartsSubstitution.last_app_nonempty.
    - set (prefix := absolute_cell_prefix g (S k) X).
      assert (width : length prefix = S (2*S k)).
      { unfold prefix. rewrite AbsolutePositiveDelta.gen_prefix_length. reflexivity. }
      rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ width).
      assert (slot : at_ prefix (2*S k) = cell_object g (S k) X).
      { unfold prefix. rewrite AbsolutePositiveDelta.nth_cell_prefix by lia.
        now rewrite Nat.sub_diag. }
      unfold at_ in slot.
      rewrite width in slot.
      replace (2*S k-S (2*S k)) with 0 in slot by lia.
      exact slot.
    - intro empty. pose proof (AbsolutePositiveDelta.gen_prefix_length g (S k) X) as width.
      rewrite empty in width. cbn [length] in width. lia. }
  exact apex.
Qed.

Theorem cell_degeneracy_map_typed Sigma Gamma g k X :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (cell_degeneracy_map g k X)
    (maps [cell_object g k X] (cell_object g (S k) X))).
Proof.
  intros checked gap Xt.
  pose proof (cell_degeneracy_args_typed Sigma Gamma g k X checked gap Xt) as model.
  pose proof (absolute_cell_lift_carrier_typed Sigma Gamma g (S k) X _ checked gap Xt model) as lift.
  now rewrite cell_degeneracy_args_apex in lift.
Qed.

Definition vertical_cell_pullback g k X B p :=
  pull (cell_object g (S k) X) (cell_object g k B) (cell_object g (S k) B)
    (cell_post_map g k X B p) (cell_degeneracy_map g k B).

Theorem vertical_cell_pullback_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (vertical_cell_pullback g k X B p) star).
Proof.
  intros checked gap Xt Bt pt.
  unfold vertical_cell_pullback.
  apply pull_typed; [exact checked| | | | |].
  - exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k X checked gap Xt)).
  - destruct k as [|k]; [exact Bt|].
    exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)).
  - exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)).
  - now apply cell_post_map_typed.
  - now apply cell_degeneracy_map_typed.
Qed.

Definition vertical_cell_projection g k X B p :=
  gen (pull_sg (cell_object g (S k) X) (cell_object g k B) (cell_object g (S k) B)
    (cell_post_map g k X B p) (cell_degeneracy_map g k B)) 1.

Theorem vertical_cell_projection_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (vertical_cell_projection g k X B p)
    (maps [vertical_cell_pullback g k X B p] (cell_object g (S k) X))).
Proof.
  intros checked gap Xt Bt pt.
  apply pull_first_projection_typed; [exact checked| | | | |].
  - exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k X checked gap Xt)).
  - destruct k as [|k]; [exact Bt|].
    exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)).
  - exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)).
  - now apply cell_post_map_typed.
  - now apply cell_degeneracy_map_typed.
Qed.

Local Lemma substituted_universal_ends rho g k X i :
  substitute_level_ends rho (ends g k X) i = ends g k (sub rho X) i.
Proof. exact (AbsolutePositiveDelta.absolute_ends_substitution rho g k X i). Qed.

Local Lemma substituted_evaluation_term rho g k X :
  sub rho (term (ev g k X)) = term (ev g k (sub rho X)).
Proof. exact (f_equal term (AbsolutePositiveDelta.absolute_ev_substitution rho g k X)). Qed.

Lemma cell_post_map_substitution rho g k X B p :
  sub rho (cell_post_map g k X B p) = cell_post_map g k (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold cell_post_map. cbv zeta.
  change (sub rho (lft ?P ?args 0)) with (lft (sub_sg rho P) (sub_args rho args) 0).
  rewrite absolute_cell_substitution.
  change (sub_args rho (?t :: ?s)) with (sub rho t :: sub_args rho s).
  rewrite directed_face_args_substitution,AbsolutePositiveDelta.absolute_cell_object_substitution.
  change (sub rho (term (directed_level_post g _ _ _ _ _ _ _))) with
    (term (sub_cel rho (directed_level_post g (S k) (cell_object g (S k) X)
      X B (ends g (S k) X) p (term (ev g (S k) X))))).
  rewrite directed_level_post_substitution,AbsolutePositiveDelta.absolute_cell_object_substitution,
    substituted_evaluation_term.
  f_equal. f_equal.
  - f_equal. apply directed_level_post_ext. intros. now apply substituted_universal_ends.
  - apply directed_face_args_ext. intros i inside.
    change (substitute_level_ends rho
      (directed_level_post_ends g (cell_object g (S k) X) X B (ends g (S k) X) p) i =
      directed_level_post_ends g (cell_object g (S k) (sub rho X)) (sub rho X)
        (sub rho B) (ends g (S k) (sub rho X)) (sub rho p) i).
    rewrite directed_level_post_ends_substitution,AbsolutePositiveDelta.absolute_cell_object_substitution.
    unfold directed_level_post_ends.
    rewrite substituted_universal_ends. f_equal;
      apply (f_equal term), directed_level_post_ext; intros; now apply substituted_universal_ends.
Qed.

Local Lemma directed_cell_prefix_substitution rho g k X :
  sub_args rho (absolute_cell_prefix g k X) = absolute_cell_prefix g k (sub rho X).
Proof.
  unfold absolute_cell_prefix,sub_args. rewrite map_map.
  apply map_ext. intro i. change (gen (sub_sg rho (cell_sg g k X)) i = gen (cell_sg g k (sub rho X)) i).
  now rewrite absolute_cell_substitution.
Qed.

Local Lemma cell_degeneracy_args_substitution rho g k X :
  sub_args rho (cell_degeneracy_args g k X) = cell_degeneracy_args g k (sub rho X).
Proof.
  unfold cell_degeneracy_args.
  assert (eval : sub_cel rho (match k with
    | 0 => Cel (Hom (Some ([X],X)) g []) (id_ob X)
    | S _ => ev g k X
    end) = match k with
    | 0 => Cel (Hom (Some ([sub rho X],sub rho X)) g []) (id_ob (sub rho X))
    | S _ => ev g k (sub rho X)
    end).
  { destruct k; [cbn [sub_cel sub_hom hom_of term base_of gap_of faces map];
      reflexivity|apply AbsolutePositiveDelta.absolute_ev_substitution]. }
  set (x := match k with 0 => Cel (Hom (Some ([X],X)) g []) (id_ob X) | S _ => ev g k X end) in *.
  set (s := match k with 0 => [X] | S _ => absolute_cell_prefix g k X end) in *.
  change (sub_args rho (term (idc x) :: term x :: term x :: s)) with
    (term (sub_cel rho (idc x)) :: term (sub_cel rho x) :: term (sub_cel rho x) :: sub_args rho s).
  rewrite AbsolutePositiveDelta.absolute_idc_substitution,eval.
  assert (prefix : sub_args rho s = match k with
    | 0 => [sub rho X] | S _ => absolute_cell_prefix g k (sub rho X) end).
  { destruct k; [reflexivity|apply directed_cell_prefix_substitution]. }
  now rewrite prefix.
Qed.

Lemma cell_degeneracy_map_substitution rho g k X :
  sub rho (cell_degeneracy_map g k X) = cell_degeneracy_map g k (sub rho X).
Proof.
  unfold cell_degeneracy_map.
  change (sub rho (lft (cell_sg g (S k) X) (cell_degeneracy_args g k X) 0)) with
    (lft (sub_sg rho (cell_sg g (S k) X)) (sub_args rho (cell_degeneracy_args g k X)) 0).
  now rewrite absolute_cell_substitution,cell_degeneracy_args_substitution.
Qed.

Lemma vertical_cell_pullback_substitution rho g k X B p :
  sub rho (vertical_cell_pullback g k X B p) =
  vertical_cell_pullback g k (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold vertical_cell_pullback.
  now rewrite pull_substitution, !AbsolutePositiveDelta.absolute_cell_object_substitution,
    cell_post_map_substitution,cell_degeneracy_map_substitution.
Qed.

Lemma vertical_cell_projection_substitution rho g k X B p :
  sub rho (vertical_cell_projection g k X B p) =
  vertical_cell_projection g k (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold vertical_cell_projection.
  now rewrite subst_pull_part, !AbsolutePositiveDelta.absolute_cell_object_substitution,
    cell_post_map_substitution,cell_degeneracy_map_substitution.
Qed.
