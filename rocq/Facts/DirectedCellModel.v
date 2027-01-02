(* Read and assemble the directed cell telescope at an arbitrary apex. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveSectionCandidate ConeSubstitution ContractionReflexivityTyping
  Presupposition SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Fixpoint directed_face_args (k : nat) (W : tm) (ends : nat -> tm * tm) : list tm :=
  match k with
  | 0 => [W]
  | S n => snd (ends n) :: fst (ends n) :: directed_face_args n W ends
  end.

Local Lemma directed_face_args_length k W ends :
  length (directed_face_args k W ends) = 1+2*k.
Proof. induction k; cbn [directed_face_args length]; lia. Qed.

Local Lemma directed_face_args_last k W ends :
  last (directed_face_args k W ends) (var 0) = W.
Proof. induction k; [reflexivity|]. destruct k; [reflexivity|exact IHk]. Qed.

Local Lemma directed_face_args_apex k W ends :
  at_ (directed_face_args k W ends) (2*k) = W.
Proof.
  induction k; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia. exact IHk.
Qed.

Local Lemma directed_face_args_ends k W ends j :
  j < k ->
  (at_ (directed_face_args k W ends) (2*k-1-2*j),
   at_ (directed_face_args k W ends) (2*k-2-2*j)) = ends j.
Proof.
  induction k; [lia|]. intros inside.
  destruct (Nat.eq_dec j k) as [->|earlier].
  - replace (2*S k-1-2*k) with 1 by lia.
    replace (2*S k-2-2*k) with 0 by lia.
    change ((fst (ends k),snd (ends k)) = ends k). destruct (ends k); reflexivity.
  - replace (2*S k-1-2*j) with (S (S (2*k-1-2*j))) by lia.
    replace (2*S k-2-2*j) with (S (S (2*k-2-2*j))) by lia.
    apply IHk. lia.
Qed.

Lemma directed_face_instance g k W X ends :
  (absolute_parallel_first_ty g k X)[^ directed_face_args k W ends] = level_ty g k W X ends.
Proof.
  rewrite AbsolutePositiveDelta.parallel_first_instance by apply directed_face_args_length.
  rewrite directed_face_args_apex.
  apply absolute_parallel_level_ext. intros. now apply directed_face_args_ends.
Qed.

Lemma directed_face_args_typed_iff Sigma Gamma g k W X ends :
  derivable Sigma (j_args Gamma (directed_face_args k W ends) (sg_ctx (entries (parallel_sg g k X)))) <->
  derivable Sigma (j_tm Gamma W star) /\
  forall j, j < k ->
    derivable Sigma (j_tm Gamma (fst (ends j)) (level_ty g j W X ends)) /\
    derivable Sigma (j_tm Gamma (snd (ends j)) (level_ty g j W X ends)).
Proof.
  induction k as [|k IH].
  - change (directed_face_args 0 W ends) with [W].
    change (sg_ctx (entries (parallel_sg g 0 X))) with [star].
    rewrite arguments_ext_iff,arguments_empty_iff. cbn [sub_ty tr_ty].
    split.
    + intros [_ typed]. split; [exact typed|intros; lia].
    + intros [typed _]. split; [exact (term_context _ _ _ _ typed)|exact typed].
  - rewrite absolute_parallel_entries_step.
    change (directed_face_args (S k) W ends) with
      (snd (ends k) :: fst (ends k) :: directed_face_args k W ends).
    change (sg_ctx (field (absolute_parallel_second_ty g k X) [Some 1] ::
        field (absolute_parallel_first_ty g k X) [Some 1] :: entries (parallel_sg g k X))) with
      (absolute_parallel_second_ty g k X :: absolute_parallel_first_ty g k X ::
        sg_ctx (entries (parallel_sg g k X))).
    rewrite !arguments_ext_iff, directed_face_instance, absolute_parallel_second_level.
    pose proof (ContractionReflexivityTyping.reflexivity_substitute_outer
      (absolute_parallel_first_ty g k X) [fst (ends k)] (directed_face_args k W ends)) as layer.
    change ((wk_ty 1 (absolute_parallel_first_ty g k X))[^ fst (ends k) :: directed_face_args k W ends]
      = (absolute_parallel_first_ty g k X)[^ directed_face_args k W ends]) in layer.
    rewrite layer,directed_face_instance,IH.
    split.
    + intros [[apex_prior left] right]. destruct apex_prior as [apex prior].
      split; [exact apex|]. intros j inside.
      destruct (Nat.eq_dec j k) as [->|earlier]; [now split|apply prior; lia].
    + intros [apex each].
      destruct (each k ltac:(lia)) as [left right].
      split; [|exact right]. split; [|exact left]. split; [exact apex|].
      intros j inside. apply each; lia.
Qed.

Local Lemma directed_face_args_list k W ends :
  directed_face_args k W ends =
  rev (W :: flat_map (fun i => [fst (ends i);snd (ends i)]) (seq 0 k)).
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [directed_face_args]. rewrite IH,seq_S,flat_map_app.
  cbn [flat_map app]. rewrite app_comm_cons, rev_app_distr. reflexivity.
Qed.

Theorem universal_directed_face_types Sigma Gamma g k X :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma X star) ->
  let W := cell_object g (S k) X in let pair := ends g (S k) X in
  derivable Sigma (j_tm Gamma W star) /\
  forall j, j < S k ->
    derivable Sigma (j_tm Gamma (fst (pair j)) (level_ty g j W X pair)) /\
    derivable Sigma (j_tm Gamma (snd (pair j)) (level_ty g j W X pair)).
Proof.
  intros checked gap Xt W pair.
  destruct (absolute_cell_prefix_and_top Sigma Gamma g (S k) X checked gap Xt) as [lower _].
  rewrite AbsolutePositiveDelta.absolute_cell_prefix_ends in lower.
  change (gen (cell_sg g (S k) X) 0) with W in lower.
  fold pair in lower. rewrite <- directed_face_args_list in lower.
  now apply directed_face_args_typed_iff in lower.
Qed.

Theorem directed_cell_model_lift_typed Sigma Gamma g k W X ends t :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  (forall j, j < k ->
    derivable Sigma (j_tm Gamma (fst (ends j)) (level_ty g j W X ends)) /\
    derivable Sigma (j_tm Gamma (snd (ends j)) (level_ty g j W X ends))) ->
  derivable Sigma (j_tm Gamma t (level_ty g k W X ends)) ->
  derivable Sigma (j_tm Gamma (lft (cell_sg g k X) (t :: directed_face_args k W ends) 0)
    (maps [W] (gen (cell_sg g k X) 0))).
Proof.
  intros checked gap Wt Xt prefix typed.
  pose proof (absolute_cell_lift_carrier_typed Sigma Gamma g k X (t :: directed_face_args k W ends)
    checked gap Xt) as lift.
  assert (args : derivable Sigma
    (j_args Gamma (t :: directed_face_args k W ends) (sg_ctx (entries (cell_sg g k X))))).
  { rewrite absolute_cell_entries.
    change (sg_ctx (field (absolute_parallel_first_ty g k X) [Some 1] ::
        entries (parallel_sg g k X))) with
      (absolute_parallel_first_ty g k X :: sg_ctx (entries (parallel_sg g k X))).
    apply arguments_ext_iff. rewrite directed_face_instance. split; [|exact typed].
    apply directed_face_args_typed_iff. now split. }
  specialize (lift args).
  assert (last : last (t :: directed_face_args k W ends) (var 0) = W).
  { transitivity (last (directed_face_args k W ends) (var 0));
      [destruct k; reflexivity|apply directed_face_args_last]. }
  now rewrite last in lift.
Qed.

Lemma directed_face_args_substitution rho k W ends :
  sub_args rho (directed_face_args k W ends) =
  directed_face_args k (sub rho W) (fun i => (sub rho (fst (ends i)),sub rho (snd (ends i)))).
Proof.
  unfold sub_args. induction k; [reflexivity|].
  cbn [directed_face_args map fst snd]. now rewrite IHk.
Qed.

Lemma directed_face_args_ext k W left right :
  (forall i, i < k -> left i = right i) ->
  directed_face_args k W left = directed_face_args k W right.
Proof.
  induction k as [|k IH]; intros same; [reflexivity|].
  cbn [directed_face_args]. rewrite same by lia. f_equal. f_equal.
  apply IH. intros. apply same. lia.
Qed.
