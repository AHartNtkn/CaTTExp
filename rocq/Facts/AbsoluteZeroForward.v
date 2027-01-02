(* Read both absolute zero comparisons and append them over a fixed prior model. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelAppend AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsoluteTruncationContractibleAppend AbsolutePositiveForward RecordedSourceActions
  AbsolutePropositionReadback CompleteSubstitution ConeSubstitution ContractionReflexivity
  EqualityPathTransport EqualityTelescopeFormation PasteSubstitution Presupposition
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition absolute_zero_leg (first : bool) g C := gen (parallel_sg g 2 C) (if first then 1 else 2).

Local Definition zero_delta_arguments g C :=
  let x := Cel (Hom (Some ([C],C)) g []) (id_ob C) in
  [term (idc x);term (idc x);term x;term x;C].

Local Definition zero_delta_leg_type first g C :=
  eqT (maps [C] C)
    (thenm C (absolute_parallel_apex g 2 C) C (delta g 2 C) (absolute_zero_leg first g C))
    (id_ob C).

Local Definition zero_delta_beta_template (first : bool) g :=
  cone_beta (parallel_sg g 2 (var 0)) (zero_delta_arguments g (var 0))
    (if first then 1 else 2).

Local Lemma zero_delta_beta_template_typed first g :
  g <= 1 ->
  derivable [] (j_tm [star] (zero_delta_beta_template first g) (zero_delta_leg_type first g (var 0))).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  destruct g as [|[|g]],first; intro gap; try lia;
    apply (run_sound [] 40 [] _ empty); vm_compute; reflexivity.
Qed.

Local Definition zero_delta_beta first g C := sub (at_ [C]) (zero_delta_beta_template first g).

Local Lemma zero_delta_beta_typed Sigma Gamma first g C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (zero_delta_beta first g C) (zero_delta_leg_type first g C)).
Proof.
  intros checked gap Ct.
  pose proof (derivable_registry_extension [] Sigma _ (zero_delta_beta_template_typed first g gap)) as templ.
  assert (args : derivable Sigma (j_sub Gamma [C] [star])).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    apply arguments_ext_iff. split; [|exact Ct].
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args templ) as image.
  unfold zero_delta_leg_type in image |- *.
  rewrite subst_eqT, subst_thenm, subst_identity, absolute_positive_delta_substitution in image.
  unfold absolute_parallel_apex,absolute_zero_leg in image |- *.
  repeat change (sub (at_ [C]) (gen ?P ?j)) with (gen (sub_sg (at_ [C]) P) j) in image.
  now rewrite !absolute_parallel_substitution in image.
Qed.

Local Definition absolute_zero_first_readback g C s e :=
  let P := absolute_parallel_apex g 2 C in
  let a := absolute_zero_leg true g C in let b := absolute_zero_leg false g C in
  let d := delta g 2 C in let T := maps [P] C in
  let sa := AbsolutePropositionReadback.selected_right_projection P C s d a e (zero_delta_beta true g C) in
  let sb := AbsolutePropositionReadback.selected_right_projection P C s d b e (zero_delta_beta false g C) in
  let backwards := equality_path_rebase false 1 T a a s (reflT T a) sa in
  equality_path_rebase true 1 T a s b backwards sb.

Local Lemma absolute_zero_first_readback_typed Sigma Gamma g C s e :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) ->
  derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_zero_first_readback g C s e) (absolute_parallel_cmp g 2 C 0)).
Proof.
  intros checked gap Ct st et.
  destruct (absolute_parallel_generators_typed Sigma Gamma g 2 C checked gap Ct) as [Pt legs].
  destruct (legs 0 ltac:(lia)) as [left right].
  set (P := absolute_parallel_apex g 2 C).
  set (a := absolute_zero_leg true g C).
  set (b := absolute_zero_leg false g C).
  set (T := maps [P] C).
  change (derivable Sigma (j_tm Gamma a T)) in left.
  change (derivable Sigma (j_tm Gamma b T)) in right.
  change (derivable Sigma (j_tm Gamma s T)) in st.
  pose proof (absolute_positive_delta_typed Sigma Gamma g 0 C checked gap Ct) as dt.
  pose proof (zero_delta_beta_typed Sigma Gamma true g C checked gap Ct) as ba.
  pose proof (zero_delta_beta_typed Sigma Gamma false g C checked gap Ct) as bb.
  pose proof (AbsolutePropositionReadback.selected_right_projection_typed Sigma Gamma P C s (delta g 2 C) a e
    (zero_delta_beta true g C) checked Pt Ct st dt left ba et) as sa.
  pose proof (AbsolutePropositionReadback.selected_right_projection_typed Sigma Gamma P C s (delta g 2 C) b e
    (zero_delta_beta false g C) checked Pt Ct st dt right bb et) as sb.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked st)) as Tt.
  assert (valid : derivable Sigma (j_side (s_gap Eq 1 T))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  assert (id_t : derivable Sigma (j_tm Gamma (reflT T a) (eqT T a a))).
  { unfold reflT. apply (refl_at_typed Sigma Gamma 1 T a a).
    exact (equality_type_formation_at_last_gap Sigma Gamma T a a Tt left left). }
  unfold absolute_zero_first_readback. fold P a b T.
  change (absolute_parallel_cmp g 2 C 0) with (cell Eq 1 T a b).
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.

Theorem absolute_zero_raw_to_fields Sigma Gamma g C s e :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) ->
  derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_zero_first_readback g C s e)
    (absolute_parallel_cmp g 2 C 0)) /\
  derivable Sigma (j_tm Gamma (absolute_positive_directed_readback g 0 1 C s e)
    (absolute_parallel_cmp g 2 C 1)).
Proof.
  intros checked gap Ct st et. split.
  - now apply absolute_zero_first_readback_typed.
  - apply absolute_positive_directed_readback_typed; auto.
Qed.

Theorem append_absolute_zero_from_raw Sigma Gamma es i g args :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es ->
  carrier_at es i ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let C := at_ args i in
  forall s e, derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) ->
  derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s)) ->
  derivable Sigma (j_args Gamma
    (absolute_positive_directed_readback g 0 1 C s e :: absolute_zero_first_readback g C s e :: args)
    (sg_ctx (append_absolute_parallel_pair es i g 0))).
Proof.
  intros checked gap formed carrier model C s e st et.
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i formed carrier) as generic.
  pose proof (substitute_relative_term _ _ _ _ _ _ checked model generic) as Ct.
  change (derivable Sigma (j_tm Gamma C star)) in Ct.
  apply append_absolute_parallel_pair_arguments_iff. split; [exact model|].
  now apply absolute_zero_raw_to_fields.
Qed.
