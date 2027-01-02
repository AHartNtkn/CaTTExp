(* The section candidate selects the first terminal cell and all lower faces. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveRepeat CarrierSourceFormation ConePartsSubstitution JudgmentPresentations
  LiftCarrierFormation MorphismPrefixFormation PlacesAmbientSyntax RuleWidths SubstitutionJudgment TermFormation.
Import ListNotations.

Definition absolute_positive_section_model g n C :=
  skipn 3 (gens (parallel_sg g (S (S n)) C)).

Definition absolute_positive_section_candidate g n C :=
  lft (cell_sg g n C) (absolute_positive_section_model g n C) 0.

Local Lemma absolute_cell_parallel_context_tail g n C :
  skipn 3 (sg_ctx (entries (parallel_sg g (S (S n)) C))) =
  sg_ctx (entries (cell_sg g n C)).
Proof.
  rewrite absolute_parallel_entries_step, (absolute_parallel_entries_step g n C), absolute_cell_entries.
  reflexivity.
Qed.

Theorem absolute_positive_section_model_typed Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma (absolute_positive_section_model g n C)
    (sg_ctx (entries (cell_sg g n C)))).
Proof.
  intros checked gap Ct.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S (S n)) C checked gap Ct) as formed.
  pose proof (generated_structure_typed Sigma Gamma Last _ formed) as generated.
  change (derivable Sigma (j_args Gamma (gens (parallel_sg g (S (S n)) C))
    (sg_ctx (entries (parallel_sg g (S (S n)) C))))) in generated.
  pose proof (arguments_skipn Sigma Gamma 3 _ _ generated) as tail.
  rewrite absolute_cell_parallel_context_tail in tail. exact tail.
Qed.

Theorem carrier_tail_lift_typed Sigma Gamma later s :
  last_signature_over Sigma Gamma (later ++ [carrier]) ->
  derivable Sigma (j_args Gamma s (sg_ctx (later ++ [carrier]))) ->
  let P := Sg Last (later ++ [carrier]) in
  derivable Sigma (j_tm Gamma (lft P s 0) (maps [last s (var 0)] (gen P 0))).
Proof.
  intros formed args P.
  set (n := total entry_size later).
  assert (width : length s = S n).
  { rewrite (arguments_length _ _ _ _ args), sg_ctx_length,total_entry_size_app.
    unfold n. cbn [total entry_size]. lia. }
  assert (size : sg_size P = S n).
  { unfold sg_size,P. cbn [entries]. rewrite total_entry_size_app.
    unfold n. cbn [total entry_size]. lia. }
  assert (bound : 0 < sg_mor P).
  { unfold sg_mor,P. cbn [entries]. rewrite CarrierSourceFormation.total_app. cbn [total mor_size]. lia. }
  assert (target : mor_ty Last (entries P) 0 s (gens P) (lifts P s 0)
    (one_mor Last (entries P) s) = maps [last s (var 0)] (gen P 0)).
  { change (mor_ty Last (later ++ [carrier]) 0 s (gens P) (lifts P s 0)
      (one_mor Last (later ++ [carrier]) s) = maps [last s (var 0)] (gen P 0)).
    pose proof (morphism_carrier_type Last later [] s (gens P) (lifts P s 0)
      (one_mor Last (later ++ [carrier]) s)) as result.
    cbv zeta in result. cbn [total] in result. rewrite result.
    fold n. now rewrite (AbsolutePositiveDelta.nth_parallel_last s n width),
      (AbsolutePositiveDelta.parallel_last_from_gen P n size). }
  eapply derive.
  - apply r_tm. cbn [rule_tm]. apply (Logic.proj2 (Nat.ltb_lt _ _)) in bound.
    assert (dir_of P = Last) as direction by reflexivity.
    rewrite bound,direction,target. reflexivity.
  - change (Forall (derivable Sigma)
      ((j_side (s_signature P) :: sg_ok Gamma P) ++ [j_args Gamma s (sg_ctx (entries P))])).
    apply Forall_app. split.
    + apply signature_over_iff in formed. exact formed.
    + now constructor.
Qed.

Theorem absolute_cell_lift_carrier_typed Sigma Gamma g n C s :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (cell_sg g n C)))) ->
  derivable Sigma (j_tm Gamma (lft (cell_sg g n C) s 0)
    (maps [last s (var 0)] (gen (cell_sg g n C) 0))).
Proof.
  intros checked gap Ct args.
  pose proof (absolute_cell_signature_formed Sigma Gamma g n C checked gap Ct) as formed.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g n C) as (later & shape & _).
  assert (cell_shape : cell_sg g n C =
    Sg Last ((field (absolute_parallel_first_ty g n C) [Some 1] :: later) ++ [carrier])).
  { change (Sg Last (entries (cell_sg g n C)) = Sg Last ((field (absolute_parallel_first_ty g n C) [Some 1] :: later) ++ [carrier])).
    now rewrite absolute_cell_entries,shape. }
  rewrite cell_shape in formed,args |- *. cbn [entries] in formed,args.
  now apply carrier_tail_lift_typed.
Qed.

Local Lemma section_model_apex g n C :
  last (absolute_positive_section_model g n C) (var 0) =
  absolute_parallel_apex g (S (S n)) C.
Proof.
  set (P := parallel_sg g (S (S n)) C).
  set (N := 2*S (S n)).
  assert (size : sg_size P = S N) by apply AbsoluteParallelTyping.parallel_size.
  assert (len : length (gens P) = S N).
  { unfold gens. now rewrite length_map,length_rev,length_seq. }
  assert (tail_len : length (skipn 3 (gens P)) = S (N-3)).
  { rewrite length_skipn,len. unfold N. lia. }
  unfold absolute_positive_section_model,absolute_parallel_apex. fold P.
  rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ tail_len).
  rewrite nth_skipn.
  replace (3+(N-3)) with N by (unfold N; lia).
  exact (AbsolutePositiveDelta.parallel_last_from_gen P N size).
Qed.

Theorem absolute_positive_section_candidate_typed Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (absolute_positive_section_candidate g n C) (fst (trunc g (S (S n)) C))).
Proof.
  intros checked gap positive Ct.
  unfold absolute_positive_section_candidate.
  pose proof (absolute_positive_section_model_typed Sigma Gamma g n C checked gap Ct) as model.
  pose proof (absolute_cell_lift_carrier_typed Sigma Gamma g n C _ checked gap Ct model) as typed.
  rewrite section_model_apex in typed.
  unfold trunc. replace (S (S n)-2) with n by lia.
  destruct n; [lia|exact typed].
Qed.
