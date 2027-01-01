(* Read the ordinary morphism variables in a formed frame. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes OrdinaryLastLiftFormation CompleteSubstitution ConeSubstitution JudgmentPresentations
  MorphismContextSubstitution MorphismContractionComputation MorphismPrefixFormation MorphismTelescopeFormation OrdinaryMorphismFormation
  Presupposition RuleScope RuleWidths ScopePremises SignatureContractionSubstitution SignatureScope
  SourceSubstitution SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Local Lemma split_relative_arguments Sigma Gamma T H s h :
  length h = length H ->
  derivable Sigma (j_args Gamma (h ++ s) (H ++ T)) ->
  derivable Sigma (j_args Gamma s T) /\ derivable Sigma (j_args Gamma h (sub_ctx (at_ s) H)).
Proof.
  revert h. induction H as [|A H IH]; intros [|t h] width typed; try discriminate.
  - cbn [app sub_ctx] in *. split; [exact typed|].
    apply arguments_empty_iff. exact (arguments_context _ _ _ _ typed).
  - apply arguments_ext_iff in typed as [tail head].
    destruct (IH h ltac:(now inversion width) tail) as [base inner].
    split; [exact base|]. apply arguments_ext_iff. split; [exact inner|].
    cbn [app] in head.
    change (derivable Sigma (j_tm Gamma t ((sub_ty (up_sub (length H) (at_ s)) A)[^h]))).
    replace (length H) with (length h) by now inversion width.
    now rewrite OrdinaryMorphismFormation.instantiate_context_head.
Qed.

Section Frame.
Context (Sigma : list opaque) (Gamma : list ty) (es : list entry) (source : list tm).
Local Abbreviation P := (Sg Last es).
Local Abbreviation n := (sg_size P).
Local Abbreviation m := (sg_mor P).
Local Abbreviation width := (n + m).
Local Abbreviation F := (morphism_frame P source).
Local Abbreviation Delta := (F ++ Gamma).
Local Abbreviation s := (wks width source).
Local Abbreviation t := (vs m n).
Local Abbreviation h := (vs 0 m).
Local Abbreviation Q := (wk_sg width P).

Theorem last_frame_morphism_variables :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last es -> derivable Sigma (j_args Gamma source (sg_ctx es)) ->
  derivable Sigma (j_ctx Delta) ->
  derivable Sigma (j_args Delta t (sg_ctx (entries Q))) /\ derivable Sigma (j_args Delta h (mor_ctx Q s t (one_mor Last (entries Q) s))).
Proof.
  intros registry signature src formed.
  pose proof (formed_signature_placement_in_any Sigma Gamma Last es signature) as any_P.
  destruct (any_signature_entries _ any_P) as (base & base_placed).
  apply signature_over_iff in signature as facts.
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Sigma Gamma Last es registry any_P (Forall_inv_tail facts))
    as (scope & ctx_scope).
  assert (arg_width : length source = n).
  { now rewrite (arguments_length _ _ _ _ src), sg_ctx_length. }
  pose proof (variables_of_weakened_telescope Sigma Gamma F [] formed) as vars.
  change (derivable Sigma (j_args Delta (vs 0 (length F))
    (sub_ctx (shift_variables (length F)) F))) in vars.
  rewrite morphism_frame_width in vars.
  pose proof (morphism_contraction_data_substitution (length Gamma) (shift_variables width) AnySignature Last es source
    base_placed scope ctx_scope arg_width) as data.
  change (sub_ctx (shift_variables width) F =
    morphism_frame (sub_sg (shift_variables width) P) (sub_args (shift_variables width) source) /\ sub_args (shift_variables width) (one_mor Last es source ++ source) =
      one_mor Last (entries (sub_sg (shift_variables width) P)) (sub_args (shift_variables width) source) ++
      sub_args (shift_variables width) source) in data.
  destruct data as [moved_frame _].
  rewrite moved_frame in vars.
  unfold shift_variables in vars.
  rewrite <- ConeSubstitution.wk_sg_as_sub, <- MorphismContractionComputation.wks_as_sub in vars.
  assert (nQ : sg_size Q = n).
  { rewrite ConeSubstitution.wk_sg_as_sub. apply substituted_signature_entry_size. }
  assert (mQ : sg_mor Q = m) by apply RuleWidths.wk_signature_mor_length.
  change (derivable Sigma (j_args Delta (vs 0 width)
    (mor_ctx (wk_sg (sg_size Q) Q) (wks (sg_size Q) s) (vs 0 (sg_size Q))
      (wks (sg_size Q) (one_mor Last (entries Q) s)) ++ sg_ctx (entries Q)))) in vars.
  rewrite nQ in vars.
  set (H := mor_ctx (wk_sg n Q) (wks n s) (vs 0 n) (wks n (one_mor Last (entries Q) s))) in *.
  assert (vars_split : vs 0 width = h ++ t).
  { unfold vs. rewrite (Nat.add_comm n m), seq_app, map_app. reflexivity. }
  rewrite vars_split in vars.
  assert (h_width : length h = length H).
  { unfold H. rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, mQ. apply telescope_variables_length. }
  destruct (split_relative_arguments _ _ _ _ _ _ h_width vars) as (target & morphism).
  destruct (morphism_signature_weakening (length Gamma) width Last es AnySignature base_placed scope ctx_scope)
    as (pQ & scopeQ & ctxQ).
  pose proof (morphism_frame_instantiation_at_placement (width + length Gamma) Last (entries Q) s t
    pQ scopeQ ctxQ) as read.
  specialize (read ltac:(unfold s, wks; rewrite length_map; change (length source = sg_size Q); rewrite nQ; exact arg_width)
    ltac:(change (length t = sg_size Q); rewrite nQ; apply telescope_variables_length)).
  cbv zeta in read.
  change (sub_ctx (at_ t) (mor_ctx (wk_sg (sg_size Q) Q) (wks (sg_size Q) s) (vs 0 (sg_size Q))
    (wks (sg_size Q) (one_mor Last (entries Q) s))) = mor_ctx Q s t (one_mor Last (entries Q) s)) in read.
  rewrite nQ in read.
  change (sub_ctx (at_ t) H = mor_ctx Q s t (one_mor Last (entries Q) s)) in read.
  now rewrite read in morphism.
Qed.
End Frame.
