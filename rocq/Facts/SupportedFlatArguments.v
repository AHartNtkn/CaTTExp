(* The flattened list of argument checks has the displayed support. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionRank ContractionTypedSupport RuleWidths
  SupportedSubstitution SupportedSubstitutionRows TypedSignaturePremises.

Local Lemma flat_argument_premise_names Γ s T ps :
  scoped_ctx (length Γ) T -> subst_ok Γ s T = Some ps ->
  forall J, In J ps ->
  List.incl (local_typing_names Γ J)
    (ambient_context_names (length Γ) T ++ argument_names (length Γ) s).
Proof.
  revert T ps. induction s as [|t s IH]; intros [|A T] ps scope row J member;
    try discriminate.
  - injection row as <-. destruct member as [<-|[]]. now intros i [].
  - cbn [subst_ok] in row. destruct (subst_ok Γ s T) as [tail|] eqn:tail_row; [|discriminate].
    injection row as <-. destruct scope as [head_scope tail_scope].
    assert (width : length s = length T) by exact (subst_ok_length _ _ _ _ tail_row).
    intros i occurs. cbn [ambient_context_names argument_names flat_map].
    destruct member as [<-|member].
    + cbn [local_typing_names] in occurs. apply in_app_or in occurs as [base|term].
      * apply instantiation_support in base; [|now rewrite width].
        apply in_app_or in base as [in_args|in_A].
        -- repeat rewrite in_app_iff. tauto.
        -- rewrite width in in_A. repeat rewrite in_app_iff. tauto.
      * repeat rewrite in_app_iff. tauto.
    + pose proof (IH T tail tail_scope tail_row J member i occurs) as used.
      repeat rewrite in_app_iff in *. tauto.
Qed.

Lemma supported_flat_arguments Σ Γ Δ W f s T ps :
  supported_substitution Σ Γ Δ W f ->
  scoped_ctx (length Γ) T ->
  List.incl (ambient_context_names (length Γ) T ++ argument_names (length Γ) s) W ->
  subst_ok Γ s T = Some ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  exists qs, subst_ok Δ (sub_args f s) (sub_ctx f T) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros typed scope support row IH.
  apply (transport_flat_arguments Σ Γ Δ f
    (fun J => supported_substitution_preserves_at Σ J /\ List.incl (local_typing_names Γ J) W)
    s T ps); [| |exact row|].
  - intros _. exact (supported_target_formed typed).
  - intros t A [image names]. exact (image Δ W f typed names).
  - rewrite Forall_forall in IH |- *.
    intros J member. split; [exact (IH J member)|].
    intros i used. apply support. exact (flat_argument_premise_names Γ s T ps scope row J member _ used).
Qed.
