(* Transport of signature premises and contraction arguments at their actual binder depths. *)
From Stdlib Require Import Lia List PeanoNat.
From CaTTExp.Kernel Require Import Renaming Rules Scope.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution RenamingInduction
  RenamingSyntax RuleScope RuleWidths ScopeTraversal SignatureContextSubstitution
  SignatureInversePremises SignaturePlacedContextSubstitution SignaturePremiseRenaming
  StructureSourceSubstitution SubstitutionInduction TypingScope.
Import ListNotations.

Lemma contraction_input_scoped Σ Ω E K :
  definitions_ok Σ -> contracts_to Ω E = Some K ->
  Forall (derivable Σ) (premises K) -> scoped_tel (length Ω) E.
Proof.
  intros checked row core. apply (contraction_input_scope Σ Ω E K row core).
  eapply Forall_impl; [|exact core].
  exact (RuleScope.derivable_full_scope Σ (checked_registry_term_results Σ checked)).
Qed.

Lemma transport_flat_arguments Σ Ω target f (motive : judgment -> Prop) s T ps :
  (motive (j_ctx Ω) -> derivable Σ (j_ctx target)) ->
  (forall t A, motive (j_tm Ω t A) -> derivable Σ (j_tm target (sub f t) (sub_ty f A))) ->
  subst_ok Ω s T = Some ps -> Forall motive ps ->
  exists qs, subst_ok target (sub_args f s) (sub_ctx f T) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros context term. revert T ps.
  induction s as [|t s IH]; intros [|A T] ps row premises; try discriminate.
  - injection row as <-. exists [j_ctx target]; split; [reflexivity|].
    constructor; [exact (context (Forall_inv premises))|constructor].
  - cbn [subst_ok] in row.
    destruct (subst_ok Ω s T) as [tail|] eqn:checked; [|discriminate].
    injection row as <-.
    destruct (IH T tail checked (Forall_inv_tail premises)) as (image & args & typed_args).
    cbn [sub_ctx subst_ok]. change (sub_args f (t :: s)) with (sub f t :: sub_args f s).
    cbn [subst_ok]. rewrite args. eexists. split; [reflexivity|]. constructor; [|exact typed_args].
    pose proof (term t (A[^ s]) (Forall_inv premises)) as head.
    now rewrite subst_instantiated_type, (subst_ok_length _ _ _ _ checked) in head.
Qed.

Lemma rename_flat_arguments Σ Ω Γ Δ F ρ s T ps :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  subst_ok Ω s T = Some ps -> Forall (renaming_preserves_at Σ) ps ->
  let target := ren_prefix ρ F ++ Δ in
  let lifted := up_ren (length F) ρ in
  exists qs, subst_ok target (ren_args lifted s) (ren_prefix lifted T) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros shape typed row premises target lifted. rewrite ren_args_as_sub_args.
  unfold ren_prefix at 1.
  apply (transport_flat_arguments Σ Ω target (fun i => var (lifted i))
    (renaming_preserves_at Σ) s T ps); try assumption.
  - intro IH. exact (IH Γ Δ F ρ shape typed).
  - intros t A IH. rewrite <- ren_tm_as_sub, <- ren_ty_as_sub.
    exact (IH Γ Δ F ρ shape typed).
Qed.

Lemma rename_signature_contraction_inputs Σ Ω Γ Δ F ρ d es m s ps :
  definitions_ok Σ -> Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  all_entries m [] [] None es ->
  subst_ok Ω s (sg_ctx es) = Some ps ->
  Forall (derivable Σ) (sg_ok Ω (Sg d es)) ->
  Forall (renaming_preserves_at Σ) (sg_ok Ω (Sg d es) ++ ps) ->
  let target := ren_prefix ρ F ++ Δ in
  let lifted := up_ren (length F) ρ in
  let P' := sub_sg (fun i => var (lifted i)) (Sg d es) in
  scoped_ctx (length Ω) (sg_ctx es) /\
  Forall (derivable Σ) (sg_ok target P') /\
  exists qs, subst_ok target (ren_args lifted s) (sg_ctx (entries P')) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros checked shape typed placed row actual IH target lifted P'.
  set (f := fun i => var (lifted i)).
  pose proof (placed_signature_context_action f d m [] [] None es placed) as contexts.
  pose proof (signature_entry_action_from_checked_entries f d m [] [] None es placed) as entries_action.
  apply Forall_app in IH as [signature_IH args_IH].
  split.
  - pose proof (checked_context_scope Σ checked _ (Forall_inv actual)) as context.
    change (scoped_ctx 0 (sg_ctx es ++ Ω)) in context.
    apply scoped_ctx_app in context as [context _]. now rewrite Nat.add_0_r in context.
  - split.
    + exact (rename_signature_ok Σ Ω Γ Δ F ρ d es shape typed contexts entries_action signature_IH).
    + assert (displayed : sg_ctx (entries P') = sub_ctx f (sg_ctx es))
       by exact (contexts [] es eq_refl).
      rewrite displayed.
      exact (rename_flat_arguments Σ Ω Γ Δ F ρ s (sg_ctx es) ps shape typed row args_IH).
Qed.

Local Lemma substitute_prefixed_local_premises Σ Ω Γ Δ T F f ps qs :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  Forall (local_premise_in (T ++ Ω)) ps -> Forall (substitution_preserves_at Σ) ps ->
  map (substitute_local_judgment
    (sub_ctx (up_sub (length F) f) T ++ sub_ctx f F ++ Δ)
    (up_sub (length T) (up_sub (length F) f))) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros shape typed local IH images.
  eapply (substitute_local_premises Σ (T ++ Ω) Γ Δ (T ++ F) f ps qs);
    [rewrite shape; apply app_assoc|exact typed|exact local|exact IH|].
  rewrite sub_ctx_app, <- app_assoc, length_app. rewrite <- images.
  apply map_ext. intros premise. apply SignaturePremiseRenaming.local_judgment_agree.
  intro i. symmetry. apply up_sub_nested.
Qed.

Theorem substitute_signature_ok Σ Ω Γ Δ F f d es :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  let lifted := up_sub (length F) f in
  signature_context_action lifted d es -> signature_entry_action lifted d es ->
  Forall (substitution_preserves_at Σ) (sg_ok Ω (Sg d es)) ->
  Forall (derivable Σ) (sg_ok (sub_ctx f F ++ Δ) (sub_sg lifted (Sg d es))).
Proof.
  intros shape typed lifted contexts entry_action premises. constructor.
  - assert (whole : sg_ctx es ++ Ω = (sg_ctx es ++ F) ++ Γ) by now rewrite shape, app_assoc.
    pose proof (Forall_inv premises Γ Δ (sg_ctx es ++ F) f whole typed) as formed.
    change (derivable Σ (j_ctx (sub_ctx f (sg_ctx es ++ F) ++ Δ))) in formed.
    rewrite sub_ctx_app, <- app_assoc in formed. fold lifted in formed.
    now rewrite <- (contexts [] es eq_refl) in formed.
  - apply (transport_signature_entry_premises Σ (substitution_preserves_at Σ) Ω
      (sub_ctx f F ++ Δ) lifted d es); try assumption.
    + intros T ps qs local IH images.
      exact (substitute_prefixed_local_premises Σ Ω Γ Δ T F f ps qs shape typed local IH images).
    + exact (Forall_inv_tail premises).
Qed.

Lemma substitute_flat_arguments Σ Ω Γ Δ F f s T ps :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  subst_ok Ω s T = Some ps -> Forall (substitution_preserves_at Σ) ps ->
  let target := sub_ctx f F ++ Δ in
  let lifted := up_sub (length F) f in
  exists qs, subst_ok target (sub_args lifted s) (sub_ctx lifted T) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros shape typed row premises target lifted.
  apply (transport_flat_arguments Σ Ω target lifted (substitution_preserves_at Σ) s T ps); try assumption.
  - intro IH. exact (IH Γ Δ F f shape typed).
  - intros t A IH. exact (IH Γ Δ F f shape typed).
Qed.

Lemma substitute_signature_contraction_inputs Σ Ω Γ Δ F f d es m s ps :
  definitions_ok Σ -> Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  all_entries m [] [] None es ->
  subst_ok Ω s (sg_ctx es) = Some ps ->
  Forall (derivable Σ) (sg_ok Ω (Sg d es)) ->
  Forall (substitution_preserves_at Σ) (sg_ok Ω (Sg d es) ++ ps) ->
  let target := sub_ctx f F ++ Δ in
  let lifted := up_sub (length F) f in
  let P' := sub_sg lifted (Sg d es) in
  scoped_ctx (length Ω) (sg_ctx es) /\
  Forall (derivable Σ) (sg_ok target P') /\
  exists qs, subst_ok target (sub_args lifted s) (sg_ctx (entries P')) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros checked shape typed placed row actual IH target lifted P'.
  pose proof (placed_signature_context_action lifted d m [] [] None es placed) as contexts.
  pose proof (signature_entry_action_from_checked_entries lifted d m [] [] None es placed) as entry_action.
  apply Forall_app in IH as [signature_IH args_IH].
  split.
  - pose proof (checked_context_scope Σ checked _ (Forall_inv actual)) as context.
    change (scoped_ctx 0 (sg_ctx es ++ Ω)) in context.
    apply scoped_ctx_app in context as [context _]. now rewrite Nat.add_0_r in context.
  - split.
    + exact (substitute_signature_ok Σ Ω Γ Δ F f d es shape typed contexts entry_action signature_IH).
    + assert (displayed : sg_ctx (entries P') = sub_ctx lifted (sg_ctx es))
        by exact (contexts [] es eq_refl).
      rewrite displayed.
      exact (substitute_flat_arguments Σ Ω Γ Δ F f s (sg_ctx es) ps shape typed row args_IH).
Qed.
