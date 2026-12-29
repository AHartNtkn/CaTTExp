(* The argument-list premises in a signature contraction are flattened by
   [subst_ok]. Rename the actual premises, retaining their binder widths. *)
From CaTTExp.Kernel Require Import Renaming Scope.
From CaTTExp.Facts Require Import RenamingInduction RuleWidths RenamingSyntax
  SignaturePlacedContextSubstitution SignatureInversePremises SignaturePremiseRenaming
  ScopeTraversal TypingScope.
From Stdlib Require Import Lia List PeanoNat.
Import ListNotations.

Lemma rename_flat_arguments Σ Ω Γ Δ F ρ s T ps :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  subst_ok Ω s T = Some ps -> Forall (renaming_preserves_at Σ) ps ->
  let target := ren_prefix ρ F ++ Δ in
  let lifted := up_ren (length F) ρ in
  exists qs, subst_ok target (ren_args lifted s) (ren_prefix lifted T) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros shape typed. revert T ps.
  induction s as [|t s IH]; intros [|A T] ps row premises; try discriminate.
  - injection row as <-. exists [j_ctx (ren_prefix ρ F ++ Δ)]; split; [reflexivity|].
    constructor; [exact (Forall_inv premises Γ Δ F ρ shape typed)|constructor].
  - cbn [subst_ok] in row.
    destruct (subst_ok Ω s T) as [tail|] eqn:checked; [|discriminate].
    injection row as <-.
    destruct (IH T tail checked (Forall_inv_tail premises)) as (image & args & typed_args).
    cbv zeta. rewrite ren_prefix_cons. cbn [ren_args map subst_ok]. unfold ren_args in args. rewrite args.
    eexists. split; [reflexivity|]. constructor; [|exact typed_args].
    pose proof (Forall_inv premises Γ Δ F ρ shape typed) as head.
    change (derivable Σ (j_tm (ren_prefix ρ F ++ Δ) (ren (up_ren (length F) ρ) t)
      (ren_ty (up_ren (length F) ρ) (A[^ s])))) in head.
    now rewrite ren_ty_args, (subst_ok_length _ _ _ _ checked) in head.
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
