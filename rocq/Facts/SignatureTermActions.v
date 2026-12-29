(* Ambient action on generator and lift typing, including their signature premises. *)
From Stdlib Require Import List PeanoNat.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import GeneratorRenaming LiftRenaming PlacesAmbientPlacement
  RenamingInduction RuleWidths ScopeTraversal SignatureInversePremises
  SignaturePlacedContextSubstitution SignatureSourceSubstitution SourceSubstitution
  SubstitutionInduction SubstitutionJudgment TypedSignaturePremises TypingScope.
Import ListNotations.

Theorem rename_generator_aligned (slices : aligned_slice_ambient_transport) Σ Ω P i A ps :
  rule_tm Σ Ω (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (gen P i) A).
Proof.
  destruct P as [d es]. intros row _ IH.
  apply (rename_generator_from_context_action Σ Ω d es i A ps row IH).
  - intros ρ checked. apply (placed_signature_context_action _ d
      (match d with First => FirstOnly | Last => LastOnly end) [] [] None).
    unfold first_or_last in checked. now inversion checked.
  - intro ρ. apply first_or_last_ambient_substitution. exact slices.
Qed.

Theorem rename_lift_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s i A ps :
  definitions_ok Σ -> rule_tm Σ Ω (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (lft P s i) A).
Proof.
  destruct P as [d es]. intros defined row premises IH.
  assert (placement : first_or_last (Sg d es)).
  { rewrite LiftRenaming.lift_row in row. destruct (i <? sg_mor (Sg d es)); [|discriminate].
    injection row as <- _.
    exact (derivable_side_holds Σ (s_signature (Sg d es)) (Forall_inv premises)). }
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placement. now inversion placement. }
  apply (rename_lift_from_checked_signature Σ Ω d es s i A ps); try assumption.
  - intros ρ prefix e tail ->.
    pose proof (SignatureSourceSubstitution.placed_suffix _ _ _ _ prefix _ entries_ok) as suffix.
    inversion suffix; subst. eapply placed_entry_parts_substitution; eassumption.
  - intros ρ. eapply (placed_signature_cut_atoms_substitution _ d). exact entries_ok.
  - intros ρ placed. now apply first_or_last_ambient_substitution.
Qed.

Theorem substitute_generator_aligned (slices : aligned_slice_ambient_transport) Σ Ω P i A ps :
  rule_tm Σ Ω (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (gen P i) A).
Proof.
  destruct P as [d es]. intros row premises IH Γ Δ F f shape typed.
  set (P := Sg d es) in *.
  cbn [rule_tm] in row. destruct (i <? sg_size P) eqn:bound; [|discriminate].
  injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  set (target := sub_ctx f F ++ Δ).
  set (lifted := up_sub (length F) f).
  pose proof (placed_signature_context_action lifted d _ [] [] None es entries_ok) as contexts.
  pose proof (signature_entry_action_from_checked_entries lifted d _ [] [] None es entries_ok) as entry_action.
  change (derivable Σ (j_tm target (gen (sub_sg lifted P) i)
    (sub_ty lifted (generator_result_type P i)))).
  rewrite generator_result_substitution.
  - eapply derive.
    + apply r_tm. unfold generator_result_type. cbn [rule_tm].
      rewrite !substituted_signature_entry_size, bound. reflexivity.
    + constructor.
      * eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor].
      * exact (substitute_signature_ok Σ Ω Γ Δ F f d es shape typed contexts entry_action (Forall_inv_tail IH)).
  - now apply Nat.ltb_lt.
  - exact (contexts [] es eq_refl).
Qed.

Theorem substitute_lift_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s i A ps :
  definitions_ok Σ -> rule_tm Σ Ω (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (lft P s i) A).
Proof.
  destruct P as [d es]. intros checked row premises IH Γ Δ F f shape typed.
  set (P := Sg d es) in *.
  assert (original : derivable Σ (j_tm Ω (lft P s i) A)).
  { eapply derive; [apply r_tm; exact row|exact premises]. }
  pose proof (checked_term_scope Σ checked Ω (lft P s i) A original) as [_ [[scope _] _]].
  rewrite LiftRenaming.lift_row in row.
  destruct (i <? sg_mor P) eqn:bound; [|discriminate].
  injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  apply Forall_cons_iff in premises as [_ premises].
  change (Forall (derivable Σ) (sg_ok Ω P ++ [j_args Ω s (sg_ctx es)])) in premises.
  apply Forall_app in premises as [formed args].
  apply Forall_cons_iff in IH as [_ IH].
  change (Forall (substitution_preserves_at Σ) (sg_ok Ω P ++ [j_args Ω s (sg_ctx es)])) in IH.
  apply Forall_app in IH as [signature_IH args_IH].
  pose proof (checked_context_scope Σ checked _ (Forall_inv formed)) as context.
  change (scoped_ctx 0 (sg_ctx es ++ Ω)) in context.
  apply scoped_ctx_app in context as [context _]. rewrite Nat.add_0_r in context.
  pose proof (arguments_length Σ Ω s (sg_ctx es) (Forall_inv args)) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size P) in width.
  set (target := sub_ctx f F ++ Δ).
  set (lifted := up_sub (length F) f).
  pose proof (placed_signature_context_action lifted d _ [] [] None es entries_ok) as contexts.
  pose proof (signature_entry_action_from_checked_entries lifted d _ [] [] None es entries_ok) as entries_action.
  pose proof (placed_signature_cut_atoms_substitution lifted d _ [] [] None es entries_ok) as atoms.
  change (derivable Σ (j_tm target (lft (sub_sg lifted P) (sub_args lifted s) i)
    (sub_ty lifted (lift_result_type P s i)))).
  pose proof (lift_result_substitution (length Ω) lifted d es s i placed scope context atoms width
    (Logic.proj1 (Nat.ltb_lt _ _) bound)) as result_image.
  fold P in result_image. rewrite result_image.
  eapply derive.
  - apply r_tm. rewrite LiftRenaming.lift_row.
    rewrite substituted_signature_mor_size, bound. reflexivity.
  - constructor.
    + eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor].
    + apply Forall_app. split.
      * exact (substitute_signature_ok Σ Ω Γ Δ F f d es shape typed contexts entries_action signature_IH).
      * constructor; [|constructor].
        pose proof (Forall_inv args_IH Γ Δ F f shape typed) as substituted_args.
        change (derivable Σ (j_args target (sub_args lifted s) (sub_ctx lifted (sg_ctx es)))) in substituted_args.
        now rewrite <- (contexts [] es eq_refl) in substituted_args.
Qed.
