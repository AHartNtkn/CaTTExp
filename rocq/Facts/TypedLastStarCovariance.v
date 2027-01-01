(* Actual typing of a Last star entry supplies its target covariance. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NamedScope LastCommaCovariance PartSourceArity Presupposition SignaturePrefixes
  SignatureProjectionTyping TypedRenaming.
Import ListNotations.

Local Lemma formed_context_skip Σ Γ T n :
  derivable Σ (j_ctx (T ++ Γ)) -> derivable Σ (j_ctx (skipn n T ++ Γ)).
Proof.
  intro formed. apply context_suffix with (Δ := firstn n T).
  now rewrite app_assoc, firstn_skipn.
Qed.

Local Lemma checked_pull_source_under_prefix Σ Γ E S N p q :
  derivable Σ (j_tm Γ (pull E S N p q) star) ->
  derivable Σ (j_tm ([maps [var 0] (wk 1 E); star] ++ Γ) (wk 2 S) star).
Proof.
  intro typed. destruct (generated_object_signature_premises _ _ _ _ _ typed) as [_ premises].
  pose proof (Forall_inv premises) as formed.
  pose proof (formed_context_skip _ _ _ 1 formed) as suffix.
  change (derivable Σ (j_ctx (maps [var 1] (wk 2 S) :: maps [var 0] (wk 1 E) :: star :: Γ))) in suffix.
  apply TypedRenaming.context_head in suffix.
  exact (Forall_inv (displayed_map_objects_typed _ _ (maps [var 1] (wk 2 S)) I suffix)).
Qed.

Local Lemma star_boundary_map_base bs A B :
  base_of (view (fst (star_boundary_types A B bs))) = base_of (view A).
Proof.
  revert bs A B. fix IH 1.
  intros [|a [|b bs]] A B; try reflexivity.
  cbn [star_boundary_types]. rewrite IH. unfold eq_fst. apply eqT_base.
Qed.

Theorem formed_star_entry_types_total_target Σ Γ es k F G r bs :
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es) ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total (snd (star_ends F G))) star).
Proof.
  intro formed.
  set (e := star_cell k F G r bs).
  pose proof (formed_context_skip _ _ _ (entry_size e - 1) formed) as first_context.
  fold e in first_context.
  rewrite <- (cut_context es e 1 ltac:(unfold e; cbn [mor_size]; lia)
    ltac:(unfold e; cbn [mor_size]; lia)) in first_context.
  change (derivable Σ (j_ctx (part_ty es (first_part e) 0 :: sg_ctx es ++ Γ))) in first_context.
  apply TypedRenaming.context_head in first_context.
  rewrite first_part_type in first_context.
  assert (first_type : part_ty es e 0 = fst (star_types F G bs)).
  { unfold e. cbn [part_ty]. now destruct (star_types F G bs), (star_ends F G). }
  rewrite first_type in first_context.
  unfold star_types in first_context.
  destruct (star_ends F G) as [W V].
  eapply displayed_map_target_typed; [|exact first_context].
  rewrite star_boundary_map_base, map_type_base by exact I.
  eexists. reflexivity.
Qed.

Local Lemma core_is_not_from_carrier es bz Z : ~ from_carrier [] [] bz es (core Z).
Proof.
  intro source. remember (core Z) as T eqn:same in source.
  destruct source; try discriminate same.
  all: pose proof (f_equal (fun t => match t with gen P _ => length (entries P) | _ => 0 end) same) as width;
    destruct flip; discriminate width.
Qed.

Theorem formed_last_star_entry_implies_covariant_target Σ Γ es bz k F G r bs :
  all_entries LastOnly [] [] bz es ->
  star_term es [] bz F -> star_term es [] bz G -> val_source F = val_source G ->
  from_carrier [] [] bz es (val_source F) ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es) ++ Γ)) ->
  cov es [] bz (val_total (snd (star_ends F G))).
Proof.
  intros earlier left right same local formed.
  pose proof (last_prefix_has_no_base _ _ _ _ _ earlier eq_refl) as no_base.
  pose proof (formed_star_entry_types_total_target _ _ _ _ _ _ _ _ formed) as typed.
  remember (snd (star_ends F G)) as w eqn:ordered in typed |- *.
  assert (term : star_term es [] bz w).
  { rewrite ordered. unfold star_ends. now destruct (star_sign F G). }
  assert (where_from : from_carrier [] [] bz es (val_source w)).
  { rewrite ordered. unfold star_ends. destruct (star_sign F G); cbn [snd]; [now rewrite <- same|exact local]. }
  clear ordered.
  inversion term as [vis hid b S t N H family|vis hid b N H family|vis hid b Z P m mode base place slice_core sliced]; subst.
  - destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [N_over E_over].
    apply covariance_of_pull.
    + change (cov ([carrier] ++ es) [] bz (wk (total entry_size [carrier]) (fam_total H))).
      now apply covariance_of_fixed_after_prefix.
    + change (cov ([canonical_first (fam_total H); carrier] ++ es) [] bz
        (wk (total entry_size [canonical_first (fam_total H); carrier]) S)).
      eapply (checked_covariance_of_from_carrier_after_prefix Σ
        ([maps [var 0] (wk 1 (fam_total H)); star] ++ sg_ctx es ++ Γ)
        [canonical_first (fam_total H); carrier] es bz S).
      * repeat constructor.
      * exact no_base.
      * exact where_from.
      * exact (checked_pull_source_under_prefix _ _ _ _ _ _ _ typed).
    + change (cov ([canonical_second S; canonical_first (fam_total H); carrier] ++ es) [] bz
        (wk (total entry_size [canonical_second S; canonical_first (fam_total H); carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
  - destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [_ E_over].
    apply cov_fixed, fixed_over. now rewrite app_nil_r.
  - exfalso. apply (core_is_not_from_carrier es bz Z).
    now rewrite <- (structure_source_is_core Z P slice_core).
Qed.
