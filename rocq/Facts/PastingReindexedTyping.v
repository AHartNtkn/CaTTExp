(* Structural preservation for the operation-free kernel judgments. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationFreeTyping PastingDuality PastingOrientedContractions
  PastingRecognizedReflexivityTyping PastingReflexivityReindexing PastingReindexedValues
  Presupposition RenamingSyntax.
Import ListNotations.

Local Abbreviation reindexed_ctx sym := (map (orient_reindexed_ty sym)).
Local Abbreviation reindexed_args sym := (map (orient_reindexed_tm sym)).
Local Abbreviation selected := PastingReflexivityReindexing.reflexivity_reindex_plan.

Local Lemma reindexed_renaming sym rho A :
  operation_free_ty A ->
  orient_reindexed_ty sym (ren_ty rho A) = ren_ty rho (orient_reindexed_ty sym A).
Proof. intros free. rewrite !ren_ty_as_sub. now apply orient_reindexed_type_substitution. Qed.

Local Lemma reindexed_instantiation sym A s :
  operation_free_ty A ->
  orient_reindexed_ty sym (A[^s]) =
  (orient_reindexed_ty sym A)[^reindexed_args sym s].
Proof.
  intros free. rewrite orient_reindexed_type_substitution by exact free.
  apply sub_ty_ext. intro i. unfold at_. rewrite length_map.
  change (orient_reindexed_tm sym (nth i s (var (i - length s))) =
    nth i (reindexed_args sym s) (orient_reindexed_tm sym (var (i - length s)))).
  symmetry. apply map_nth.
Qed.

Local Lemma reindexed_maps sym xs y :
  orient_reindexed_ty sym (maps xs y) =
  maps (orient_inputs sym (reindexed_args sym xs)) (orient_reindexed_tm sym y).
Proof.
  unfold orient_reindexed_ty, orient_reindexed_tm.
  cbn [orient_free_ty reindex_reflexivity_ty].
  now rewrite PastingOrientedContractions.orient_inputs_map, map_map.
Qed.

Local Lemma reindexed_arity sym B :
  declaration_arity (orient_reindexed_ty sym B) = declaration_arity B.
Proof.
  induction B as [|Xs Z|k g B IH t u]; [reflexivity| |].
  - rewrite reindexed_maps. unfold declaration_arity. cbn [view inputs base_of].
    destruct sym; cbn [orient_inputs]; now rewrite ?length_rev, length_map.
  - rewrite PastingReflexivityReindexing.reindexed_cell_type, !PastingDuality.declaration_arity_cell.
    exact IH.
Qed.

Local Lemma reindexed_directed sym B :
  directed (orient_reindexed_ty sym B) <-> directed B.
Proof.
  induction B as [|Xs Z|k g B IH t u]; [reflexivity|now rewrite reindexed_maps|].
  rewrite PastingReflexivityReindexing.reindexed_cell_type. cbn [directed]. now rewrite IH.
Qed.

Local Lemma reindexed_gap sym k g B :
  side_holds (s_gap k g B) ->
  side_holds (s_gap k (orient_gap sym (declaration_arity B) g) (orient_reindexed_ty sym B)).
Proof.
  cbn [side_holds]. rewrite reindexed_directed.
  intros [directed_B gap_B]. split; [exact directed_B|].
  destruct B as [|Xs Z|q h B t u].
  - destruct gap_B as [-> ->]. now destruct sym.
  - rewrite reindexed_maps.
    change (orient_gap sym (length Xs) g <= length (orient_inputs sym (reindexed_args sym Xs))).
    destruct sym; cbn [orient_gap orient_inputs]; rewrite ?length_rev, length_map; lia.
  - rewrite PastingReflexivityReindexing.reindexed_cell_type, PastingDuality.declaration_arity_cell.
    now rewrite gap_B.
Qed.

Local Lemma reindexed_coh_without_plan sym C A s :
  selected sym (map (orient_free_ty sym) C) (orient_free_ty sym A) = None ->
  orient_reindexed_tm sym (coh C A s) =
  coh (reindexed_ctx sym C) (orient_reindexed_ty sym A) (reindexed_args sym s).
Proof.
  intros no_plan. unfold orient_reindexed_tm at 1.
  cbn [orient_free_tm reindex_reflexivity_tm]. unfold reindex_reflexivity_template.
  now rewrite no_plan, !map_map.
Qed.

Definition reindexed_judgment Σ sym J : Prop :=
  match J with
  | j_ctx Γ => Forall operation_free_ty Γ ->
      derivable Σ (j_ctx (reindexed_ctx sym Γ))
  | j_ty Γ A => Forall operation_free_ty Γ -> operation_free_ty A ->
      derivable Σ (j_ty (reindexed_ctx sym Γ) (orient_reindexed_ty sym A))
  | j_tm Γ t A => Forall operation_free_ty Γ -> operation_free t ->
      derivable Σ (j_tm (reindexed_ctx sym Γ) (orient_reindexed_tm sym t) (orient_reindexed_ty sym A))
  | j_args Γ s Δ => Forall operation_free_ty Γ -> Forall operation_free s -> Forall operation_free_ty Δ ->
      derivable Σ (j_args (reindexed_ctx sym Γ) (reindexed_args sym s) (reindexed_ctx sym Δ))
  | j_sub Γ s Δ => Forall operation_free_ty Γ -> Forall operation_free s -> Forall operation_free_ty Δ ->
      derivable Σ (j_sub (reindexed_ctx sym Γ) (reindexed_args sym s) (reindexed_ctx sym Δ))
  | _ => True
  end.

Theorem orient_reindexed_derivation Σ sym J :
  definitions_ok Σ -> derivable Σ J -> reindexed_judgment Σ sym J.
Proof.
  intros checked.
  apply (derivable_induction Σ (reindexed_judgment Σ sym)).
  intros goal ps row derived IH.
  destruct row as [|Γ A|Γ|Γ Xs Z|Γ k g B t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps row| |];
    cbn [reindexed_judgment] in *; try exact I.
  - intros _. eapply derive; [apply r_empty|constructor].
  - intros free. eapply derive; [apply r_ext|constructor; [|constructor]].
    exact (Forall_inv IH (Forall_inv_tail free) (Forall_inv free)).
  - intros free _. eapply derive; [apply r_star|constructor; [exact (Forall_inv IH free)|constructor]].
  - intros free_context free_type. inversion free_type as [|? ? free_inputs free_output|]; subst.
    rewrite reindexed_maps. eapply derive; [apply r_maps|].
    constructor; [exact (Forall_inv IH free_context)|].
    assert (objects : Forall (fun t => derivable Σ
      (j_tm (reindexed_ctx sym Γ) (orient_reindexed_tm sym t) star)) (Z :: Xs)).
    { pose proof (Forall_inv_tail IH) as hypotheses.
      rewrite Forall_map, Forall_forall in hypotheses.
      apply Forall_forall. intros t inside.
      apply (hypotheses t inside free_context).
      exact (Logic.proj1 (Forall_forall _ _) (Forall_cons Z free_output free_inputs) t inside). }
    rewrite Forall_map, Forall_cons_iff.
    split; [exact (Forall_inv objects)|].
    apply PastingReflexivityReindexing.orient_inputs_forall, Forall_map.
    exact (Forall_inv_tail objects).
  - intros free_context free_type.
    inversion free_type as [| |? ? ? ? ? free_base free_left free_right]; subst.
    pose proof (Forall_inv IH free_context free_base) as base.
    pose proof (Forall_inv (Forall_inv_tail IH) free_context free_left) as left.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) free_context free_right) as right.
    pose proof (OperationFreeTyping.derived_side_condition Σ _
      (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail derived))))) as valid_gap.
    assert (gap : derivable Σ (j_side (s_gap k (orient_gap sym (declaration_arity B) g)
      (orient_reindexed_ty sym B)))).
    { eapply derive; [apply r_side, reindexed_gap; exact valid_gap|constructor]. }
    rewrite PastingReflexivityReindexing.reindexed_cell_type.
    destruct (orient_exchanges sym B); eapply derive; [apply r_cell|repeat (first [assumption|constructor])|apply r_cell|repeat (first [assumption|constructor])].
  - intros free _ _. eapply derive; [apply r_args_empty|constructor; [exact (Forall_inv IH free)|constructor]].
  - intros free_context free_args free_target.
    eapply derive; [apply r_args_ext|constructor; [|constructor; [|constructor]]].
    + exact (Forall_inv IH free_context (Forall_inv_tail free_args) (Forall_inv_tail free_target)).
    + change (derivable Σ (j_tm (reindexed_ctx sym Γ) (orient_reindexed_tm sym t)
        (orient_reindexed_ty sym A)[^reindexed_args sym s])).
      rewrite <- reindexed_instantiation by exact (Forall_inv free_target).
      exact (Forall_inv (Forall_inv_tail IH) free_context (Forall_inv free_args)).
  - intros free_context free_args free_target.
    eapply derive; [apply r_sub|constructor; [|constructor; [|constructor]]].
    + exact (Forall_inv IH free_target).
    + exact (Forall_inv (Forall_inv_tail IH) free_context free_args free_target).
  - intros free_context free_term.
    destruct free_term as [x|C B s free_closed free_type free_args].
    + apply rule_tm_iff in row. cbn [rule_tm] in row.
      destruct (nth_error Γ x) as [B|] eqn:lo; [|discriminate].
      injection row as <- <-.
      assert (free_B : operation_free_ty B).
      { eapply Forall_forall; [exact free_context|now apply nth_error_In in lo]. }
      unfold wk_ty at 1. rewrite reindexed_renaming by exact free_B.
      apply term_derivation_iff. exists [j_ctx (reindexed_ctx sym Γ)]. split.
      * cbn [rule_tm orient_reindexed_tm orient_free_tm reindex_reflexivity_tm]. now rewrite nth_error_map, lo.
      * constructor; [exact (Forall_inv IH free_context)|constructor].
    + apply rule_tm_iff in row. cbn [rule_tm] in row. injection row as <- <-.
      pose proof (Forall_inv IH free_closed free_type) as formed.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) free_context free_args free_closed) as args.
      destruct (selected sym (map (orient_free_ty sym) C) (orient_free_ty sym B)) as [[H shape]|] eqn:plan.
      * exact (orient_recognized_reflexivity_typing Σ sym Γ C B s H shape checked free_type plan formed args).
      * rewrite reindexed_coh_without_plan by exact plan.
        rewrite reindexed_instantiation by exact free_type.
        apply term_derivation_iff. eexists. split; [reflexivity|].
        constructor; [exact formed|]. constructor; [|now constructor].
        eapply derive; [apply r_side|constructor].
        apply (orient_reindexed_coherent Σ sym C B checked); [exact (Forall_inv derived)|].
        exact (OperationFreeTyping.derived_side_condition Σ _ (Forall_inv (Forall_inv_tail derived))).
Qed.
