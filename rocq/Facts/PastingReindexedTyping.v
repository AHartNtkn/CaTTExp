(* Structural preservation for variables, coherences and oriented symbols. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationFreeTyping PastingDuality PastingOrientedContractions
  PastingRecognizedReflexivityTyping PastingReflexivityReindexing PastingReindexedValues
  Presupposition RenamingSyntax RuleResultScope.
Import ListNotations.

Local Abbreviation reindexed_ctx sym := (map (orient_reindexed_ty sym)).
Local Abbreviation reindexed_args sym := (map (orient_reindexed_tm sym)).
Local Abbreviation selected := Orientation.reflexivity_reindex_plan.

Local Lemma reindexed_renaming sym head rho A :
  orientable_ty head A ->
  orient_reindexed_ty sym (ren_ty rho A) = ren_ty rho (orient_reindexed_ty sym A).
Proof. intros supported. rewrite !ren_ty_as_sub. exact (orient_reindexed_structural_type_substitution sym _ head A supported). Qed.

Local Lemma reindexed_instantiation sym head A s :
  orientable_ty head A ->
  orient_reindexed_ty sym (A[^s]) =
  (orient_reindexed_ty sym A)[^reindexed_args sym s].
Proof.
  intros supported. rewrite (orient_reindexed_structural_type_substitution sym _ head A supported).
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

Local Lemma reindexed_operation sym h s :
  orient_reindexed_tm sym (op h s) = op h (reindexed_args sym s).
Proof.
  unfold orient_reindexed_tm. cbn [orient_free_tm reindex_reflexivity_tm]. now rewrite map_map.
Qed.

Local Theorem orient_structural_derivation Σ Σ' sym head J :
  definitions_ok Σ -> definitions_ok Σ' ->
  (forall h Δ A, head h -> symbol Σ h = Some (Δ, A) ->
    symbol Σ' h = Some (reindexed_ctx sym Δ, orient_reindexed_ty sym A) /\
    Forall (orientable_ty head) Δ /\ orientable_ty head A) ->
  derivable Σ J -> orientation_judgment Σ' sym (orientable_tm head) (orientable_ty head) J.
Proof.
  intros checked checked_image symbols.
  apply (derivable_induction Σ (orientation_judgment Σ' sym (orientable_tm head) (orientable_ty head))).
  intros goal ps row derived IH.
  destruct row as [|Γ A|Γ|Γ Xs Z|Γ k g B t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps row| |];
    cbn [orientation_judgment] in *; try exact I.
  - intros _. eapply derive; [apply r_empty|constructor].
  - intros free. eapply derive; [apply r_ext|constructor; [|constructor]].
    exact (Forall_inv IH (Forall_inv_tail free) (Forall_inv free)).
  - intros free _. eapply derive; [apply r_star|constructor; [exact (Forall_inv IH free)|constructor]].
  - intros free_context free_type. inversion free_type as [|? ? free_inputs free_output|]; subst.
    rewrite reindexed_maps. eapply derive; [apply r_maps|].
    constructor; [exact (Forall_inv IH free_context)|].
    assert (objects : Forall (fun t => derivable Σ'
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
    assert (gap : derivable Σ' (j_side (s_gap k (orient_gap sym (declaration_arity B) g)
      (orient_reindexed_ty sym B)))).
    { eapply derive; [apply r_side, reindexed_gap; exact valid_gap|constructor]. }
    rewrite PastingReflexivityReindexing.reindexed_cell_type.
    destruct (orient_exchanges sym B); eapply derive; [apply r_cell|repeat (first [assumption|constructor])|apply r_cell|repeat (first [assumption|constructor])].
  - intros free _ _. eapply derive; [apply r_args_empty|constructor; [exact (Forall_inv IH free)|constructor]].
  - intros free_context free_args free_target.
    eapply derive; [apply r_args_ext|constructor; [|constructor; [|constructor]]].
    + exact (Forall_inv IH free_context (Forall_inv_tail free_args) (Forall_inv_tail free_target)).
    + change (derivable Σ' (j_tm (reindexed_ctx sym Γ) (orient_reindexed_tm sym t)
        (orient_reindexed_ty sym A)[^reindexed_args sym s])).
      rewrite <- (reindexed_instantiation sym head) by exact (Forall_inv free_target).
      exact (Forall_inv (Forall_inv_tail IH) free_context (Forall_inv free_args)).
  - intros free_context free_args free_target.
    eapply derive; [apply r_sub|constructor; [|constructor; [|constructor]]].
    + exact (Forall_inv IH free_target).
    + exact (Forall_inv (Forall_inv_tail IH) free_context free_args free_target).
  - intros free_context free_term.
    destruct free_term as [x|C B s free_closed supported_type free_args|h s permitted free_args].
    + apply rule_tm_iff in row. cbn [rule_tm] in row.
      destruct (nth_error Γ x) as [B|] eqn:lo; [|discriminate].
      injection row as <- <-.
      assert (free_B : orientable_ty head B).
      { eapply Forall_forall; [exact free_context|now apply nth_error_In in lo]. }
      unfold wk_ty at 1. rewrite (reindexed_renaming sym head) by exact free_B.
      apply term_derivation_iff. exists [j_ctx (reindexed_ctx sym Γ)]. split.
      * cbn [rule_tm orient_reindexed_tm orient_free_tm reindex_reflexivity_tm]. now rewrite nth_error_map, lo.
      * constructor; [exact (Forall_inv IH free_context)|constructor].
    + apply rule_tm_iff in row. cbn [rule_tm] in row. injection row as <- <-.
      pose proof (Forall_inv IH free_closed supported_type) as formed.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) free_context free_args free_closed) as args.
      pose proof (OperationFreeTyping.derived_side_condition Σ _ (Forall_inv (Forall_inv_tail derived))) as side.
      change (coherent C B) in side.
      pose proof (Logic.proj1 (Logic.proj2 (Logic.proj2 side))) as free_type.
      destruct (selected sym (map (orient_free_ty sym) C) (orient_free_ty sym B)) as [[H shape]|] eqn:plan.
      * exact (orient_recognized_reflexivity_typing Σ' sym Γ C B s H shape checked_image free_type plan formed args).
      * rewrite PastingReindexedValues.reindexed_coherence_form.
        unfold reindex_reflexivity_template. rewrite plan.
        rewrite (reindexed_instantiation sym head) by exact supported_type.
        apply term_derivation_iff. eexists. split; [reflexivity|].
        constructor; [exact formed|]. constructor; [|now constructor].
        eapply derive; [apply r_side|constructor].
        apply (orient_reindexed_coherent Σ sym C B checked); [exact (Forall_inv derived)|].
        exact side.
    + apply rule_tm_iff in row. cbn [rule_tm] in row.
      destruct (symbol Σ h) as [[Δ B]|] eqn:lookup; [|discriminate].
      injection row as <- <-.
      destruct (symbols h Δ B permitted lookup) as (image & supported_context & supported_type).
      rewrite reindexed_operation, (reindexed_instantiation sym head) by exact supported_type.
      apply term_derivation_iff. eexists. split.
      * cbn [rule_tm]. now rewrite image.
      * constructor; [|constructor]. exact (Forall_inv IH free_context free_args supported_context).
Qed.

Local Lemma orientable_context head Γ :
  Forall operation_free_ty Γ -> Forall (orientable_ty head) Γ.
Proof. apply Forall_impl. exact (fun A => operation_free_type_orientable head A). Qed.

Local Lemma orientable_arguments head s :
  Forall operation_free s -> Forall (orientable_tm head) s.
Proof. apply Forall_impl. exact (fun t => operation_free_orientable head t). Qed.

Theorem orient_reindexed_derivation Σ sym J :
  definitions_ok Σ -> derivable Σ J -> reindexed_judgment Σ sym J.
Proof.
  intros checked derived.
  pose proof (orient_structural_derivation Σ Σ sym (fun _ => False) J checked checked
    (fun h Δ A impossible => False_rect _ impossible) derived) as oriented.
  destruct J; cbn [reindexed_judgment orientation_judgment] in *;
    auto using orientable_context, orientable_arguments, operation_free_orientable, operation_free_type_orientable.
Qed.

Local Lemma oriented_opaque_symbol Σ sym h Δ A :
  Forall orientable_opaque Σ -> opaque_orientation_head h -> symbol Σ h = Some (Δ, A) ->
  symbol (orient_registry sym Σ) h = Some (reindexed_ctx sym Δ, orient_reindexed_ty sym A) /\
  Forall (orientable_ty opaque_orientation_head) Δ /\ orientable_ty opaque_orientation_head A.
Proof.
  intros supported opaque_head found.
  rewrite symbol_check_equation in found |- *.
  apply Nat.ltb_ge in opaque_head. rewrite opaque_head in found |- *.
  unfold orient_registry. rewrite nth_error_map.
  destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
  injection found as <- <-. split; [reflexivity|].
  apply nth_error_In in lookup.
  apply (Forall_forall orientable_opaque Σ) with (x := o) in supported; [|exact lookup].
  exact (conj (Logic.proj1 supported) (Logic.proj1 (Logic.proj2 supported))).
Qed.

Local Lemma orient_opaque_body_not_variable sym t : not_var t -> not_var (orient_reindexed_tm sym t).
Proof.
  destruct t; cbn [not_var orient_reindexed_tm orient_free_tm reindex_reflexivity_tm]; auto.
  unfold reindex_reflexivity_template. destruct (selected sym _ _) as [[H shape]|]; intros _.
  - now destruct (reflexivity_annotation H).
  - exact I.
Qed.

Theorem orient_opaque_registry Σ sym :
  definitions_ok Σ -> Forall orientable_opaque Σ -> definitions_ok (orient_registry sym Σ).
Proof.
  induction 1 as [|Σ D A t checked IH typed formed nonvariable]; intro supported; [constructor|].
  apply Forall_app in supported as [prefix last].
  pose proof (IH prefix) as checked_image.
  pose proof (fun J => orient_structural_derivation Σ (orient_registry sym Σ) sym opaque_orientation_head J
    checked checked_image (fun h Δ B => oriented_opaque_symbol Σ sym h Δ B prefix)) as orient.
  destruct (Forall_inv last) as (supported_context & supported_type & supported_term).
  unfold orient_registry. rewrite map_app. cbn [map orient_opaque arity result body].
  apply one_more; [exact checked_image| | |now apply orient_opaque_body_not_variable].
  - exact (orient _ typed supported_context supported_term).
  - exact (orient _ formed supported_context supported_type).
Qed.

Theorem orient_opaque_preservation sym : opaque_orientation_preservation sym.
Proof.
  split; [|split].
  - intros Σ checked supported.
    pose proof (orient_opaque_registry Σ sym checked supported) as checked_image.
    split; [exact checked_image|].
    intros J derived. exact (orient_structural_derivation Σ (orient_registry sym Σ) sym opaque_orientation_head J
      checked checked_image (fun h Δ A => oriented_opaque_symbol Σ sym h Δ A supported) derived).
  - intros f t. apply orient_reindexed_structural_term_substitution.
  - intros f A. apply orient_reindexed_structural_type_substitution.
Qed.
