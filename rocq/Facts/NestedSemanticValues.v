(* Recursive certificates for geometric coherence evaluation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Wellfounded.Inverse_Image.
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import NestedSemanticRowFacts.
From CaTTExp.Facts Require Import RepresentedValueRowFacts.
From CaTTExp.Facts Require Export NestedSemanticValueDefinitions.
From CaTTExp.Facts Require Import AssignedArgumentRows AssignmentSemanticDiagram CoherenceDomain CoherenceEvalRank CoherenceRankRenaming CoherenceValueRenaming
  ContractedSCEquivariance ContractedSemanticValues ImageAssociativity OpaqueConservativity TermFormation UnfoldingRules
  ContractionChecks ContractionValueExistence MapPreservingImageAssignment OperationFreeTyping PlanarMapSubstitution PlanarRenamingAssignment PlanarSemanticAction PlanarStructureCorollaSeeds
  PlanarStructureMaps Presupposition ResultTypeFormation SemanticTemplateTransport SemanticTemplateValues SubstitutionInduction SubstitutionJudgment
  RepresentedValueRowAgreement RepresentedValueRows SelectedTemplateEndpointRows SimultaneousWhiskValueImages TypedAssignedValues TypedCoherenceFullBoundary TypedOperationFreeValues TypedPlanarMapValues TypedSemanticCoherenceValue TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Local Lemma compact_coherence_endpoints_decrease Θ st A s ρ k g C l r :
  ct Θ st -> sub_ty (kappa st) A = ren_ty ρ (cell k g C l r) ->
  TypedAssignedValues.lower_term l (coh Θ A s) /\ TypedAssignedValues.lower_term r (coh Θ A s).
Proof.
  intros contracted renamed.
  destruct A as [|ins out|kind gap base left right]; try discriminate.
  change (cell kind gap (sub_ty (kappa st) base) (sub (kappa st) left) (sub (kappa st) right) =
    cell k g (ren_ty ρ C) (ren ρ l) (ren ρ r)) in renamed.
  injection renamed as _ _ _ left_name right_name.
  destruct (TypedAssignedValues.lower_coherence_endpoints Θ st kind gap base left right s contracted)
    as (lower_left & lower_right).
  rewrite left_name in lower_left. rewrite right_name in lower_right.
  unfold TypedAssignedValues.lower_term in *.
  rewrite (coherence_term_rank_renaming ρ l) in lower_left.
  rewrite (coherence_term_rank_renaming ρ r) in lower_right.
  now split.
Qed.

(* The compact template can record formation without choosing a registry. *)
Local Lemma operation_free_type_fixed_by_registry_unfolding Σ Δ B :
  Forall operation_free_ty Δ -> operation_free_ty B ->
  unfold_registry Σ (j_ty Δ B) = j_ty Δ B.
Proof.
  intros free_context free_type. unfold unfold_registry.
  generalize symbol_count. induction Σ as [|entry rest IH]; intro h; [reflexivity|].
  cbn [unfold_registry_from]. rewrite IH. cbn [unfold_judgment].
  now rewrite unfold_free_context, unfold_free_type.
Qed.

Local Lemma compact_type_in_empty_registry Σ Δ B :
  definitions_ok Σ -> pasting (tyat Δ) (seq 0 (length Δ)) ->
  derivable Σ (j_ty Δ B) -> operation_free_ty B -> derivable [] (j_ty Δ B).
Proof.
  intros checked pasted formed free.
  pose proof (Logic.proj1 (opaque_definitions_add_no_power Σ checked) _ formed) as unfolded.
  assert (free_context : Forall operation_free_ty Δ)
    by exact (TypedPlanarAssignment.pasting_context_operation_free Δ pasted).
  now rewrite operation_free_type_fixed_by_registry_unfolding in unfolded.
Qed.

Local Definition nested_full_readback Σ t :=
  forall Γ U (target : planar (tyat Γ) U) A z V rows,
    derivable Σ (j_tm Γ t A) -> operation_free t ->
    nested_semantic_value_at_rows Γ U target t z V rows ->
    exists raw (represented : represented_term_value Γ U target t A raw),
      represented_value_cut Γ U target t A raw represented V /\
      represented_value_rows Γ U target t A raw represented rows /\ Permutation z raw.

Local Lemma typed_nested_full_readback_induction Σ :
  definitions_ok Σ -> forall t, nested_full_readback Σ t.
Proof.
  intros checked. apply (well_founded_induction TypedAssignedValues.lower_term_wf).
  intros t IH Γ U target A z V rows typed free evaluated.
  destruct evaluated as [Γ U target c z V rows represented cut reads
    |Γ U target Θ B s st Δ C ρ T ambient z w v names F V rows contracted primitive_C free_C declared renamed
      (undo & inverse) complete domain lookup assignment extends_F transported actual arguments endpoints].
  - destruct (typed_variable_lookup Σ Γ c A typed) as [_ <-].
    exists z, represented. split; [exact cut|]. split; [exact reads|reflexivity].
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed)
      as (-> & _ & _ & substitution).
    inversion free as [|? ? ? free_context free_B free_s]; subst.
    assert (each : forall c, In c (rest st) -> exists raw,
      value_of (tyat Γ) (seq 0 (length Γ)) (at_ s c) raw /\ Permutation (v c) raw).
    { intros c known.
      pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known) as bound.
      assert (lower : TypedAssignedValues.lower_term (at_ s c) (coh Θ B s)).
      { apply TypedAssignedValues.lower_argument.
        now rewrite (substitution_length Σ Γ s Θ substitution). }
      assert (typed_arg : derivable Σ (j_tm Γ (at_ s c) (sub_ty (at_ s) (tyat Θ c)))).
      { destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
        unfold tyat. destruct (nth_error Θ c) as [D|] eqn:found.
        - exact (images c D found).
        - now apply nth_error_Some in bound. }
      destruct (arguments c known) as (argument & W & arg_rows & nested & compares_rows).
      pose proof (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_s bound) as free_arg.
      destruct (IH (at_ s c) lower Γ U target _ argument W arg_rows typed_arg free_arg nested)
        as (chain & arg_represented & _ & child_read & _).
      pose proof (represented_value_rows_trans Γ U target _ _ chain arg_represented arg_rows _
        child_read compares_rows) as arg_read.
      assert (top : Permutation chain (v c)).
      { eapply represented_argument_top_from_rows; [exact contracted|exact assignment|reflexivity|exact known|exact arg_read]. }
      exists chain. split; [now apply (represented_term_kernel_value _ _ _ _ _ _ arg_represented)|now symmetry]. }
    destruct (choose_on_names [] _ _ each) as (u & chosen).
    pose proof (semantic_template_transport_selects_source _ _ _ _ _ _ _ _ _
      _ F C z w transported) as selected_source.
    pose proof (selected_template_readback Δ T ambient C z declared selected_source) as source.
    assert (sparse : the_cell (now Θ st) (rest st) (sub_ty (kappa st) B) (map (rename_generator ρ) z)).
    { rewrite renamed.
      eapply the_cell_domain; [exact domain|].
      exact (the_cell_rename ρ undo (tyat Δ) (now Θ st) (seq 0 (length Δ)) C z inverse lookup complete source). }
    set (u_top := flat_map (image u) (map (rename_generator ρ) z)).
    assert (u_value : value_of (tyat Γ) (seq 0 (length Γ)) (coh Θ B s) u_top).
    { eapply value_coh; [exact contracted|exact sparse|].
      intros c known. pose proof (Logic.proj1 (chosen c known)) as value.
      unfold at_ in value. rewrite (nth_indep _ (var 0) (var (c - length s))).
      * exact value.
      * rewrite (substitution_length Σ Γ s Θ substitution).
        exact (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known). }
    assert (observed : Permutation w u_top).
    { assert (pasted : pasting (tyat Δ) (seq 0 (length Δ))) by (exists T; exact (conj ambient declared)).
      pose proof (planar_renaming_assignment _ _ _ _ ρ pasted (seq_NoDup _ _) lookup domain) as rename_map.
      pose proof (certified_assignment_compose _ _ _ _ _ _ _ _ _ _ pasted rename_map assignment) as composite.
      pose proof (semantic_template_transport_reads_assignment _ _ _ _ _ _ _ declared names (seq_NoDup _ _)
        _ _ F C z w composite extends_F transported) as reads.
      destruct (TypedSemanticCoherenceValue.selected_template_chain_is_formed _ _ _ _ source) as (ins & out & top).
      pose proof (image_compose_piece_chain _ _ _ _ _ _ ρ (coherence_object_images s) _ v ins out z pasted
        (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ rename_map))
        (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ assignment)) top) as composed.
      rewrite (planar_renaming_image_chain _ _ ρ ins out z top) in composed.
      etransitivity; [exact reads|].
      transitivity (flat_map (image v) (map (rename_generator ρ) z)); [now symmetry|].
      apply (image_chain_permutation (rest st)); [exact (contracted_cells_supported Θ st B _ sparse)|reflexivity|].
      intros c known. exact (Logic.proj2 (chosen c known)). }
    pose proof (derivable_registry_extension [] Σ _ primitive_C) as typed_C.
    eapply (typed_coherence_fixed_transport_readback Σ Γ Θ B s U target names st Δ C ρ T ambient z w v F
      transported V rows actual checked typed free_context free_B free_s contracted declared renamed
      typed_C free_C extends_F domain lookup assignment each).
    intros q q_value. transitivity u_top; [|now symmetry].
    exact (typed_operation_free_value_unique Σ Γ _ _ (tyat Γ) (seq 0 (length Γ)) q u_top
      checked typed free q_value u_value).
Qed.


Theorem typed_nested_semantic_full_readout Σ Γ U target t A z V rows :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) -> operation_free t ->
  nested_semantic_value_at_rows Γ U target t z V rows ->
  exists raw (represented : represented_term_value Γ U target t A raw),
    represented_value_cut Γ U target t A raw represented V /\
    represented_value_rows Γ U target t A raw represented rows /\ Permutation z raw.
Proof.
  intros checked.
  exact (typed_nested_full_readback_induction Σ checked t Γ U target A z V rows).
Qed.

Local Definition nested_readback Σ t :=
  forall Γ U (target : planar (tyat Γ) U) A z,
    derivable Σ (j_tm Γ t A) -> operation_free t -> nested_semantic_value Γ U target t z ->
    exists raw, value_of (tyat Γ) (seq 0 (length Γ)) t raw /\ Permutation z raw.

Theorem typed_nested_semantic_readback Σ :
  definitions_ok Σ -> forall t, nested_readback Σ t.
Proof.
  intros checked t Γ U target A z typed free (V & rows & evaluated).
  destruct (typed_nested_semantic_full_readout Σ Γ U target t A z V rows checked typed free evaluated)
    as (raw & represented & _ & _ & top).
  exists raw. split; [exact (represented_term_kernel_value _ _ _ _ _ _ represented)|exact top].
Qed.

Local Lemma typed_nested_rows_agree Σ Γ T ambient
    (names : Permutation (tree_vars T) (seq 0 (length Γ))) t A z V rows raw
    (represented : represented_term_value Γ T ambient t A raw) expected :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) -> operation_free t -> operation_free_ty A ->
  nested_semantic_value_at_rows Γ T ambient t z V rows ->
  represented_value_rows Γ T ambient t A raw represented expected ->
  forall i side, Permutation (rows i side) (expected i side).
Proof.
  intros checked typed free free_type evaluated read.
  destruct (typed_nested_semantic_full_readout Σ Γ T ambient t A z V rows checked typed free evaluated)
    as (child_raw & child & _ & child_reads & _).
  exact (typed_represented_value_rows_agree Γ T ambient Σ names checked t A child_raw raw child
    represented rows expected typed free free_type child_reads read).
Qed.

Local Definition has_nested_semantic_value Σ t :=
  forall Γ U (target : planar (tyat Γ) U) A,
  Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  forall raw, value_of (tyat Γ) (seq 0 (length Γ)) t raw ->
  exists z, nested_semantic_value Γ U target t z /\ Permutation z raw.

Theorem typed_nested_semantic_value Σ :
  definitions_ok Σ -> forall t, has_nested_semantic_value Σ t.
Proof.
  intros checked. apply (well_founded_induction TypedAssignedValues.lower_term_wf).
  intros t IH Γ U target A names typed free raw raw_value.
  destruct free as [c|Θ B s free_context free_type free_args].
  - destruct (typed_variable_lookup Σ Γ c A typed) as [_ <-].
    assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists U.
    assert (free_A : operation_free_ty (tyat Γ c)).
    { eapply ContractedSemanticValues.operation_free_typed_type; [|exact typed|constructor].
      now apply TypedPlanarAssignment.pasting_context_operation_free. }
    destruct (typed_operation_free_represented_value Γ U target Σ (var c) (tyat Γ c) checked names typed
      (free_var c) free_A) as (z & represented).
    destruct (represented_value_cut_exists Γ U target _ _ _ represented) as (V & cut).
    destruct (represented_value_rows_exists Γ U target _ _ _ represented) as (rows & reads).
    exists z. split.
    { exists V, rows. exact (nested_semantic_variable Γ U target c z V rows represented cut reads). }
    eapply typed_operation_free_value_unique; [exact checked|exact typed|constructor| |exact raw_value].
    exact (represented_term_kernel_value Γ U target (var c) (tyat Γ c) z represented).
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed)
      as (-> & _ & _ & substitution).
    destruct (typed_coherence_maps_selected_template_with_arguments Σ Γ Θ B s U target names
      checked typed free_context free_type free_args)
      as (st & Δ & C & ρ & T & ambient & z & w & w' & F & v &
        contracted & declared & renamed & _ & transported & assigned & readback &
        typed_C & free_C & extends_F & domain & lookup & assignment & arguments & inverse).
    destruct (transported_template_result_rows_exists Δ Γ T U ambient target names _ F C z w transported)
      as (V & rows & actual).
    exists w. split.
    + exists V, rows.
      eapply (nested_semantic_coherence Γ U target Θ B s st Δ C ρ T ambient z w v names F V rows);
        try eassumption.
      * apply (compact_type_in_empty_registry Σ Δ C checked); [now exists T|exact typed_C|exact free_C].
      * exact (ContractedSCEquivariance.typed_free_cell_complete Σ Δ C typed_C free_C).
      * intros c known.
        pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known) as bound.
        assert (lower : TypedAssignedValues.lower_term (at_ s c) (coh Θ B s)).
        { apply TypedAssignedValues.lower_argument.
          now rewrite (substitution_length Σ Γ s Θ substitution). }
        assert (typed_arg : derivable Σ (j_tm Γ (at_ s c) (sub_ty (at_ s) (tyat Θ c)))).
        { destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
          unfold tyat. destruct (nth_error Θ c) as [D|] eqn:found.
          - exact (images c D found).
          - now apply nth_error_Some in bound. }
        pose proof (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound) as free_arg.
        assert (free_arg_type : operation_free_ty (sub_ty (at_ s) (tyat Θ c))).
        { eapply ContractedSemanticValues.operation_free_typed_type; [|exact typed_arg|exact free_arg].
          apply TypedPlanarAssignment.pasting_context_operation_free. now exists U. }
        destruct (typed_operation_free_represented_value Γ U target Σ _ _ checked names typed_arg free_arg free_arg_type)
          as (raw_arg & represented).
        destruct (IH (at_ s c) lower Γ U target _ names typed_arg free_arg _
          (represented_term_kernel_value _ _ _ _ _ _ represented)) as (argument & (W & arg_rows & nested) & _).
        exists argument, W, arg_rows. split; [exact nested|].
        eapply (typed_nested_rows_agree Σ Γ U target names _ _ argument W arg_rows raw_arg represented);
          try eassumption.
        eapply (represented_argument_reads_diagram Σ Γ Θ s st U target names checked substitution
          free_context free_args contracted v assignment).
        -- intros i inside. apply assigned_value_is_value, arguments, inside.
        -- exact known.
      * intros k g D l r shape left_rows right_rows selected_rows.
        destruct (selected_transport_endpoints_represented Δ (tyat Γ) T U ambient target
          (seq 0 (length Γ)) names (seq_NoDup _ _) _ F C z w transported l r D left_rows right_rows
          declared selected_rows) as ((a & represented_a & rows_a) & (b & represented_b & rows_b)).
        subst C.
        destruct (compact_coherence_endpoints_decrease Θ st B s ρ k g D l r contracted renamed)
          as (lower_left & lower_right).
        destruct (typed_cell_endpoints Σ Δ k g D l r typed_C) as (typed_l & typed_r).
        inversion free_C as [| |? ? ? ? ? free_D free_l free_r]; subst.
        destruct (IH l lower_left Δ T ambient D declared typed_l free_l a
          (represented_term_kernel_value _ _ _ _ _ _ represented_a)) as (left & (left_cut & left_out & left_value) & _).
        destruct (IH r lower_right Δ T ambient D declared typed_r free_r b
          (represented_term_kernel_value _ _ _ _ _ _ represented_b)) as (right & (right_cut & right_out & right_value) & _).
        split.
        -- exists left, left_cut, left_out. split; [exact left_value|].
           exact (typed_nested_rows_agree Σ Δ T ambient declared l D left left_cut left_out a represented_a
             left_rows checked typed_l free_l free_D left_value rows_a).
        -- exists right, right_cut, right_out. split; [exact right_value|].
           exact (typed_nested_rows_agree Σ Δ T ambient declared r D right right_cut right_out b represented_b
             right_rows checked typed_r free_r free_D right_value rows_b).
    + eapply Permutation_trans; [exact readback|].
      eapply typed_operation_free_value_unique; [exact checked|exact typed|now constructor| |exact raw_value].
      now apply assigned_value_is_value.
Qed.

Corollary typed_term_has_nested_semantic_value Σ Γ U (target : planar (tyat Γ) U) t A :
  definitions_ok Σ ->
  Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, nested_semantic_value Γ U target t z.
Proof.
  intros checked names typed free.
  assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists U.
  destruct (typed_operation_free_assigned_value Σ Γ t A checked pasted typed free) as (raw & assigned & _).
  destruct (typed_nested_semantic_value Σ checked t Γ U target A names typed free raw
    (assigned_value_is_value _ _ _ _ assigned)) as (z & value & _).
  now exists z.
Qed.

Corollary typed_nested_semantic_value_unique Σ Γ U target t A x y :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) -> operation_free t ->
  nested_semantic_value Γ U target t x -> nested_semantic_value Γ U target t y -> Permutation x y.
Proof.
  intros checked typed free first second.
  destruct (typed_nested_semantic_readback Σ checked t Γ U target A x typed free first) as (xr & vx & px).
  destruct (typed_nested_semantic_readback Σ checked t Γ U target A y typed free second) as (yr & vy & py).
  transitivity xr; [exact px|]. transitivity yr; [|now symmetry].
  exact (typed_operation_free_value_unique Σ Γ t A _ _ xr yr checked typed free vx vy).
Qed.

Theorem typed_contraction_has_full_nested_value Σ Θ st t A :
  definitions_ok Σ -> Forall operation_free_ty Θ -> ct Θ st ->
  derivable Σ (j_tm Θ t A) -> operation_free t ->
  exists Γ u B rho T (ambient : planar (tyat Γ) T) z V rows raw
    (represented : represented_term_value Γ T ambient u B raw),
    Permutation (tree_vars T) (seq 0 (length Γ)) /\
    Permutation (map rho (seq 0 (length Γ))) (rest st) /\
    (forall i, i < length Γ -> now Θ st (rho i) = ren_ty rho (tyat Γ i)) /\
    sub (kappa st) t = ren rho u /\
    sub_ty (kappa st) A = ren_ty rho B /\
    derivable Σ (j_tm Γ u B) /\
    nested_semantic_value_at_rows Γ T ambient u z V rows /\
    represented_value_cut Γ T ambient u B raw represented V /\
    represented_value_rows Γ T ambient u B raw represented rows /\ Permutation z raw.
Proof.
  intros checked free_context contracted typed free.
  destruct (typed_contraction_has_represented_value Σ Θ st t A checked free_context contracted typed free)
    as (Γ & u & B & rho & T & ambient & chain & declared & domain & lookup & image & type_image & typing & value).
  assert (free_u : operation_free u).
  { apply (OperationFreeTyping.operation_free_renaming_reflect rho).
    rewrite <- image.
    exact (ContractionValueExistence.operation_free_contraction_image Θ st t free_context contracted free). }
  destruct (typed_nested_semantic_value Σ checked u Γ T ambient B declared typing free_u chain
    (represented_term_kernel_value Γ T ambient u B chain value)) as (z & (V & rows & evaluated) & _).
  destruct (typed_nested_semantic_full_readout Σ Γ T ambient u B z V rows checked typing free_u evaluated)
    as (raw & represented & matches & read & top).
  exists Γ, u, B, rho, T, ambient, z, V, rows, raw, represented. repeat split; assumption.
Qed.

Theorem typed_nested_semantic_rows_unique Σ Γ U target t A z z' V V' rows rows' :
  definitions_ok Σ -> Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  nested_semantic_value_at_rows Γ U target t z V rows ->
  nested_semantic_value_at_rows Γ U target t z' V' rows' ->
  Permutation z z' /\ forall i side, Permutation (rows i side) (rows' i side).
Proof.
  intros checked names typed free left right.
  destruct (typed_nested_semantic_full_readout Σ Γ U target t A z V rows checked typed free left)
    as (raw & represented & _ & read & top).
  destruct (typed_nested_semantic_full_readout Σ Γ U target t A z' V' rows' checked typed free right)
    as (raw' & represented' & _ & read' & top').
  split.
  - transitivity raw; [exact top|]. transitivity raw'; [|now symmetry].
    eapply typed_operation_free_value_unique; [exact checked|exact typed|exact free| |];
      [exact (represented_term_kernel_value _ _ _ _ _ _ represented)|
       exact (represented_term_kernel_value _ _ _ _ _ _ represented')].
  - assert (free_type : operation_free_ty A).
    { eapply ContractedSemanticValues.operation_free_typed_type; [|exact typed|exact free].
      apply TypedPlanarAssignment.pasting_context_operation_free. now exists U. }
    exact (typed_represented_value_rows_agree Γ U target Σ names checked t A raw raw' represented represented'
      rows rows' typed free free_type read read').
Qed.
