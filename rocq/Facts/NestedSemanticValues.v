(* Recursive certificates for geometric coherence evaluation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Wellfounded.Inverse_Image.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedArgumentRows AssignmentSemanticDiagram CoherenceDomain CoherenceEvalRank CoherenceRankRenaming CoherenceValueRenaming
  ContractedSCEquivariance ContractedSemanticValues ImageAssociativity
  ContractionChecks MapPreservingImageAssignment PlanarMapSubstitution PlanarRenamingAssignment PlanarSemanticAction PlanarStructureCorollaSeeds
  PlanarStructureMaps Presupposition ResultTypeFormation SemanticTemplateTransport SemanticTemplateValues SubstitutionInduction SubstitutionJudgment
  RepresentedValueRows SelectedTemplateEndpointRows SimultaneousWhiskValueImages TypedAssignedValues TypedOperationFreeValues TypedPlanarMapValues TypedSemanticCoherenceValue TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Inductive nested_semantic_value : forall Γ U, planar (tyat Γ) U -> tm -> list gcell -> Prop :=
| nested_semantic_variable Γ U target c A z :
    represented_term_value Γ U target (var c) A z ->
    nested_semantic_value Γ U target (var c) z
| nested_semantic_coherence Γ U target Θ A s st Δ B ρ T ambient z w v
    (names : Permutation (tree_vars U) (seq 0 (length Γ)))
    (F : planar_structure_map (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)) (fun i => coherence_object_images s (ρ i))) :
    ct Θ st ->
    Permutation (tree_vars T) (seq 0 (length Δ)) ->
    sub_ty (kappa st) A = ren_ty ρ B ->
    (exists undo, forall i, undo (ρ i) = i) ->
    cell_value_args_complete B ->
    Permutation (map ρ (seq 0 (length Δ))) (rest st) ->
    (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) ->
    planar_assignment (now Θ st) (tyat Γ) (rest st) (seq 0 (length Γ)) (coherence_object_images s) v ->
    extends_planar_diagram (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _))
      (fun i => coherence_object_images s (ρ i))
      (assignment_diagram_rows (tyat Δ) (fun i => coherence_object_images s (ρ i))
        (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ))) F ->
    forall (transported : semantic_template_transport Δ (tyat Γ) T U ambient target (seq 0 (length Γ))
      names (seq_NoDup _ _) (fun i => coherence_object_images s (ρ i)) F B z w),
    (forall c, In c (rest st) ->
      exists argument raw (represented : represented_term_value Γ U target (at_ s c)
        (sub_ty (at_ s) (tyat Θ c)) raw),
      nested_semantic_value Γ U target (at_ s c) argument /\ Permutation argument raw /\
      represented_value_rows Γ U target _ _ raw represented
        (assignment_diagram_rows (now Θ st) (coherence_object_images s) v c)) ->
    (forall k g C l r, B = cell k g C l r ->
      forall left right,
      selected_transport_endpoints Δ (tyat Γ) T U ambient target (seq 0 (length Γ)) names (seq_NoDup _ _)
        (fun i => coherence_object_images s (ρ i)) F B z w transported l r C left right ->
      (exists a raw (represented : represented_term_value Δ T ambient l C raw),
        nested_semantic_value Δ T ambient l a /\ Permutation a raw /\
        represented_value_rows Δ T ambient l C raw represented left) /\
      (exists b raw (represented : represented_term_value Δ T ambient r C raw),
        nested_semantic_value Δ T ambient r b /\ Permutation b raw /\
        represented_value_rows Δ T ambient r C raw represented right)) ->
    nested_semantic_value Γ U target (coh Θ A s) w.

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
  - assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists U.
    assert (free_A : operation_free_ty A).
    { eapply ContractedSemanticValues.operation_free_typed_type; [|exact typed|constructor].
      now apply TypedPlanarAssignment.pasting_context_operation_free. }
    destruct (typed_operation_free_represented_value Γ U target Σ (var c) A checked names typed
      (free_var c) free_A) as (z & represented).
    exists z. split; [exact (nested_semantic_variable Γ U target c A z represented)|].
    eapply typed_operation_free_value_unique; [exact checked|exact typed|constructor| |exact raw_value].
    exact (represented_term_kernel_value Γ U target (var c) A z represented).
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed)
      as (-> & _ & _ & substitution).
    destruct (typed_coherence_maps_selected_template_with_arguments Σ Γ Θ B s U target names
      checked typed free_context free_type free_args)
      as (st & Δ & C & ρ & T & ambient & z & w & w' & F & v &
        contracted & declared & renamed & _ & transported & assigned & readback &
        typed_C & free_C & extends_F & domain & lookup & assignment & arguments & inverse).
    exists w. split.
    + eapply (nested_semantic_coherence Γ U target Θ B s st Δ C ρ T ambient z w v names F);
        try eassumption.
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
          (represented_term_kernel_value _ _ _ _ _ _ represented)) as (argument & nested & same).
        exists argument, raw_arg, represented. split; [exact nested|]. split; [exact same|].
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
        inversion free_C as [| |? ? ? ? ? _ free_l free_r]; subst.
        destruct (IH l lower_left Δ T ambient D declared typed_l free_l a
          (represented_term_kernel_value _ _ _ _ _ _ represented_a)) as (left & left_value & left_read).
        destruct (IH r lower_right Δ T ambient D declared typed_r free_r b
          (represented_term_kernel_value _ _ _ _ _ _ represented_b)) as (right & right_value & right_read).
        split; [exists left, a, represented_a|exists right, b, represented_b]; now split.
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

Local Definition nested_readback Σ t :=
  forall Γ U (target : planar (tyat Γ) U) A z,
    derivable Σ (j_tm Γ t A) -> nested_semantic_value Γ U target t z ->
    exists raw, value_of (tyat Γ) (seq 0 (length Γ)) t raw /\ Permutation z raw.

Theorem typed_nested_semantic_readback Σ :
  forall t, nested_readback Σ t.
Proof.
  apply (well_founded_induction TypedAssignedValues.lower_term_wf).
  intros t IH Γ U target A z typed evaluated.
  destruct evaluated as [Γ U target c B z represented
    |Γ U target Θ B s st Δ C ρ T ambient z w v names F contracted declared renamed
      (undo & inverse) complete domain lookup assignment extends_F transported arguments endpoints].
  - exists z. split; [exact (represented_term_kernel_value Γ U target (var c) B z represented)|reflexivity].
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed)
      as (_ & _ & _ & substitution).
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
      destruct (arguments c known) as (argument & chain & represented & nested & same & rows).
      destruct (IH (at_ s c) lower Γ U target _ argument typed_arg nested) as (raw & value & compares).
      assert (top : Permutation chain (v c)).
      { eapply represented_argument_top_from_rows; [exact contracted|exact assignment|reflexivity|exact known|exact rows]. }
      exists raw. split; [exact value|].
      transitivity chain; [now symmetry|]. transitivity argument; [now symmetry|exact compares]. }
    destruct (choose_on_names [] _ _ each) as (u & chosen).
    pose proof (semantic_template_transport_selects_source _ _ _ _ _ _ _ _ _
      _ F C z w transported) as selected_source.
    pose proof (selected_template_readback Δ T ambient C z declared selected_source) as source.
    assert (sparse : the_cell (now Θ st) (rest st) (sub_ty (kappa st) B) (map (rename_generator ρ) z)).
    { rewrite renamed.
      eapply the_cell_domain; [exact domain|].
      exact (the_cell_rename ρ undo (tyat Δ) (now Θ st) (seq 0 (length Δ)) C z inverse lookup complete source). }
    exists (flat_map (image u) (map (rename_generator ρ) z)). split.
    + eapply value_coh; [exact contracted|exact sparse|].
      intros c known. pose proof (Logic.proj1 (chosen c known)) as value.
      unfold at_ in value. rewrite (nth_indep _ (var 0) (var (c - length s))).
      * exact value.
      * rewrite (substitution_length Σ Γ s Θ substitution).
        exact (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known).
    + assert (pasted : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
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
      intros c known. exact (Logic.proj2 (chosen c known)).
Qed.

Corollary typed_nested_semantic_value_unique Σ Γ U target t A x y :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) -> operation_free t ->
  nested_semantic_value Γ U target t x -> nested_semantic_value Γ U target t y -> Permutation x y.
Proof.
  intros checked typed free first second.
  destruct (typed_nested_semantic_readback Σ t Γ U target A x typed first) as (xr & vx & px).
  destruct (typed_nested_semantic_readback Σ t Γ U target A y typed second) as (yr & vy & py).
  transitivity xr; [exact px|]. transitivity yr; [|now symmetry].
  exact (typed_operation_free_value_unique Σ Γ t A _ _ xr yr checked typed free vx vy).
Qed.
