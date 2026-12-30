(* Evaluate a coherence by selecting its contracted source value and mapping it. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedCoherenceResults AssignmentSemanticDiagram CoherenceValueRenaming ContractedSCEquivariance
  ContractionChecks ImageAssociativity MapPreservingImageAssignment PlanarMapSubstitution PlanarRenamingAssignment
  PlanarSemanticAction PlanarStructureMaps PlanarStructureCorollaSeeds SemanticCoherenceDecision SemanticTemplateValues SemanticTemplateTransport SimultaneousWhiskValueImages
  SubstitutionInduction SubstitutionJudgment TypedArgumentCertificates TypedAssignedValues TypedPlanarMapValues
  ValueImageSubstitution.
Import ListNotations.

Local Lemma selected_template_chain_is_formed D xs A z :
  the_cell D xs A z -> exists ins out, Forall (fun G => piece D xs G ins out) z.
Proof.
  destruct 1 as [D xs ins out z [[G [-> [formed _]]] _]
    |D xs g B l r ins out a b z _ _ _ [formed _]
    |D xs g B l r a b _ _ _].
  - exists ins, out. now repeat constructor.
  - exists ins, out. destruct formed as (_ & _ & formed & _).
    eapply Forall_impl; [|exact formed]. now intros G [shape _].
  - exists [], 0. constructor.
Qed.

Section Coherence.
Context (Σ : list opaque) (Γ Θ : list ty) (A : ty) (s : list tm).
Context (U : tree) (target : planar (tyat Γ) U)
  (names : Permutation (tree_vars U) (seq 0 (length Γ))).
Local Abbreviation target_names := (seq 0 (length Γ)).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation target_distinct := (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)).

Theorem typed_coherence_maps_selected_template_with_arguments :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (coh Θ A s) (sub_ty (at_ s) A)) ->
  Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s ->
  exists st Δ B ρ T (ambient : planar (tyat Δ) T) z w w'
    (F : planar_structure_map (tyat Δ) (tyat Γ) T U ambient target target_distinct (fun i => rho (ρ i))) v,
    ct Θ st /\
    Permutation (tree_vars T) (seq 0 (length Δ)) /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    semantic_template_value Δ T ambient B z /\
    semantic_template_transport Δ (tyat Γ) T U ambient target target_names names (seq_NoDup _ _)
      (fun i => rho (ρ i)) F B z w /\
    assigned_value_of (tyat Γ) target_names (coh Θ A s) w' /\
    Permutation w w' /\
    derivable Σ (j_ty Δ B) /\ operation_free_ty B /\
    extends_planar_diagram (tyat Δ) (tyat Γ) T U ambient target target_distinct (fun i => rho (ρ i))
      (assignment_diagram_rows (tyat Δ) (fun i => rho (ρ i))
        (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ))) F /\
    Permutation (map ρ (seq 0 (length Δ))) (rest st) /\
    (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) /\
    planar_assignment (now Θ st) (tyat Γ) (rest st) target_names rho v /\
    (forall c, In c (rest st) -> assigned_value_of (tyat Γ) target_names (at_ s c) (v c)) /\
    exists undo, forall i, undo (ρ i) = i.
Proof.
  intros checked typed free_context free_type free_args.
  destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ A s _ typed)
    as (_ & annotation & (_ & _ & _ & st & contracted & accepted) & substitution).
  assert (target_pasted : pasting (tyat Γ) target_names) by now exists U.
  destruct (complete_substitution_action Σ Θ Γ s substitution) as (formed & _ & images).
  assert (arguments : forall c, c < length Θ -> exists z,
    assigned_value_of (tyat Γ) target_names (at_ s c) z /\
    typed_value_at (tyat Γ) target_names (sub_ty (at_ s) (tyat Θ c)) z).
  { intros c bound. apply (typed_operation_free_assigned_value Σ Γ); try assumption.
    - unfold tyat. destruct (nth_error Θ c) as [C|] eqn:found.
      + exact (images c C found).
      + now apply nth_error_Some in bound.
    - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound). }
  destruct (typed_coherence_argument_assignment Σ Γ Θ s st checked formed free_context
    substitution free_args target_pasted contracted arguments) as (v & evaluated & maps & boundary).
  destruct (formed_contracted_SC_coordinates Σ Θ st A checked contracted annotation free_context free_type)
    as (Δ & B & ρ & undo & pasted & typed_B & free_B & renamed & inverse & _ & lookup & domain & equivalent).
  destruct pasted as (T & ambient & declared).
  assert (source_pasted : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
  pose proof (Logic.proj1 (kernel_SC_iff_semantic_SC Δ T ambient Σ checked declared B typed_B free_B)
    (Logic.proj1 equivalent accepted)) as accepted_source.
  destruct (semantic_SC_selects_template Δ T ambient B accepted_source) as (z & selected).
  pose proof (selected_template_readback Δ T ambient B z declared selected) as readback.
  assert (sparse : the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) (map (rename_generator ρ) z)).
  { rewrite renamed.
    eapply the_cell_domain; [exact domain|].
    exact (the_cell_rename ρ undo (tyat Δ) (now Θ st) (seq 0 (length Δ)) B z inverse lookup
      (ContractedSCEquivariance.typed_free_cell_complete Σ Δ B typed_B free_B) readback). }
  assert (rename_assignment := planar_renaming_assignment (tyat Δ) (now Θ st) (seq 0 (length Δ)) (rest st)
    ρ source_pasted (seq_NoDup _ _) lookup domain).
  assert (substitution_assignment : planar_assignment (now Θ st) (tyat Γ) (rest st) target_names rho v)
    by now constructor.
  pose proof (certified_assignment_compose _ _ _ _ _ _ _ _ _ _ source_pasted rename_assignment substitution_assignment)
    as assignment.
  destruct (certified_map_applies_to_selected_template Δ (tyat Γ) T U ambient target target_names declared
    names (seq_NoDup _ _) _ _ assignment) as (F & extends_F & acts).
  destruct (acts B z selected) as (w & action & image_row).
  destruct (selected_template_chain_is_formed _ _ _ _ readback) as (ins & out & top).
  pose proof (image_compose_piece_chain _ _ _ _ _ _ ρ rho _ v ins out z source_pasted
    (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ rename_assignment))
    (map_preserving_generators _ _ _ _ _ _ maps) top) as composed.
  rewrite (planar_renaming_image_chain (tyat Δ) (seq 0 (length Δ)) ρ ins out z top) in composed.
  exists st, Δ, B, ρ, T, ambient, z, w, (flat_map (image v) (map (rename_generator ρ) z)), F, v.
  split; [exact contracted|]. split; [exact declared|]. split; [exact renamed|].
  split; [exact selected|]. split; [exact action|]. split.
  - exact (assigned_coherence_from_arguments Θ A s st (tyat Γ) target_names rho v _
      (substitution_length Σ Γ s Θ substitution) contracted sparse
      (map_preserving_generators _ _ _ _ _ _ maps) evaluated).
  - split; [etransitivity; [exact image_row|now symmetry]|].
    split; [exact typed_B|]. split; [exact free_B|].
    split; [exact extends_F|]. split; [exact domain|]. split; [exact lookup|].
    split; [exact substitution_assignment|]. split; [exact evaluated|now exists undo].
Qed.

Theorem typed_coherence_maps_selected_template :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (coh Θ A s) (sub_ty (at_ s) A)) ->
  Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s ->
  exists st Δ B ρ T (ambient : planar (tyat Δ) T) z w w'
    (F : planar_structure_map (tyat Δ) (tyat Γ) T U ambient target target_distinct (fun i => rho (ρ i))),
    ct Θ st /\
    Permutation (tree_vars T) (seq 0 (length Δ)) /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    semantic_template_value Δ T ambient B z /\
    semantic_template_transport Δ (tyat Γ) T U ambient target target_names names (seq_NoDup _ _)
      (fun i => rho (ρ i)) F B z w /\
    assigned_value_of (tyat Γ) target_names (coh Θ A s) w' /\
    Permutation w w'.
Proof.
  intros checked typed free_context free_type free_args.
  destruct (typed_coherence_maps_selected_template_with_arguments checked typed free_context free_type free_args)
    as (st & Δ & B & ρ & T & ambient & z & w & w' & F & v &
      contracted & declared & renamed & selected & transported & assigned & readback & _).
  exists st, Δ, B, ρ, T, ambient, z, w, w', F.
  split; [exact contracted|]. split; [exact declared|]. split; [exact renamed|].
  split; [exact selected|]. split; [exact transported|]. now split.
Qed.
End Coherence.
