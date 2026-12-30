(* Recursive certificates for geometric coherence evaluation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Wellfounded.Inverse_Image.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram CoherenceEvalRank CoherenceRankRenaming ImageAssociativity
  ContractionChecks MapPreservingImageAssignment PlanarMapSubstitution PlanarRenamingAssignment PlanarSemanticAction PlanarStructureCorollaSeeds
  PlanarStructureMaps Presupposition ResultTypeFormation SemanticTemplateTransport SubstitutionInduction SubstitutionJudgment
  TypedAssignedValues TypedPlanarMapValues TypedSemanticCoherenceValue TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Inductive nested_semantic_value : forall Γ U, planar (tyat Γ) U -> tm -> list gcell -> Prop :=
| nested_semantic_variable Γ U target c z :
    value_of (tyat Γ) (seq 0 (length Γ)) (var c) z ->
    nested_semantic_value Γ U target (var c) z
| nested_semantic_coherence Γ U target Θ A s st Δ B ρ T ambient z w v
    (names : Permutation (tree_vars U) (seq 0 (length Γ)))
    (F : planar_structure_map (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)) (fun i => coherence_object_images s (ρ i))) :
    ct Θ st ->
    Permutation (tree_vars T) (seq 0 (length Δ)) ->
    sub_ty (kappa st) A = ren_ty ρ B ->
    Permutation (map ρ (seq 0 (length Δ))) (rest st) ->
    (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) ->
    planar_assignment (now Θ st) (tyat Γ) (rest st) (seq 0 (length Γ)) (coherence_object_images s) v ->
    extends_planar_diagram (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _))
      (fun i => coherence_object_images s (ρ i))
      (assignment_diagram_rows (tyat Δ) (fun i => coherence_object_images s (ρ i))
        (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ))) F ->
    semantic_template_transport Δ (tyat Γ) T U ambient target (seq 0 (length Γ)) names (seq_NoDup _ _)
      (fun i => coherence_object_images s (ρ i)) F B z w ->
    (forall c, In c (rest st) -> exists argument,
      nested_semantic_value Γ U target (at_ s c) argument /\ Permutation argument (v c)) ->
    (forall k g C l r, B = cell k g C l r ->
      (forall a, value_of (tyat Δ) (seq 0 (length Δ)) l a -> exists left,
        nested_semantic_value Δ T ambient l left /\ Permutation left a) /\
      (forall b, value_of (tyat Δ) (seq 0 (length Δ)) r b -> exists right,
        nested_semantic_value Δ T ambient r right /\ Permutation right b)) ->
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
  - exists raw. split; [now apply nested_semantic_variable|reflexivity].
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed)
      as (-> & _ & _ & substitution).
    destruct (typed_coherence_maps_selected_template_with_arguments Σ Γ Θ B s U target names
      checked typed free_context free_type free_args)
      as (st & Δ & C & ρ & T & ambient & z & w & w' & F & v &
        contracted & declared & renamed & _ & transported & assigned & readback &
        typed_C & free_C & extends_F & domain & lookup & assignment & arguments).
    exists w. split.
    + eapply (nested_semantic_coherence Γ U target Θ B s st Δ C ρ T ambient z w v names F);
        try eassumption.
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
        exact (IH (at_ s c) lower Γ U target _ names typed_arg
          (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound)
          _ (assigned_value_is_value _ _ _ _ (arguments c known))).
      * intros k g D l r ->.
        destruct (compact_coherence_endpoints_decrease Θ st B s ρ k g D l r contracted renamed)
          as (lower_left & lower_right).
        destruct (typed_cell_endpoints Σ Δ k g D l r typed_C) as (typed_l & typed_r).
        inversion free_C as [| |? ? ? ? ? _ free_l free_r]; subst.
        split.
        -- intros a raw_a. exact (IH l lower_left Δ T ambient D declared typed_l free_l a raw_a).
        -- intros b raw_b. exact (IH r lower_right Δ T ambient D declared typed_r free_r b raw_b).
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
