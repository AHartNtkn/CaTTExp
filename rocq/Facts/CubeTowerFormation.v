(* Formation of the cube tower signature and its generated structure. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionTyping
  ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations NaturalNumberFormation
  NullaryProductFormation ProductProjectionTyping RenamingInduction ResidualFormation RunSound SubstitutionJudgment
  TermFormation TypedRenaming.
Import ListNotations.

Local Definition tower_projection := maps [var 0] N_.
Local Definition tower_point := maps [top] (var 1).
Local Definition tower_point_over := eqT (maps [top] N_) (thenm top (var 2) N_ (var 0) (var 1)) zero.
Local Definition tower_step := maps [var 3; I_] (var 3).
Local Definition tower_step_over :=
  let X := var 4 in let p := var 3 in
  eqT (maps [X; I_] N_) (term (postc (map_cel [X; I_] X (var 0)) N_ p))
    (term (postc (map_cel [X; I_] X (proj1 X I_)) N_ (thenm X N_ N_ p suc))).

Local Lemma cube_tower_context :
  sg_ctx (entries Q_sg) = [tower_step_over; tower_step; tower_point_over; tower_point; tower_projection; star].
Proof. reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* Placement only inspects the sources, targets and records of the fields. *)
Local Lemma cube_tower_placed Σ : derivable Σ (j_side (s_signature Q_sg)).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 10 [] _ empty_context). vm_compute. reflexivity.
Qed.

Section Tower.
Context (Σ : list opaque) (Γ : list ty).
Context (checked : definitions_ok Σ) (formed : derivable Σ (j_ctx Γ)).
Local Abbreviation holds := (derivable Σ).

Local Lemma formed_carrier : holds (j_ctx (star :: Γ)).
Proof. apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor]. Qed.

Local Lemma formed_projection : holds (j_ctx (tower_projection :: star :: Γ)).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  split; [exact formed_carrier|]. split; [exact (N_typed Σ _ checked formed_carrier)|].
  constructor; [exact (variable_derivable Σ _ 0 star formed_carrier eq_refl)|constructor].
Qed.

Local Lemma formed_point : holds (j_ctx (tower_point :: tower_projection :: star :: Γ)).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  split; [exact formed_projection|]. split; [exact (variable_derivable Σ _ 1 star formed_projection eq_refl)|].
  constructor; [exact (top_typed Σ _ formed_projection)|constructor].
Qed.

Local Lemma formed_point_over : holds (j_ctx (tower_point_over :: tower_point :: tower_projection :: star :: Γ)).
Proof.
  apply reflexivity_context_extend. unfold tower_point_over. apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact formed_point|]. split; [exact (N_typed Σ _ checked formed_point)|].
    constructor; [exact (top_typed Σ _ formed_point)|constructor].
  - apply ProductProjectionTyping.thenm_typed.
    + exact (top_typed Σ _ formed_point).
    + exact (variable_derivable Σ _ 2 star formed_point eq_refl).
    + exact (N_typed Σ _ checked formed_point).
    + exact (variable_derivable Σ _ 0 tower_point formed_point eq_refl).
    + exact (variable_derivable Σ _ 1 tower_projection formed_point eq_refl).
  - exact (zero_typed Σ _ checked formed_point).
Qed.

Local Lemma formed_step : holds (j_ctx (tower_step :: tower_point_over :: tower_point :: tower_projection :: star :: Γ)).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  pose proof (variable_derivable Σ _ 3 star formed_point_over eq_refl) as object.
  destruct (free_arrow_typed Σ _ formed_point_over) as (arrow_object & _).
  split; [exact formed_point_over|]. split; [exact object|].
  repeat (constructor; [assumption|]). constructor.
Qed.

Local Lemma formed_step_over :
  holds (j_ctx (tower_step_over :: tower_step :: tower_point_over :: tower_point :: tower_projection :: star :: Γ)).
Proof.
  set (D := tower_step :: tower_point_over :: tower_point :: tower_projection :: star :: Γ).
  pose proof (variable_derivable Σ D 4 star formed_step eq_refl) as X_typed.
  pose proof (variable_derivable Σ D 3 tower_projection formed_step eq_refl) as p_typed.
  pose proof (variable_derivable Σ D 0 tower_step formed_step eq_refl) as step_typed.
  pose proof (N_typed Σ D checked formed_step) as N_formation.
  destruct (free_arrow_typed Σ D formed_step) as (I_typed & _).
  apply reflexivity_context_extend. unfold tower_step_over. cbn zeta.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact formed_step|]. split; [exact N_formation|].
    repeat (constructor; [assumption|]). constructor.
  - apply binary_postcomposition_typed; assumption.
  - apply binary_postcomposition_typed; try assumption.
    + now apply proj1_typed.
    + apply ProductProjectionTyping.thenm_typed; try assumption. exact (suc_typed Σ D checked formed_step).
Qed.

Theorem cube_tower_signature_formed : first_signature_over Σ Γ (entries Q_sg).
Proof.
  constructor.
  - pose proof (cube_tower_placed Σ) as placed. now apply derivable_side_holds in placed.
  - change (Forall holds [j_ctx (sg_ctx (entries Q_sg) ++ Γ)]).
    rewrite cube_tower_context. constructor; [exact formed_step_over|constructor].
Qed.

Theorem cube_tower_generators_typed :
  holds (j_args Γ (gens Q_sg) (sg_ctx (entries Q_sg))).
Proof. exact (generated_structure_typed Σ Γ First _ cube_tower_signature_formed). Qed.

Theorem cube_tower_object_and_projection_typed :
  holds (j_tm Γ (gen Q_sg 0) star) /\
  holds (j_tm Γ (gen Q_sg 1) (maps [gen Q_sg 0] N_)).
Proof.
  pose proof cube_tower_generators_typed as typed.
  rewrite cube_tower_context in typed.
  change (gens Q_sg) with [gen Q_sg 5; gen Q_sg 4; gen Q_sg 3; gen Q_sg 2; gen Q_sg 1; gen Q_sg 0] in typed.
  apply arguments_ext_iff in typed as [typed _].
  apply arguments_ext_iff in typed as [typed _].
  apply arguments_ext_iff in typed as [typed _].
  apply arguments_ext_iff in typed as [typed _].
  apply arguments_ext_iff in typed as [typed projection].
  apply arguments_ext_iff in typed as [_ object].
  exact (conj object projection).
Qed.

Lemma cube_tower_object_typed : holds (j_tm Γ (gen Q_sg 0) star).
Proof. exact (Logic.proj1 cube_tower_object_and_projection_typed). Qed.

Lemma cube_tower_projection_typed : holds (j_tm Γ (gen Q_sg 1) (maps [gen Q_sg 0] N_)).
Proof. exact (Logic.proj2 cube_tower_object_and_projection_typed). Qed.
End Tower.
