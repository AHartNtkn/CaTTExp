(* The binary projections of the cylinder assembled from a pullback cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionComparisons BundledCylinderPullback
  FamilyPullbackCommaTyping PullbackLiftCylinderLegs
  OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta OrderedTensorSources PlanarPostcompositionTyping
  Presupposition ProductProjectionTyping PullbackFormation ResidualFormation TensorUnit.
Import ListNotations.

Section Projections.
Context (A B E S X p t m n c : tm).
Local Definition inputs := [A; B].
Local Definition V := ordered_tensor_source inputs.
Local Definition generator := ordered_tensor_generator inputs.
Local Definition U := pull E S X p t.
Local Definition left_leg := bundle_multimap inputs E m.
Local Definition right_leg := bundle_multimap inputs S n.
Local Definition square := bundled_binary_pullback_square A B E S X p t m n c.
Local Definition cone := into_pull E S X p t V left_leg right_leg square.
Local Definition cylinder := bundled_binary_pullback_cylinder A B E S X p t m n c.
Local Definition target (first : bool) := if first then E else S.
Local Definition projected (first : bool) := if first then m else n.
Local Definition leg (first : bool) := bundle_multimap inputs (target first) (projected first).
Local Definition index (first : bool) := if first then 1 else 2.
Local Definition project first := gen (pull_sg E S X p t) (index first).
Local Definition projection_beta first := cone_beta (pull_sg E S X p t) [square; right_leg; left_leg; V] (index first).

Definition bundled_cylinder_projection_type first :=
  eqT (maps inputs (target first)) (binary_comp A B U (target first) cylinder (project first)) (projected first).

Definition bundled_cylinder_projection first :=
  let Z := target first in let r := project first in let w := projected first in
  let x := binary_comp A B U Z cylinder r in
  let y := binary_comp A B V Z generator (thenm V U Z cone r) in
  let z := binary_comp A B V Z generator (leg first) in
  BundledCylinderPullback.binary_eq_chain A B Z x y w (binary_assoc A B V U Z generator cone r)
    (BundledCylinderPullback.binary_eq_chain A B Z y z w
      (binary_whisk_equation A B V Z generator (thenm V U Z cone r) (leg first) (projection_beta first))
      (bundle_multimap_direct_beta inputs Z w)).

Theorem bundled_cylinder_projection_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ m (maps inputs E)) -> derivable Σ (j_tm Γ n (maps inputs S)) ->
  derivable Σ (j_tm Γ c (eqT (maps inputs X) (binary_comp A B E X m p) (binary_comp A B S X n t))) ->
  derivable Σ (j_tm Γ (bundled_cylinder_projection first) (bundled_cylinder_projection_type first)).
Proof.
  intros registry A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type.
  assert (inputs_type : Forall (fun Z => derivable Σ (j_tm Γ Z star)) inputs) by (unfold inputs; now repeat constructor).
  pose proof (term_context _ _ _ _ A_type) as ctx.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Σ Γ inputs registry ctx inputs_type) as V_type.
  pose proof (ordered_tensor_generator_typed Σ Γ inputs registry ctx inputs_type) as gen_type.
  pose proof (bundle_multimap_typed Σ Γ inputs E m registry inputs_type E_type m_type) as left_type.
  pose proof (bundle_multimap_typed Σ Γ inputs S n registry inputs_type S_type n_type) as right_type.
  pose proof (bundled_binary_pullback_square_typed Σ Γ A B E S X p t m n c registry
    A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type) as square_type.
  pose proof (into_pull_typed Σ Γ E S X p t V left_leg right_leg square registry E_type S_type X_type p_type t_type
    V_type left_type right_type square_type) as cone_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (bundled_binary_pullback_cylinder_typed Σ Γ A B E S X p t m n c registry
    A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type) as cylinder_type.
  assert (target_type : derivable Σ (j_tm Γ (target first) star)) by (destruct first; assumption).
  assert (projected_type : derivable Σ (j_tm Γ (projected first) (maps inputs (target first)))) by (destruct first; assumption).
  assert (leg_type : derivable Σ (j_tm Γ (leg first) (mapT V (target first)))) by (destruct first; assumption).
  assert (project_type : derivable Σ (j_tm Γ (project first) (mapT U (target first)))).
  { destruct first; unfold project, index, target, U.
    - now apply pull_first_projection_typed.
    - exact (Logic.proj1 (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)). }
  assert (beta_type : derivable Σ (j_tm Γ (projection_beta first)
    (eqm V (target first) (thenm V U (target first) cone (project first)) (leg first)))).
  { pose proof (pull_projection_beta_typed Σ Γ E S X p t V left_leg right_leg square first
      registry E_type S_type X_type p_type t_type V_type left_type right_type square_type) as beta.
    destruct first; exact beta. }
  pose proof (thenm_typed Σ Γ V U (target first) cone (project first) V_type U_type target_type cone_type project_type)
    as composite_type.
  assert (maps_type : derivable Σ (j_ty Γ (maps inputs (target first)))).
  { apply maps_formation_iff. now repeat split. }
  unfold bundled_cylinder_projection_type, bundled_cylinder_projection. cbv zeta.
  apply BundledCylinderPullback.binary_eq_chain_typed; try assumption.
  - exact (planar_postcomposition_typed Σ Γ inputs U _ cylinder _ registry inputs_type U_type target_type cylinder_type project_type).
  - exact (planar_postcomposition_typed Σ Γ inputs V _ generator _ registry inputs_type V_type target_type gen_type composite_type).
  - now apply binary_assoc_typed.
  - apply BundledCylinderPullback.binary_eq_chain_typed; try assumption.
    + exact (planar_postcomposition_typed Σ Γ inputs V _ generator _ registry inputs_type V_type target_type gen_type composite_type).
    + exact (planar_postcomposition_typed Σ Γ inputs V _ generator _ registry inputs_type V_type target_type gen_type leg_type).
    + now apply binary_whisk_equation_typed.
    + now apply bundle_multimap_direct_beta_typed.
Qed.
End Projections.

Theorem pullback_lift_cylinder_projections_typed Σ Γ variance side E S X p t a o ell agreement :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  let R := comma_sg variance side E X p in
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Σ (j_tm Γ agreement (pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell)) ->
  let P := pull_sg E S X p t in let Q := comma_sg variance side (gen P 0) S (gen P 2) in
  let W := gen Q 0 in
  let A := fst (PullbackLiftCylinderLegs.side_inputs side W) in
  let B := snd (PullbackLiftCylinderLegs.side_inputs side W) in
  let m := pullback_lift_total_cylinder_part variance side E S X p t a o ell 0 in
  let n := pullback_lift_base_cylinder_part variance side E S X p t a o 0 in
  forall first : bool,
    derivable Σ (j_tm Γ (bundled_cylinder_projection A B E S X p t m n agreement first)
      (bundled_cylinder_projection_type A B E S X p t m n agreement first)).
Proof.
  intros registry E_type S_type X_type p_type t_type R a_type o_type ell_type agreement_type
    P Q W A B m n first.
  destruct (pullback_lift_cylinder_legs_typed variance side E S X p t a o ell Σ Γ
    registry E_type S_type X_type p_type t_type a_type o_type ell_type) as ((m_type & _) & (n_type & _)).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (W_type & _).
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ (term_context _ _ _ _ W_type))) as I_type.
  unfold A, B. destruct side; apply bundled_cylinder_projection_typed; assumption.
Qed.
