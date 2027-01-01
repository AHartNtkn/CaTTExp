(* Cancel postcomposition with an invertible unary projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition IdentityPullbackSlice Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  RunSound SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment
  TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPullbackSection LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition section_type A B i e :=
  eqm A A (thenm A B A e (slice_inverse A B i)) (id_ob A).
Definition projection_section A B i e j :=
  gencoh ChiPullbackSection.retraction_parameters (section_type (v 0) (v 1) (v 2) (v 3)) [A; B; i; e; j].

Lemma projection_section_typed Sigma Gamma A B i e j :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) -> derivable Sigma (j_tm Gamma e (mapT A B)) ->
  derivable Sigma (j_tm Gamma j (Inv2 A B e i)) ->
  derivable Sigma (j_tm Gamma (projection_section A B i e j) (section_type A B i e)).
Proof.
  intros A_type B_type i_type e_type j_type.
  set (D := tel_ctx ChiPullbackSection.retraction_parameters).
  set (C := section_type (v 4) (v 3) (v 2) (v 1)).
  set (args := [j; e; i; B; A]).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 45 _ _ ChiPullbackSection.retraction_context_typed). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 45). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.

Section Cancel.
Context (W A B a b e i j h : tm).
Local Definition inverse := slice_inverse A B i.
Local Definition loop := thenm A B A e inverse.
Local Definition image q := thenm W A B q e.
Local Definition returned q := thenm W B A (image q) inverse.
Local Definition associated q := thenm W A A q loop.
Local Definition with_unit q := thenm W A A q (id_ob A).
Local Definition reduce q :=
  chain_three_maps W A (returned q) (associated q) (with_unit q) q
    (assoc3 W A B A q e inverse) (wh W A A q loop (id_ob A) (projection_section A B i e j))
    (unit_r W A q).
Definition cancel_projection :=
  chain_three_maps W A a (returned a) (returned b) b
    (reverse_map_equality W A (returned a) a (reduce a))
    (PullbackEndpointProjectionPasting.post_path W B A inverse (image a) (image b) h) (reduce b).

Local Opaque thenm assoc3 wh postc.
Theorem cancel_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma a (mapT W A)) ->
  derivable Sigma (j_tm Gamma b (mapT W A)) -> derivable Sigma (j_tm Gamma e (mapT A B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) -> derivable Sigma (j_tm Gamma j (Inv2 A B e i)) ->
  derivable Sigma (j_tm Gamma h (eqm W B (image a) (image b))) ->
  derivable Sigma (j_tm Gamma cancel_projection (eqm W A a b)).
Proof.
  intros registry W_type A_type B_type a_type b_type e_type i_type j_type h_type.
  pose proof (slice_inverse_map_typed Sigma Gamma A B i A_type B_type i_type) as inverse_type.
  pose proof (projection_section_typed Sigma Gamma A B i e j A_type B_type i_type e_type j_type) as section_eq.
  pose proof (thenm_typed Sigma Gamma A B A e inverse A_type B_type A_type e_type inverse_type) as loop_type.
  pose proof (object_identity_typed Sigma Gamma A A_type) as id_type.
  assert (image_type : forall q, derivable Sigma (j_tm Gamma q (mapT W A)) ->
    derivable Sigma (j_tm Gamma (image q) (mapT W B))).
  { intros q q_type. exact (thenm_typed Sigma Gamma W A B q e W_type A_type B_type q_type e_type). }
  assert (returned_type : forall q, derivable Sigma (j_tm Gamma q (mapT W A)) ->
    derivable Sigma (j_tm Gamma (returned q) (mapT W A))).
  { intros q q_type. exact (thenm_typed Sigma Gamma W B A (image q) inverse W_type B_type A_type
      (image_type q q_type) inverse_type). }
  assert (reduce_type : forall q, derivable Sigma (j_tm Gamma q (mapT W A)) ->
    derivable Sigma (j_tm Gamma (reduce q) (eqm W A (returned q) q))).
  { intros q q_type.
    exact (chain_three_maps_typed Sigma Gamma W A (returned q) (associated q) (with_unit q) q _ _ _
      W_type A_type (returned_type q q_type)
      (thenm_typed Sigma Gamma W A A q loop W_type A_type A_type q_type loop_type)
      (thenm_typed Sigma Gamma W A A q (id_ob A) W_type A_type A_type q_type id_type) q_type
      (assoc3_typed Sigma Gamma W A B A q e inverse W_type A_type B_type A_type q_type e_type inverse_type)
      (wh_typed Sigma Gamma W A A q loop (id_ob A) _ registry W_type A_type A_type q_type loop_type id_type section_eq)
      (unit_r_typed Sigma Gamma W A q W_type A_type q_type)). }
  exact (chain_three_maps_typed Sigma Gamma W A a (returned a) (returned b) b _ _ _
    W_type A_type a_type (returned_type a a_type) (returned_type b b_type) b_type
    (reverse_map_equality_typed Sigma Gamma W A (returned a) a _ W_type A_type (returned_type a a_type) a_type
      (reduce_type a a_type))
    (sphere_post_equation_typed Sigma Gamma W B A (image a) (image b) h inverse registry
      W_type B_type A_type (image_type a a_type) (image_type b b_type) h_type inverse_type)
    (reduce_type b b_type)).
Qed.
End Cancel.

Definition cancel_projection_identity A B a e i j h :=
  let unit_path := reverse_map_equality A B (thenm A A B (id_ob A) e) e (unit_l A B e) in
  cancel_projection A A B a (id_ob A) e i j
    (cylinder_endpoint_chain A B (thenm A A B a e) e (thenm A A B (id_ob A) e) h unit_path).

Theorem cancel_projection_identity_typed Sigma Gamma A B a e i j h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT A A)) -> derivable Sigma (j_tm Gamma e (mapT A B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) -> derivable Sigma (j_tm Gamma j (Inv2 A B e i)) ->
  derivable Sigma (j_tm Gamma h (eqm A B (thenm A A B a e) e)) ->
  derivable Sigma (j_tm Gamma (cancel_projection_identity A B a e i j h) (eqm A A a (id_ob A))).
Proof.
  intros registry A_type B_type a_type e_type i_type j_type h_type.
  pose proof (object_identity_typed Sigma Gamma A A_type) as id_type.
  pose proof (thenm_typed Sigma Gamma A A B a e A_type A_type B_type a_type e_type) as start.
  pose proof (thenm_typed Sigma Gamma A A B (id_ob A) e A_type A_type B_type id_type e_type) as finish.
  pose proof (reverse_map_equality_typed Sigma Gamma A B (thenm A A B (id_ob A) e) e _
    A_type B_type finish e_type (left_unit_typed Sigma Gamma A B e A_type B_type e_type)) as unit_path.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma A B (thenm A A B a e) e (thenm A A B (id_ob A) e) h _
    A_type B_type start e_type finish h_type unit_path) as comparison.
  exact (cancel_projection_typed A A B a (id_ob A) e i j _ Sigma Gamma
    registry A_type A_type B_type a_type id_type e_type i_type j_type comparison).
Qed.
