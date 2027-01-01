(* The transport map and arrow used by the directed descent recursor. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CylinderEndpointProjection DirectedPullbackCylinder TensorFormation TensorUnit UnaryCanonicalCylinder
  CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  FamilyPullbackLifts FibrationCommaFormation FibrationPremiseTyping FibrationUnaryWhiskering PrependMapPathComparison ProductProjectionTyping
  PullbackFormation PullbackLiftTargetPath PullbackLiftTotalArrow SelfPullCellCoherences SelfPullSupportingCoherences
  Presupposition RestrictedLiftProjection ResultTypeFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.

Section DirectedTransport.
Context (variance : sign) (s : side) (A S i0 i1 r : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition alpha := part_of G 2.
Local Definition o := part_of G 3.
Local Definition ell := part_of G 4.
Local Definition c := part_of G 5.
Local Definition E0 := pull_sg E A S p i0.
Local Definition E1 := pull_sg E A S p i1.
Local Definition W := gen E0 0.
Local Definition U := gen E1 0.
Local Definition e0 := gen E0 1.
Local Definition x0 := gen E0 2.
Local Definition e1 := gen E1 1.
Local Definition c0 := gen E0 3.
Local Definition first := thenm W A S x0 i0.
Local Definition last := thenm W A S x0 i1.
Local Definition source := thenm W E S e0 p.
Local Definition imposed :=
  PullbackLiftTotalArrow.move_lift_leg variance s W S first last source last
    c0 (reflT (mapT W S) last) (pre_lift_cell variance s W A S x0 i0 i1 r).
Local Definition Q := comma_sg variance s E S p.
Local Definition T := gen Q 0.
Local Definition args := [imposed;last;e0;W].
Local Definition τ := lft Q args 0.
Local Definition lifted := thenm W T E τ alpha.
Local Definition lifted_equation :=
  FamilyPullbackLifts.lift_comparison W T E S τ alpha p (gen Q 2) last o (cone_beta Q args 2).

Definition descent_directed_transport :=
  into_pull E A S p i1 W lifted x0 lifted_equation.

Definition descent_directed_transport_over_A :=
  cone_beta E1 [lifted_equation;x0;lifted;W] 2.

Local Definition τ_source := thenm W T E τ (gen Q 1).
Local Definition transported := thenm W U E descent_directed_transport e1.
Local Definition β_source := reverse_map_equality W E τ_source e0 (cone_beta Q args 1).
Local Definition β_target := cone_beta E1 [lifted_equation;x0;lifted;W] 1.

Definition descent_directed_transport_arrow :=
  restricted_lift_arrow variance s W E S p e0 last imposed transported alpha ell β_target.

Definition descent_directed_transport_over :=
  restricted_lift_projection variance s W E S p e0 last imposed transported alpha o ell c β_target.

Local Definition over_path :=
  restricted_lift_target_path variance s W E S p e0 last imposed transported alpha o β_target.

Definition descent_directed_transport_over_type :=
  projected_lift_equation variance s W E S p e0 last imposed transported
    descent_directed_transport_arrow over_path.

Theorem descent_directed_transport_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ i0 (mapT A S)) -> derivable Σ (j_tm Γ i1 (mapT A S)) ->
  derivable Σ (j_tm Γ r (arrv variance s A S i0 i1)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration S variance s G]) ->
  derivable Σ (j_tm Γ descent_directed_transport (mapT W U)) /\
  derivable Σ (j_tm Γ descent_directed_transport_over_A
    (eqm W A (thenm W U A descent_directed_transport (gen E1 2)) x0)) /\
  derivable Σ (j_tm Γ descent_directed_transport_arrow (arrv variance s W E e0 transported)) /\
  derivable Σ (j_tm Γ descent_directed_transport_over descent_directed_transport_over_type).
Proof.
  intros checked At St i0t i1t rt family.
  pose proof (fun i => fibration_part_typed Σ Γ S variance s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as alpha_type.
  pose proof (field 3 ltac:(cbv; lia)) as o_type.
  pose proof (field 4 ltac:(cbv; lia)) as ell_type.
  pose proof (pull_typed Σ Γ E A S p i0 checked Et At St pt i0t) as Wt.
  pose proof (pull_typed Σ Γ E A S p i1 checked Et At St pt i1t) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E A S p i0 checked Et At St pt i0t) as e0t.
  pose proof (pull_first_projection_typed Σ Γ E A S p i1 checked Et At St pt i1t) as e1t.
  destruct (pull_second_projection_and_cell_typed Σ Γ E A S p i0 checked Et At St pt i0t) as [x0t c0t].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt At St x0t i0t) as firstt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt At St x0t i1t) as lastt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et St e0t pt) as sourcet.
  pose proof (pre_lift_cell_typed Σ Γ variance s W A S x0 i0 i1 r checked Wt At St x0t i0t i1t rt) as prefixed.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ variance s W S first last source last
    c0 (reflT (mapT W S) last) _ Wt St firstt lastt sourcet lastt c0t
    (unary_map_refl_typed Σ Γ W S last Wt St lastt) prefixed) as imposed_type.
  destruct (fibration_comma_typed Σ Γ variance s E S p checked Et St pt) as (Tt & prt & codt & _).
  destruct (fibration_comma_lift_typed Σ Γ variance s E S p W e0 last imposed
    checked Et St pt Wt e0t lastt imposed_type) as (τt & τ_source_eq & τ_target_eq).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et τt alpha_type) as lifted_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et St lifted_type pt) as lifted_comp_type.
  pose proof (pullback_lift_target_pasted_path_comparison_typed Σ Γ W T E S τ alpha p (gen Q 2)
    last o (cone_beta Q args 2) Wt Tt Et St τt alpha_type pt codt lastt o_type τ_target_eq) as target_comparison.
  apply (term_presupposition _ _ _ _ checked) in target_comparison as [_ comparison_formed].
  apply typed_cell_endpoints in comparison_formed as [equation_type _].
  pose proof (into_pull_typed Σ Γ E A S p i1 W lifted x0 lifted_equation
    checked Et At St pt i1t Wt lifted_type x0t equation_type) as transport_type.
  pose proof (pull_first_beta_typed Σ Γ E A S p i1 W lifted x0 lifted_equation
    checked Et At St pt i1t Wt lifted_type x0t equation_type) as β_target_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et τt prt) as τ_source_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et transport_type e1t) as transported_type.
  pose proof (reverse_map_equality_typed Σ Γ W E τ_source e0 (cone_beta Q args 1)
    Wt Et τ_source_type e0t τ_source_eq) as β_source_type.
  pose proof (pre_lift_cell_typed Σ Γ variance s W T E τ (gen Q 1) alpha ell
    checked Wt Tt Et τt prt alpha_type ell_type) as lift_type.
  split; [exact transport_type|].
  split.
  { exact (pull_projection_beta_typed Σ Γ E A S p i1 W lifted x0 lifted_equation false
      checked Et At St pt i1t Wt lifted_type x0t equation_type). }
  split.
  - unfold descent_directed_transport_arrow, restricted_lift_arrow.
    exact (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ variance s W E τ_source lifted e0 transported β_source β_target _
    Wt Et τ_source_type lifted_type e0t transported_type β_source_type β_target_type lift_type).
  - exact (restricted_lift_projection_typed variance s W E S p e0 last imposed transported alpha o ell c β_target
      Σ Γ checked Et St pt Wt e0t lastt imposed_type transported_type alpha_type o_type ell_type
      (field 5 ltac:(cbv; lia)) β_target_type).
Qed.

Local Definition shape_first := match variance with Cocart => e0 | Cart => transported end.
Local Definition shape_last := match variance with Cocart => transported | Cart => e0 end.
Local Definition transport_shape_part :=
  unary_cylinder_part s W E shape_first shape_last descent_directed_transport_arrow.
Definition descent_directed_transport_multimap := transport_shape_part 0.
Definition descent_directed_transport_first_readback := transport_shape_part 1.
Definition descent_directed_transport_last_readback := transport_shape_part 2.

Theorem descent_directed_transport_multimap_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ i0 (mapT A S)) -> derivable Σ (j_tm Γ i1 (mapT A S)) ->
  derivable Σ (j_tm Γ r (arrv variance s A S i0 i1)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration S variance s G]) ->
  let m := descent_directed_transport_multimap in
  derivable Σ (j_tm Γ m (maps (cylinder_inputs s W) E)) /\
  derivable Σ (j_tm Γ descent_directed_transport_first_readback
    (eqm W E (pullback_cylinder_end s W E m false) shape_first)) /\
  derivable Σ (j_tm Γ descent_directed_transport_last_readback
    (eqm W E (pullback_cylinder_end s W E m true) shape_last)).
Proof.
  intros checked At St i0t i1t rt family m.
  pose proof (fun i => fibration_part_typed Σ Γ S variance s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (pull_typed Σ Γ E A S p i0 checked Et At St pt i0t) as Wt.
  pose proof (pull_typed Σ Γ E A S p i1 checked Et At St pt i1t) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E A S p i0 checked Et At St pt i0t) as e0t.
  pose proof (pull_first_projection_typed Σ Γ E A S p i1 checked Et At St pt i1t) as e1t.
  destruct (descent_directed_transport_typed Σ Γ checked At St i0t i1t rt family)
    as (transport_type & _ & arrow_type & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et transport_type e1t) as transported_type.
  assert (ends : derivable Σ (j_tm Γ shape_first (mapT W E)) /\
    derivable Σ (j_tm Γ shape_last (mapT W E))).
  { unfold shape_first, shape_last. destruct variance; now split. }
  assert (shape_arrow_type : derivable Σ (j_tm Γ descent_directed_transport_arrow
    (cellT s W E shape_first shape_last))).
  { unfold shape_first, shape_last. destruct variance; exact arrow_type. }
  destruct ends as [first_type last_type].
  destruct (unary_canonical_cylinder_typed Σ Γ s W E shape_first shape_last
    descent_directed_transport_arrow checked Wt Et first_type last_type shape_arrow_type)
    as (mt & bt0 & bt1 & _).
  exact (conj mt (conj bt0 bt1)).
Qed.
End DirectedTransport.

Definition descent_cylinder (s : side) A :=
  match s with Before => tensor I_ A | After => tensor A I_ end.

Local Definition descent_cylinder_generator (s : side) A :=
  match s with Before => tensor_m I_ A | After => tensor_m A I_ end.

Definition descent_cylinder_end s A endpoint :=
  pullback_cylinder_end s A (descent_cylinder s A) (descent_cylinder_generator s A) endpoint.

Definition descent_cylinder_first v s A :=
  descent_cylinder_end s A (match v with Cocart => false | Cart => true end).
Definition descent_cylinder_last v s A :=
  descent_cylinder_end s A (match v with Cocart => true | Cart => false end).

Definition descent_cylinder_arrow s A :=
  unary_cylinder_eval s A (descent_cylinder s A) (descent_cylinder_generator s A).

Theorem descent_cylinder_typed Σ Γ v s A :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) ->
  let S := descent_cylinder s A in
  let i0 := descent_cylinder_first v s A in
  let i1 := descent_cylinder_last v s A in
  derivable Σ (j_tm Γ S star) /\
  derivable Σ (j_tm Γ i0 (mapT A S)) /\
  derivable Σ (j_tm Γ i1 (mapT A S)) /\
  derivable Σ (j_tm Γ (descent_cylinder_arrow s A) (arrv v s A S i0 i1)).
Proof.
  intros checked At S i0 i1.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ At)) as [It _].
  assert (St : derivable Σ (j_tm Γ S star)).
  { unfold S, descent_cylinder. destruct s; now apply tensor_typed. }
  assert (mt : derivable Σ (j_tm Γ (descent_cylinder_generator s A) (maps (cylinder_inputs s A) S))).
  { unfold S, descent_cylinder, descent_cylinder_generator. destruct s; now apply tensor_generator_typed. }
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s A S (descent_cylinder_generator s A)
    false checked mt) as first_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s A S (descent_cylinder_generator s A)
    true checked mt) as last_type.
  pose proof (unary_cylinder_eval_typed Σ Γ s A S (descent_cylinder_generator s A) checked mt) as arrow_type.
  unfold i0, i1, descent_cylinder_first, descent_cylinder_last, descent_cylinder_end, descent_cylinder_arrow.
  destruct v; repeat split; assumption.
Qed.

Theorem canonical_descent_directed_transport_typed Σ Γ v s A G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  let S := descent_cylinder s A in
  Forall (derivable Σ) (families_ok Γ [Fibration S v s G]) ->
  let i0 := descent_cylinder_first v s A in
  let i1 := descent_cylinder_last v s A in
  let r := descent_cylinder_arrow s A in
  let E := part_of G 0 in let p := part_of G 1 in
  let P := pull_sg E A S p i0 in let Q := pull_sg E A S p i1 in
  let W := gen P 0 in let U := gen Q 0 in
  let h := descent_directed_transport v s A S i0 i1 r G in
  let z := thenm W U E h (gen Q 1) in
  derivable Σ (j_tm Γ h (mapT W U)) /\
  derivable Σ (j_tm Γ (descent_directed_transport_over_A v s A S i0 i1 r G)
    (eqm W A (thenm W U A h (gen Q 2)) (gen P 2))) /\
  derivable Σ (j_tm Γ (descent_directed_transport_arrow v s A S i0 i1 r G)
    (arrv v s W E (gen P 1) z)) /\
  derivable Σ (j_tm Γ (descent_directed_transport_over v s A S i0 i1 r G)
    (descent_directed_transport_over_type v s A S i0 i1 r G)).
Proof.
  intros checked At S family i0 i1 r E p P Q W U h z.
  destruct (descent_cylinder_typed Σ Γ v s A checked At) as (St & i0t & i1t & rt).
  exact (descent_directed_transport_typed v s A S i0 i1 r G Σ Γ checked At St i0t i1t rt family).
Qed.
