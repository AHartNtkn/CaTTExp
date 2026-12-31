(* Normalizing the consecutive transports in the lifted total arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedEndpointTransportCongruence EndpointPathNormalForms
  FourEndpointTransports Presupposition PullbackConeComparison PullbackLiftTotalArrow ResultTypeFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition start_path W X a a1 a2 l0 l1 l2 :=
  glue (mH W X) [a; a1; a2; a] [(0, 1, l0); (1, 2, l1); (2, 3, l2)] 0 3.
Local Definition target_path W X b b1 b2 b3 c r0 r1 r2 r3 :=
  let over := glue (mH W X) [b1; b2; b3; c] [(0, 1, r1); (1, 2, r2); (2, 3, r3)] 0 3 in
  glue (mH W X) [b; b1; c] [(0, 1, r0); (1, 2, over)] 0 2.
Definition pullback_lift_transport_tower_type variance side W X a b a1 b1 a2 b2 b3 c l0 r0 l1 r1 r2 l2 r3 target z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  let pre := move a c a2 b3 l2 r3 z in
  let base := move a2 b3 a2 b2 (reflT (mapT W X) a2) r2 pre in
  let assoc := move a2 b2 a1 b1 l1 r1 base in
  let projected := move a1 b1 a b l0 r0 assoc in
  eqT (arrv variance side W X a b) projected (move a c a b (reflT (mapT W X) a) target z).

Definition pullback_lift_transport_tower variance side W X a b a1 b1 a2 b2 b3 c l0 r0 l1 r1 r2 l2 r3 target l_eq r_eq z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  let ra2 := reflT (mapT W X) a2 in let ra := reflT (mapT W X) a in
  let first := four_endpoint_paths W X a a2 a2 a1 a l2 ra2 l1 l0 in
  let second := four_endpoint_paths W X c b3 b2 b1 b r3 r2 r1 r0 in
  let left_eq := PullbackConeComparison.square_chain W X a a first (start_path W X a a1 a2 l0 l1 l2) ra
    (endpoint_path_remove_unit W X a a2 a1 a l2 l1 l0) l_eq in
  let right_eq := PullbackConeComparison.square_chain W X b c second (target_path W X b b1 b2 b3 c r0 r1 r2 r3) target
    (endpoint_path_nesting W X c b3 b2 b1 b r3 r2 r1 r0) r_eq in
  let original := move a1 b1 a b l0 r0 (move a2 b2 a1 b1 l1 r1 (move a2 b3 a2 b2 ra2 r2 (move a c a2 b3 l2 r3 z))) in
  let middle := move a c a b first second z in
  let result := move a c a b ra target z in
  let flatten := four_endpoint_transports variance side W X a a2 a2 a1 a c b3 b2 b1 b
    l2 r3 ra2 r2 l1 r1 l0 r0 z in
  let replace_paths := directed_endpoint_transport_congruence variance side W X a c a b first second ra target z z
    left_eq right_eq (reflT (arrv variance side W X a c) z) in
  directed_arrow_equality_chain variance side W X a b original middle result flatten replace_paths.

Theorem pullback_lift_transport_tower_typed Σ Γ variance side W X a b a1 b1 a2 b2 b3 c l0 r0 l1 r1 r2 l2 r3 target l_eq r_eq z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ a1 (mapT W X)) -> derivable Σ (j_tm Γ b1 (mapT W X)) ->
  derivable Σ (j_tm Γ a2 (mapT W X)) -> derivable Σ (j_tm Γ b2 (mapT W X)) ->
  derivable Σ (j_tm Γ b3 (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ l0 (eqm W X a a1)) -> derivable Σ (j_tm Γ r0 (eqm W X b b1)) ->
  derivable Σ (j_tm Γ l1 (eqm W X a1 a2)) -> derivable Σ (j_tm Γ r1 (eqm W X b1 b2)) ->
  derivable Σ (j_tm Γ r2 (eqm W X b2 b3)) -> derivable Σ (j_tm Γ l2 (eqm W X a2 a)) ->
  derivable Σ (j_tm Γ r3 (eqm W X b3 c)) -> derivable Σ (j_tm Γ target (eqm W X b c)) ->
  derivable Σ (j_tm Γ l_eq (eqq W X a a (start_path W X a a1 a2 l0 l1 l2) (reflT (mapT W X) a))) ->
  derivable Σ (j_tm Γ r_eq (eqq W X b c (target_path W X b b1 b2 b3 c r0 r1 r2 r3) target)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a c)) ->
  derivable Σ (j_tm Γ (pullback_lift_transport_tower variance side W X a b a1 b1 a2 b2 b3 c l0 r0 l1 r1 r2 l2 r3 target l_eq r_eq z)
    (pullback_lift_transport_tower_type variance side W X a b a1 b1 a2 b2 b3 c l0 r0 l1 r1 r2 l2 r3 target z)).
Proof.
  intros registry W_type X_type a_type b_type a1_type b1_type a2_type b2_type b3_type c_type
    l0_type r0_type l1_type r1_type r2_type l2_type r3_type target_type l_eq_type r_eq_type z_type.
  pose proof (unary_map_refl_typed Σ Γ W X a2 W_type X_type a2_type) as ra2_type.
  pose proof (unary_map_refl_typed Σ Γ W X a W_type X_type a_type) as ra_type.
  pose proof (endpoint_path_remove_unit_typed Σ Γ W X a a2 a1 a l2 l1 l0
    W_type X_type a_type a2_type a1_type a_type l2_type l1_type l0_type) as left_unit.
  pose proof (endpoint_path_nesting_typed Σ Γ W X c b3 b2 b1 b r3 r2 r1 r0
    W_type X_type c_type b3_type b2_type b1_type b_type r3_type r2_type r1_type r0_type) as right_nesting.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_unit)) as left_formed.
  apply typed_cell_endpoints in left_formed as [first_type start_path_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_nesting)) as right_formed.
  apply typed_cell_endpoints in right_formed as [second_type target_path_type].
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X a a _ _ _ _ _
    W_type X_type a_type a_type first_type start_path_type ra_type left_unit l_eq_type) as left_eq.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X b c _ _ _ _ _
    W_type X_type b_type c_type second_type target_path_type target_type right_nesting r_eq_type) as right_eq.
  pose proof (four_endpoint_transports_typed Σ Γ variance side W X a a2 a2 a1 a c b3 b2 b1 b
    l2 r3 (reflT (mapT W X) a2) r2 l1 r1 l0 r0 z W_type X_type a_type a2_type a2_type a1_type a_type
    c_type b3_type b2_type b1_type b_type l2_type r3_type ra2_type r2_type l1_type r1_type l0_type r0_type z_type)
    as flattened.
  pose proof (directed_arrow_refl_typed Σ Γ variance side W X a c z registry z_type) as z_refl.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ variance side W X a c a b _ _ _ _ z z _ _ _
    W_type X_type a_type c_type a_type b_type first_type second_type ra_type target_type z_type z_type
    left_eq right_eq z_refl) as replaced.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry flattened)) as flat_formed.
  unfold four_endpoint_transports_type in flat_formed. cbv zeta in flat_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry replaced)) as replace_formed.
  unfold directed_endpoint_transport_congruence_type in replace_formed. cbv zeta in replace_formed.
  assert (endpoints : forall variance side x y, derivable Σ (j_ty Γ (eqT (arrv variance side W X a b) x y)) ->
    derivable Σ (j_tm Γ x (arrv variance side W X a b)) /\ derivable Σ (j_tm Γ y (arrv variance side W X a b))).
  { intros [] [] x y formed; now apply typed_cell_endpoints in formed. }
  destruct (endpoints _ _ _ _ flat_formed) as [original_typed middle_typed].
  destruct (endpoints _ _ _ _ replace_formed) as [_ result_typed].
  exact (directed_arrow_equality_chain_typed Σ Γ variance side W X a b _ _ _ _ _
    registry W_type X_type a_type b_type original_typed middle_typed result_typed flattened replaced).
Qed.
