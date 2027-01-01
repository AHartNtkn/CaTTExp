(* Typing the directed comparison of the two canonical comma points (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FullStarCanonicalSourceSquare FullStarCommaPoint FullStarDirectedSource
  FullStarDirectedComposition FullStarDirectedMotionTyping FullStarSourceChangeTyping FullStarSourceSquareTyping
  ProductProjectionTyping PullbackFormation ResultTypeFormation ContractionReflexivity EqualityTelescopeFormation ResidualFormation
  TransportSourceArrowPath TransportDirectedCoherences TransportSourceEndpoint
  TransportSourcePullback TransportSourceSquare UnaryArrowTransport.
Import ListNotations.
Local Opaque thenm pull_sg glue full_star_comma_point_arrow move_oriented.

Theorem full_star_transport_source_path_typed Σ Γ v s E X p S_ a b r W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) -> derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let P := gen (pull_sg E S_ X p b) in
  let bh := thenm W S_ X h b in let ah := thenm W S_ X h a in
  let Q := gen (pull_sg E W X p bh) in let M := P 0 in let N := Q 0 in
  let k := pullback_source_map E S_ X p b W h in
  let z := thenm M E X (P 1) p in let z' := thenm N E X (Q 1) p in
  let target := thenm M S_ X (P 2) a in let target' := thenm N W X (Q 2) ah in
  let old_l := thenm N M X k z in let old_r := thenm N M X k target in
  let phi := full_star_comma_point_arrow v s M S_ X (P 2) z b a (P 3) r in
  let restricted := prefix_oriented v s N M X k z target phi in
  let rho := prefix_oriented v s W S_ X h b a r in
  let answer := full_star_comma_point_arrow v s N W X (Q 2) z' bh ah (Q 3) rho in
  let '(bZ, bX, path) := transport_source_arrow_path v s E X p S_ a b r W h in
  let gp := move_oriented v s N X old_l old_r z' target'
    (reverse_map_equality N X old_l z' bZ) (reverse_map_equality N X old_r target' bX) restricted in
  derivable Σ (j_tm Γ bZ (eqm N X old_l z')) /\
  derivable Σ (j_tm Γ bX (eqm N X old_r target')) /\
  derivable Σ (j_tm Γ path (eqT (arrv v s N X z' target') gp answer)).
Proof.
  intros checked E_type X_type S_type W_type p_type a_type b_type h_type r_type
    P bh ah Q M N k z z' target target' old_l old_r phi restricted rho answer.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as bh_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type a_type) as ah_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_total.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_total.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type)
    as [M_base M_square].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type)
    as [N_base N_square].
  pose proof (full_star_source_change_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type b_type h_type) as source.
  apply Forall_cons_iff in source as [k_type source].
  apply Forall_cons_iff in source as [eb_type source].
  apply Forall_cons_iff in source as [db_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type E_type X_type M_total p_type) as z_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type E_type X_type N_total p_type) as z'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type S_type X_type M_base a_type) as target_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type N_base ah_type) as target'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type z_type) as old_l_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type target_type) as old_r_type.
  pose proof (full_star_source_square_total_typed _ _ _ _ _ _ _ _ _ _ _ checked N_type M_type E_type X_type
    k_type M_total N_total p_type eb_type) as bZ_type.
  pose proof (full_star_target_projection_typed _ _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type a_type b_type h_type) as bX_type.
  set (q := thenm N W S_ (Q 2) h).
  set (mid_r := thenm N S_ X q a).
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type S_type N_base h_type) as q_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type S_type X_type q_type a_type) as mid_r_type.
  pose proof (full_star_source_square_total_typed _ _ _ _ _ _ _ _ _ _ _ checked N_type M_type S_type X_type
    k_type M_base q_type a_type db_type) as r0_type.
  pose proof (full_star_association_directions_typed _ _ _ _ _ _ _ _ _ N_type W_type S_type X_type
    N_base h_type a_type) as s0_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked s0_comparison)) as s0_shape.
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ s0_shape) as [_ [s0_type _]].
  assert (r0_typed : derivable Σ (j_tm Γ (base_end N M S_ X k (P 2) q
    (pullback_source_base_comparison E S_ X p b W h) a) (eqm N X old_r mid_r))) by exact r0_type.
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s M S_ X (P 2) z b a (P 3) r
    M_type S_type X_type M_base z_type b_type a_type M_square r_type) as phi_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s N M X k z target phi
    checked N_type M_type X_type k_type z_type target_type phi_type) as restricted_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W S_ X h b a r
    checked W_type S_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s N W X (Q 2) z' bh ah (Q 3) rho
    N_type W_type X_type N_base z'_type bh_type ah_type N_square rho_type) as answer_type.
  pose proof (full_star_actual_source_square_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type b_type h_type) as square_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked square_comparison)) as square_shape.
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ square_shape)
    as [_ [rebased_square_type [canonical_square_type _]]].
  set (bZ := source_square_total_beta N M E X k (P 1) (Q 1) p
    (pullback_source_total_comparison E S_ X p b W h)).
  set (bX := source_change_last_endpoint E X p S_ a b W h).
  set (r0 := base_end N M S_ X k (P 2) q (pullback_source_base_comparison E S_ X p b W h) a).
  set (s0 := assoc N W S_ X (Q 2) h a).
  set (square := changed_source_square N M S_ X k (P 2) b z (P 3) q
    (pullback_source_base_comparison E S_ X p b W h) z' bZ).
  set (sq' := hd (var 0) (pullback_source_args E S_ X p b W h)).
  set (from_square := full_star_comma_point_arrow v s N S_ X q z' b a square r).
  set (canonical := full_star_comma_point_arrow v s N S_ X q z' b a sq' r).
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s N S_ X q z' b a square r
    N_type S_type X_type q_type z'_type b_type a_type rebased_square_type r_type) as from_square_type.
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s N S_ X q z' b a sq' r
    N_type S_type X_type q_type z'_type b_type a_type canonical_square_type r_type) as canonical_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ N_type X_type old_l_type z'_type bZ_type) as source_inv.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ N_type X_type old_r_type mid_r_type r0_typed) as mid_inv.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ N_type X_type old_r_type target'_type bX_type) as target_inv.
  set (mid := move_oriented v s N X old_l old_r z' mid_r
    (reverse_map_equality N X old_l z' bZ) (reverse_map_equality N X old_r mid_r r0) restricted).
  set (gp := move_oriented v s N X old_l old_r z' target'
    (reverse_map_equality N X old_l z' bZ) (reverse_map_equality N X old_r target' bX) restricted).
  assert (mid_type : derivable Σ (j_tm Γ mid (arrv v s N X z' mid_r)))
    by exact (full_star_move_oriented_typed _ _ v s _ _ _ _ _ _ _ _ _ N_type X_type old_l_type
      old_r_type z'_type mid_r_type source_inv mid_inv restricted_type).
  assert (gp_type : derivable Σ (j_tm Γ gp (arrv v s N X z' target')))
    by exact (full_star_move_oriented_typed _ _ v s _ _ _ _ _ _ _ _ _ N_type X_type old_l_type
      old_r_type z'_type target'_type source_inv target_inv restricted_type).
  assert (refl_type : derivable Σ (j_tm Γ (reflT (maps [N] X) z') (eqm N X z' z'))).
  { apply (refl_at_typed Σ Γ 1 (maps [N] X) z' z').
    change (derivable Σ (j_ty Γ (eqT (maps [N] X) z' z'))).
    apply equality_type_formation_at_last_gap; try exact z'_type.
    apply maps_formation_iff. split; [exact (Presupposition.term_context _ _ _ _ N_type)|].
    split; [exact X_type|now constructor]. }
  set (move_out := move_oriented v s N X z' mid_r z' target' (reflT (maps [N] X) z') s0).
  assert (moves : forall t, derivable Σ (j_tm Γ t (arrv v s N X z' mid_r)) ->
    derivable Σ (j_tm Γ (move_out t) (arrv v s N X z' target'))).
  { intros t t_type. exact (full_star_move_oriented_typed Σ Γ v s N X z' mid_r z' target' _ s0 t
      N_type X_type z'_type mid_r_type z'_type target'_type refl_type s0_type t_type). }
  pose proof (full_star_endpoint_motion_typed Σ Γ v s N X old_l old_r z' mid_r target' bZ r0 s0 restricted
    N_type X_type old_l_type old_r_type z'_type mid_r_type target'_type bZ_type r0_typed s0_type restricted_type) as e01.
  pose proof (full_star_change_source_typed Σ Γ v s N M S_ X k (P 2) b a z (P 3) r q
    (pullback_source_base_comparison E S_ X p b W h) z' bZ N_type M_type S_type X_type
    k_type M_base b_type a_type z_type M_square r_type q_type db_type z'_type bZ_type) as rebase.
  pose proof (full_star_motion_congruence_typed Σ Γ v s N X z' mid_r target' s0 mid from_square _
    checked N_type X_type z'_type mid_r_type target'_type s0_type mid_type from_square_type rebase) as e12.
  pose proof (full_star_comma_square_congruence_typed Σ Γ v s N S_ X q z' b a square sq' r _
    checked N_type S_type X_type q_type z'_type b_type a_type rebased_square_type canonical_square_type
    r_type square_comparison) as square_change.
  pose proof (full_star_motion_congruence_typed Σ Γ v s N X z' mid_r target' s0 from_square canonical _
    checked N_type X_type z'_type mid_r_type target'_type s0_type from_square_type canonical_type square_change) as e23.
  pose proof (full_star_composite_source_typed Σ Γ v s N W S_ X (Q 2) h b a z' (Q 3) r
    N_type W_type S_type X_type N_base h_type b_type a_type z'_type N_square r_type) as e34.
  exact (conj bZ_type (conj bX_type
    (full_star_directed_chain_typed Σ Γ v s N X z' target' gp (move_out mid)
      (move_out from_square) (move_out canonical) answer _ _ _ _
      checked N_type X_type z'_type target'_type gp_type (moves _ mid_type) (moves _ from_square_type)
      (moves _ canonical_type) answer_type e01 e12 e23 e34))).
Qed.
