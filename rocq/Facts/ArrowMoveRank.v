(* The canonical higher move has one numbered coherence. The endpoint
   and cylinder bounds pay for its context and constructed type. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank ArrowBoundaryRank
  ArrowEndpointRank ArrowTensorRank ArrowMoveContextRank SignatureRuleRank.

Lemma free_arrow_slot_rank cost n gap :
  16 <= n -> ArrowTensorRank.ranked_arrow_slot cost n (the_I gap).
Proof.
  intro enough. change (16 <= n /\ 16 <= n /\ 16 <= n). now repeat split.
Qed.

Local Lemma higher_arrow_move_rank cost g n I c p k0 q k1 :
  1 <= n -> ArrowTensorRank.ranked_arrow_slot cost n I -> bounded_cell cost g n c ->
  term_rank cost p <= n -> term_rank cost q <= n -> term_rank cost k0 <= n -> term_rank cost k1 <= n ->
  term_rank cost (mv_higher I c p k0 q k1) <= arrow_move_multiplier g*n.
Proof.
  intros positive slot ranked p_small q_small k0_small k1_small.
  destruct slot as (i0_small & i1_small & ii_small).
  pose proof (higher_arrow_move_rank_from_type cost g n I c p k0 q k1 positive ranked
    i0_small i1_small ii_small p_small q_small k0_small k1_small) as move.
  set (H := hom_of c) in *.
  set (G := generic 0 H).
  set (J := arrow_move_slot H).
  set (o := shape_size H).
  set (K := tens J G (var (4+o)) (var (6+o))).
  set (E := cylinder_endpoint_multiplier g).
  set (T := arrow_cylinder_multiplier g).
  destruct (generic_boundary_rank cost g 0 H (Logic.proj1 ranked)) as (G_shape & G_parts).
  fold G in G_shape, G_parts.
  assert (J_slot : ArrowTensorRank.ranked_arrow_slot cost 1 J) by now repeat split.
  destruct (tens_boundary_rank cost g 1 J G (var (4+o)) (var (6+o)) (Nat.le_refl 1)
    J_slot G_shape G_parts (Nat.le_refl 1) (Nat.le_refl 1)) as [K_arity [K_degree K_parts]].
  fold K T in K_arity, K_degree, K_parts. rewrite Nat.mul_1_r in K_parts.
  assert (K_shape : hom_extent (S g) K) by (destruct G_shape; split; lia).
  assert (T_positive : 1 <= T) by (unfold T, arrow_cylinder_multiplier; apply ArrowTensorRank.cylinder_multiplier_positive).
  pose proof (ranked_hom_type cost (S g) T K T_positive K_shape K_parts) as K_rank.
  change (type_rank cost (arrow_move_type H) <= (4*S g+2)*T) in K_rank.
  set (fixed := 3 + (2*S g+2*g*(4*g+3)) + (4*g+3) + 20).
  set (end_weight := 4*(4*g+2)+2).
  set (cylinder_weight := 4*S g+2).
  change (term_rank cost (mv_higher I c p k0 q k1) <=
    fixed + end_weight*E + type_rank cost (arrow_move_type H) + (3*g+9)*n) in move.
  assert (move_model : end_weight*E + cylinder_weight*T <= (end_weight+cylinder_weight)*(E+T)).
  { rewrite !Nat.mul_add_distr_r, !Nat.mul_add_distr_l. lia. }
  fold cylinder_weight in K_rank.
  eapply Nat.le_trans with (fixed + (end_weight+cylinder_weight)*(E+T) + (3*g+9)*n).
  - lia.
  - unfold arrow_move_multiplier. fold E T.
    replace (1+E+T) with (1+(E+T)) by lia.
    apply scaled_coherence_budget; [exact positive|].
    assert (coefficients : forall width,
      3 + (2*S width+2*width*(4*width+3)) + (4*width+3) + 20 +
        (4*(4*width+2)+2+(4*S width+2)) + (3*width+9) <= 128*S width*S width).
    { intro width. clear -width. nia. }
    exact (coefficients g).
Qed.

Local Lemma zero_move_suffix_rank cost G L g k o :
  context_rank cost [G; G; cell Eq k L (var o) (var (o+1)); G; G;
    cell Eq k L (var (o+3)) (var (o+4)); cell To g G (var o) (var (o+3))] =
    5*type_rank cost G + 2*type_rank cost L + 16.
Proof. cbn [context_rank sum_sizes fold_right type_rank term_rank]. lia. Qed.

Local Lemma zero_arrow_move_rank cost g n I c p k0 q k1 :
  16 <= n -> ArrowTensorRank.ranked_arrow_slot cost n I -> bounded_cell cost g n c ->
  term_rank cost p <= n -> term_rank cost q <= n -> term_rank cost k0 <= n -> term_rank cost k1 <= n ->
  faces (hom_of c) = [] ->
  term_rank cost (arrow_move I c p k0 q k1) <= arrow_move_multiplier g*n.
Proof.
  intros enough slot c_rank p_small q_small k0_small k1_small empty.
  assert (positive : 1 <= n) by lia.
  set (H := hom_of c) in *.
  set (E := cylinder_endpoint_multiplier g). set (T := arrow_cylinder_multiplier g).
  set (a := term (at_end I false c)). set (b := term (at_end I true c)).
  set (m := term (at_arrow I c)).
  destruct (at_end_cell_rank cost g n I false c positive c_rank (Logic.proj1 slot)) as [_ [_ a_small]].
  destruct (at_end_cell_rank cost g n I true c positive c_rank (Logic.proj1 (Logic.proj2 slot))) as [_ [_ b_small]].
  change (term_rank cost a <= E*n) in a_small.
  change (term_rank cost b <= E*n) in b_small.
  pose proof (at_arrow_term_rank cost g n I c positive slot c_rank) as m_small. fold m T in m_small.
  destruct c_rank as (H_shape & H_parts & c_small).
  set (A := hom_of (at_end (the_I (I_at I)) false (Cel H (var 0)))).
  assert (for_A : bounded_cell cost g n (Cel H (var 0))) by exact (conj H_shape (conj H_parts positive)).
  destruct (at_end_cell_rank cost g n (the_I (I_at I)) false (Cel H (var 0)) positive for_A
    (Logic.proj1 (free_arrow_slot_rank cost n (I_at I) enough))) as [A_shape [A_parts _]].
  fold A E in A_shape, A_parts.
  set (G := set_gap (I_at I) (generic 0 A)).
  set (L := set_gap (length (inputs A)) G). set (o := shape_size A).
  destruct (generic_boundary_rank cost g 0 A A_shape) as (generic_extent & generic_parts).
  pose proof (ranked_hom_type cost g 1 G (Nat.le_refl 1) generic_extent generic_parts) as G_rank.
  pose proof (ranked_hom_type cost g 1 L (Nat.le_refl 1) generic_extent generic_parts) as L_rank.
  pose proof (generic_context_rank cost g 0 A A_shape) as locals.
  assert (E_positive : 1 <= E) by (unfold E, cylinder_endpoint_multiplier; apply endpoint_multiplier_positive).
  assert (boundary_positive : 1 <= E*n) by nia.
  pose proof (shape_arguments_rank cost g (E*n) A boundary_positive A_shape A_parts) as boundary.
  unfold arrow_move. fold H. rewrite empty. unfold mv. rewrite empty.
  fold a b m A G L o.
  eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
  rewrite SignatureRuleRank.context_rank_app.
  unfold to_, eq_. rewrite zero_move_suffix_rank.
  unfold arguments_rank. rewrite sum_sizes_app.
  change (3 + (context_rank cost (generic_ctx 0 A) +
      (5*type_rank cost (ty_of G) + 2*type_rank cost (ty_of L) + 16)) +
      (1+type_rank cost (ty_of G)+1+1) +
      (arguments_rank cost (shape_args A) + (term_rank cost a + (term_rank cost p + (term_rank cost k0 +
        (term_rank cost b + (term_rank cost q + (term_rank cost k1 + (term_rank cost m + 0)))))))) <=
      arrow_move_multiplier g*n).
  set (amount := (1+E+T)*n).
  assert (enough_for_ends : E*n <= amount).
  { unfold amount. apply Nat.mul_le_mono_r. lia. }
  assert (enough_for_cylinder : T*n <= amount).
  { unfold amount. apply Nat.mul_le_mono_r. lia. }
  assert (enough_for_arguments : n <= amount).
  { unfold amount. rewrite <- Nat.mul_1_l at 1. apply Nat.mul_le_mono_r. lia. }
  assert (boundary_amount : arguments_rank cost (shape_args A) <= (3*g+1)*amount).
  { eapply Nat.le_trans; [exact boundary|now apply Nat.mul_le_mono_l]. }
  assert (all_arguments : arguments_rank cost (shape_args A) + (term_rank cost a +
    (term_rank cost p + (term_rank cost k0 + (term_rank cost b + (term_rank cost q +
     (term_rank cost k1 + (term_rank cost m + 0))))))) <= (3*g+8)*amount).
  { replace (3*g+8) with ((3*g+1)+7) by lia. rewrite Nat.mul_add_distr_r. lia. }
  set (fixed := 3+(2*S g+2*g*(4*g+3))+4*(4*g+3)+3*(4*g+6)+(4*g+5)).
  eapply Nat.le_trans with (fixed + (3*g+8)*amount).
  - unfold fixed. rewrite Nat.mul_1_r in G_rank, L_rank. lia.
  - unfold arrow_move_multiplier. fold E T. rewrite <- Nat.mul_assoc. fold amount.
    eapply Nat.le_trans with ((fixed+(3*g+8))*amount).
    + rewrite Nat.mul_add_distr_r.
      assert (one : 1 <= amount) by lia.
      assert (fixed_room : fixed <= fixed*amount).
      { rewrite <- Nat.mul_1_r at 1. now apply Nat.mul_le_mono_l. }
      lia.
    + apply Nat.mul_le_mono_r.
      assert (coefficients : forall width,
        3+(2*S width+2*width*(4*width+3))+4*(4*width+3)+3*(4*width+6)+(4*width+5) +
          (3*width+8) <= 128*S width*S width).
      { intro width. clear -width. nia. }
      exact (coefficients g).
Qed.

Lemma arrow_move_term_rank cost g n I c p k0 q k1 :
  16 <= n -> ArrowTensorRank.ranked_arrow_slot cost n I -> bounded_cell cost g n c ->
  term_rank cost p <= n -> term_rank cost q <= n -> term_rank cost k0 <= n -> term_rank cost k1 <= n ->
  term_rank cost (arrow_move I c p k0 q k1) <= arrow_move_multiplier g*n.
Proof.
  intros enough slot ranked p_small q_small k0_small k1_small.
  destruct (faces (hom_of c)) eqn:boundary.
  - now apply zero_arrow_move_rank.
  - unfold arrow_move. rewrite boundary. apply higher_arrow_move_rank; try assumption; lia.
Qed.
