(* The S178 move coherence adds its two numbered endpoints and the
   two comparisons with the original cylinder's endpoints. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank
  ArrowBoundaryRank ArrowEndpointRank SignatureRuleRank ArrowFuel.

Definition arrow_move_context_limit g :=
  (2*S g+2*g*(4*g+3)) + (4*g+3) + 20 +
    (4*(4*g+2)+2) * endpoint_multiplier g (2+g).

Local Lemma arrow_move_suffix_rank cost G A D a b ob l r gap x y :
  context_rank cost
    [G; maps [] (var ob); maps [] (var ob);
      cell To 0 (maps [] (var ob)) (var l) (var r);
      A; cell Eq gap A a (var x);
      D; cell Eq gap D b (var y)] =
    type_rank cost G + 2*type_rank cost A + 2*type_rank cost D +
      term_rank cost a + term_rank cost b + 21.
Proof. cbn [context_rank sum_sizes fold_right type_rank term_rank]. lia. Qed.

Lemma arrow_move_context_rank cost g H :
  hom_extent g H -> context_rank cost (arrow_move_telescope H) <= arrow_move_context_limit g.
Proof.
  intro H_shape.
  set (G := generic 0 H). set (J := arrow_move_slot H). set (o := shape_size H).
  set (X := Cel G (var o)).
  set (A := end_hom J false G). set (D := end_hom J true G).
  set (a := term (at_end J false X)). set (b := term (at_end J true X)).
  set (E := endpoint_multiplier g (2+g)).
  destruct (generic_boundary_rank cost g 0 H H_shape) as (G_shape & G_parts).
  fold G in G_shape, G_parts.
  assert (model : bounded_cell cost g 1 X) by exact (conj G_shape (conj G_parts (Nat.le_refl 1))).
  destruct (at_end_cell_rank cost g 1 J false X (Nat.le_refl 1) model (Nat.le_refl 1))
    as (A_shape & A_parts & a_small).
  destruct (at_end_cell_rank cost g 1 J true X (Nat.le_refl 1) model (Nat.le_refl 1))
    as (D_shape & D_parts & b_small).
  unfold X in A_shape, A_parts, D_shape, D_parts.
  rewrite at_end_hom_independent in A_shape, A_parts, D_shape, D_parts.
  fold A in A_shape, A_parts. fold D in D_shape, D_parts.
  rewrite !Nat.mul_1_r in A_parts, D_parts, a_small, b_small.
  change (hom_parts_rank cost E A) in A_parts. change (hom_parts_rank cost E D) in D_parts.
  change (term_rank cost a <= E) in a_small. change (term_rank cost b <= E) in b_small.
  assert (E_positive : 1 <= E) by (unfold E; apply endpoint_multiplier_positive).
  pose proof (ranked_hom_type cost g E A E_positive A_shape A_parts) as A_rank.
  pose proof (ranked_hom_type cost g E D E_positive D_shape D_parts) as D_rank.
  pose proof (ranked_hom_type cost g 1 G (Nat.le_refl 1) G_shape G_parts) as G_rank.
  rewrite Nat.mul_1_r in G_rank.
  pose proof (generic_context_rank cost g 0 H H_shape) as locals.
  unfold arrow_move_telescope at 1. cbv zeta.
  rewrite SignatureRuleRank.context_rank_app.
  cbn [arrow_move_slot I_ob I_0 I_1].
  rewrite arrow_move_suffix_rank.
  change (context_rank cost (generic_ctx 0 H) +
    (type_rank cost (ty_of G) + 2*type_rank cost (ty_of A) + 2*type_rank cost (ty_of D) +
      term_rank cost a + term_rank cost b + 21) <= arrow_move_context_limit g).
  unfold arrow_move_context_limit. fold E.
  rewrite (Nat.mul_add_distr_r (4*(4*g+2)) 2 E), <- Nat.mul_assoc. lia.
Qed.

Lemma higher_arrow_move_rank_from_type cost g n I c p k0 q k1 :
  1 <= n -> bounded_cell cost g n c ->
  term_rank cost (I_0 I) <= n -> term_rank cost (I_1 I) <= n -> term_rank cost (I_i I) <= n ->
  term_rank cost p <= n -> term_rank cost q <= n -> term_rank cost k0 <= n -> term_rank cost k1 <= n ->
  term_rank cost (mv_higher I c p k0 q k1) <=
    3 + arrow_move_context_limit g + type_rank cost (arrow_move_type (hom_of c)) + (3*g+9)*n.
Proof.
  intros positive (shape & parts & body) i0 i1 ii p_small q_small k0_small k1_small.
  pose proof (arrow_move_context_rank cost g _ shape) as locals.
  pose proof (shape_arguments_rank cost g n _ positive shape parts) as boundary.
  unfold mv_higher. cbv zeta.
  eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
  unfold arguments_rank. rewrite sum_sizes_app. fold (arguments_rank cost (shape_args (hom_of c))).
  change (3 + context_rank cost (arrow_move_telescope (hom_of c)) +
    type_rank cost (arrow_move_type (hom_of c)) +
    (arguments_rank cost (shape_args (hom_of c)) + (term_rank cost (term c) + (term_rank cost (I_0 I) +
      (term_rank cost (I_1 I) + (term_rank cost (I_i I) + (term_rank cost p +
       (term_rank cost k0 + (term_rank cost q + (term_rank cost k1 + 0))))))))) <=
    3 + arrow_move_context_limit g + type_rank cost (arrow_move_type (hom_of c)) + (3*g+9)*n).
  replace (3*g+9) with ((3*g+1)+8) by lia. rewrite Nat.mul_add_distr_r. lia.
Qed.
