(* The comparison cylinders compose arbitrary cells. The generic comparison
   may add a face, so its recursive reserve also allows one extra slot. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank ArrowBoundaryRank SignatureRuleRank.

Lemma composition_seed_positive g : 1 <= composition_seed g.
Proof. unfold composition_seed. nia. Qed.

Lemma composition_multiplier_positive g fuel : 1 <= composition_multiplier g fuel.
Proof.
  destruct fuel; [reflexivity|]. cbn [composition_multiplier].
  pose proof (composition_seed_positive g). nia.
Qed.

Local Lemma replaced_extent H m low up :
  length (inputs (replace_faces m H low up)) = length (inputs H) /\
  dim (replace_faces m H low up) = dim H.
Proof.
  split; [reflexivity|].
  unfold replace_faces, dim. cbn [faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Lemma composition_extent fuel after m t f :
  length (inputs (hom_of (cmp_ fuel after m t f))) = length (inputs (hom_of t)) /\
  dim (hom_of (cmp_ fuel after m t f)) = dim (hom_of t).
Proof. destruct fuel; [now split|]. apply replaced_extent. Qed.

Local Lemma replaced_parts_rank cost n b H m low up :
  n <= b -> hom_parts_rank cost n H ->
  (let '(_, a, z) := low in term_rank cost a <= b /\ term_rank cost z <= b) ->
  (forall i t, term_rank cost t <= n -> term_rank cost (up i t) <= b) ->
  hom_parts_rank cost b (replace_faces m H low up).
Proof.
  intros below (ins & out & fs) low_rank raises.
  split.
  { change (Forall (fun t => term_rank cost t <= b) (inputs H)).
    eapply Forall_impl; [|exact ins]. intros t smaller. cbn beta in smaller. lia. }
  split.
  { change (term_rank cost (output H) <= b). lia. }
  cbn [replace_faces faces]. rewrite Forall_map. apply Forall_forall.
  intros [i [[k a] z]] listed. apply in_combine_r in listed.
  rewrite Forall_forall in fs. destruct (fs _ listed) as [a_small z_small].
  cbn [fst snd]. destruct (i <? m); [split; lia|].
  destruct (i =? m); [exact low_rank|]. split; now apply raises.
Qed.

Lemma composition_cell_rank cost fuel g n after m t f :
  1 <= n -> bounded_cell cost g n t -> bounded_cell cost g n f ->
  bounded_cell cost g (composition_multiplier g fuel * n) (cmp_ fuel after m t f).
Proof.
  revert g n after m t f. induction fuel as [|fuel IH]; intros g n after m t f positive t_rank f_rank.
  - change (bounded_cell cost g (1*n) t). now rewrite Nat.mul_1_l.
  - set (H := hom_of t) in *. set (B := composition_multiplier (S g) fuel).
    set (joined := fun H (f : cel) => replace_faces m H
      (let k := fst (fst (nth m (faces H) dface)) in
       if after then (k, src H m, tgt (hom_of f) m)
       else (k, src (hom_of f) m, tgt H m))
      (fun i x => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) x) f))).
    assert (B_positive : 1 <= B) by (unfold B; apply composition_multiplier_positive).
    assert (joined_bound : forall H f a, 1 <= a -> hom_extent g H -> hom_parts_rank cost a H ->
      bounded_cell cost (S g) a f -> hom_parts_rank cost (B*a) (joined H f)).
    { intros K u a a_positive shape parts u_rank. unfold joined.
      assert (increase : a <= B*a) by (rewrite <- Nat.mul_1_l at 1; now apply Nat.mul_le_mono_r).
      apply replaced_parts_rank with (n := a); [exact increase|exact parts| |].
      - destruct u_rank as (_ & u_parts & _).
        destruct (boundary_end_ranks cost a K m a_positive parts) as [k_first k_last].
        destruct (boundary_end_ranks cost a (hom_of u) m a_positive u_parts) as [u_first u_last].
        destruct (nth m (faces K) dface) as [[k x] y]. cbn [fst snd].
        destruct after; split; lia.
      - intros i x x_small.
        assert (small : bounded_cell cost (S g) a (Cel (upto i K) x)).
        { split; [apply upto_extent; eapply hom_extent_monotone; [|exact shape]; lia|].
          split; [now apply PostcomposeRank.upto_parts_rank|exact x_small]. }
        unfold cmp_face. destruct after; [|destruct (i =? S m)].
        all: solve [exact (Logic.proj2 (Logic.proj2 (IH (S g) a _ m _ _ a_positive small u_rank)))
          | exact (Logic.proj2 (Logic.proj2 (IH (S g) a _ m _ _ a_positive u_rank small)))]. }
    destruct t_rank as (H_shape & H_parts & t_small).
    assert (real_parts : hom_parts_rank cost (B*n) (joined H f)).
    { apply joined_bound; [exact positive|exact H_shape|exact H_parts|].
      eapply bounded_cell_monotone with (a := g) (n := n); [lia|apply Nat.le_refl|exact f_rank]. }
    unfold bounded_cell. split.
    { destruct (composition_extent (S fuel) after m t f) as [arity degree].
      unfold hom_extent in H_shape. split; [rewrite arity|rewrite degree]; apply H_shape. }
    split.
    { change (hom_parts_rank cost (composition_seed g*(1+B)*n) (joined H f)).
      eapply hom_parts_rank_monotone; [|exact real_parts].
      apply Nat.mul_le_mono_r. pose proof (composition_seed_positive g). nia. }
    set (G := generic 0 H).
    set (F := with_face (upto m G) (fst (fst (nth m (faces H) dface)))
      (if after then tgt G m else var (S (shape_size H)))
      (if after then var (S (shape_size H)) else src G m)).
    destruct (generic_boundary_rank cost g 0 H H_shape) as (G_shape & G_parts). fold G in G_shape, G_parts.
    pose proof (upto_extent g G m G_shape) as lower_shape.
    pose proof (PostcomposeRank.upto_parts_rank cost 1 G m G_parts) as lower_parts.
    assert (F_shape : hom_extent (S g) F) by (unfold F; now apply with_face_extent).
    assert (F_parts : hom_parts_rank cost 1 F).
    { unfold F. destruct (boundary_end_ranks cost 1 G m (Nat.le_refl 1) G_parts).
      apply with_face_parts_rank; [exact lower_parts| |]; destruct after; assumption || reflexivity. }
    assert (model_parts : hom_parts_rank cost B (joined G (Cel F (var (S (S (shape_size H))))))).
    { rewrite <- Nat.mul_1_r with (n := B). apply joined_bound;
      [reflexivity|exact G_shape|exact G_parts|].
      split; [exact F_shape|]. split; [exact F_parts|reflexivity]. }
    assert (model_shape : hom_extent g (joined G (Cel F (var (S (S (shape_size H))))))).
    { unfold joined, hom_extent. destruct G_shape as [arity degree]. split.
      - rewrite (Logic.proj1 (replaced_extent _ _ _ _)). exact arity.
      - rewrite (Logic.proj2 (replaced_extent _ _ _ _)). exact degree. }
    pose proof (ranked_hom_type cost g B _ B_positive model_shape model_parts) as model_type.
    pose proof (ranked_hom_type cost g 1 G (Nat.le_refl 1) G_shape G_parts) as whole_type.
    pose proof (ranked_hom_type cost g 1 (upto m G) (Nat.le_refl 1) lower_shape lower_parts) as lower_type.
    pose proof (ranked_hom_type cost (S g) 1 F (Nat.le_refl 1) F_shape F_parts) as face_type.
    pose proof (generic_context_rank cost g 0 H H_shape) as generic_context.
    pose proof (shape_arguments_rank cost g n H positive H_shape H_parts) as actual_boundary.
    destruct f_rank as (_ & f_parts & f_small).
    destruct (boundary_end_ranks cost n (hom_of f) m positive f_parts) as [f_first f_last].
    set (x := if after then tgt (hom_of f) m else src (hom_of f) m).
    assert (x_small : term_rank cost x <= n) by (unfold x; destruct after; assumption).
    change (term_rank cost (gencoh (generic_ctx 0 H ++ [ty_of G; ty_of (upto m G); ty_of F])
      (ty_of (joined G (Cel F (var (S (S (shape_size H)))))))
      (shape_args H ++ [term t; x; term f])) <= composition_seed g*(1+B)*n).
    eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
    rewrite SignatureRuleRank.context_rank_app.
    unfold arguments_rank. rewrite sum_sizes_app. fold (arguments_rank cost (shape_args H)).
    change (3 + (context_rank cost (generic_ctx 0 H) +
        (S (type_rank cost (ty_of G)) + (S (type_rank cost (ty_of (upto m G))) + (S (type_rank cost (ty_of F)) + 0)))) +
      type_rank cost (ty_of (joined G (Cel F (var (S (S (shape_size H))))))) +
      (arguments_rank cost (shape_args H) + (term_rank cost (term t) + (term_rank cost x + (term_rank cost (term f) + 0)))) <=
      composition_seed g*(1+B)*n).
    set (fixed := 3 + (2*S g+2*g*(4*g+3)) + 2*(4*g+3) + (4*S g+3)).
    assert (actual : arguments_rank cost (shape_args H) + (term_rank cost (term t) +
      (term_rank cost x + (term_rank cost (term f) + 0))) <= (3*g+4)*n).
    { replace (3*g+4) with ((3*g+1)+3) by lia. rewrite Nat.mul_add_distr_r. lia. }
    eapply Nat.le_trans with (fixed + (4*g+2)*B + (3*g+4)*n).
    + unfold fixed. lia.
    + apply scaled_coherence_budget; [exact positive|]. unfold fixed, composition_seed. nia.
Qed.
