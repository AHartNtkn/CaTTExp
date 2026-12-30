(* A reflexivity coherence uses two generic declarations per face. Its rank
   is bounded before the raw boundary terms are put in its arguments. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank TransportBoundaryRank.

Local Lemma generic_face_context_rank cost g H G :
  length (inputs G) <= g -> dim G <= g -> dim H <= g -> hom_parts_rank cost 1 G ->
  context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H))) <=
  2*g*(4*g+3).
Proof.
  intros arity degree outer parts.
  assert (face_type : forall i, type_rank cost (ty_of (upto i G)) <= 4*g+2).
  { intro i.
    pose proof (hom_type_rank_bound cost g 1 (upto i G) (Nat.le_refl 1)
      ltac:(now rewrite PostcomposeRank.upto_arity) ltac:(pose proof (PostcomposeRank.upto_dim G i); lia)
      (PostcomposeRank.upto_parts_rank cost 1 G i parts)) as bound. lia. }
  assert (num : forall ids : list nat,
    context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ids) <= length ids*(2*(4*g+3))).
  { induction ids as [|i ids IH]; [reflexivity|].
    change (S (type_rank cost (ty_of (upto i G))) +
      (S (type_rank cost (ty_of (upto i G))) +
        context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ids)) <=
      (2*(4*g+3)) + length ids*(2*(4*g+3))).
    specialize (face_type i). lia. }
  specialize (num (seq 0 (dim H))). rewrite length_seq in num. nia.
Qed.

Lemma reflexivity_on_hom_rank cost g n H t :
  1 <= n -> length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost n H -> term_rank cost t <= n ->
  term_rank cost (refl H t) <= 64 * S g * S g * n.
Proof.
  intros positive arity degree parts t_small.
  pose proof (generic_hom_parts_rank cost 0 H) as (arity_G & degree_G & pieces_G).
  set (G := generic 0 H) in *.
  assert (generic_type : type_rank cost (ty_of G) <= 4*g+2).
  { pose proof (hom_type_rank_bound cost g 1 G (Nat.le_refl 1) ltac:(lia) ltac:(lia) pieces_G). lia. }
  pose proof (generic_face_context_rank cost g H G ltac:(lia) ltac:(lia) degree pieces_G) as faces_small.
  assert (generic_ctx_small : context_rank cost (generic_ctx 0 H) <= 2*(S g)+2*g*(4*g+3)).
  { assert (append : forall D E, context_rank cost (D++E) = context_rank cost D + context_rank cost E)
      by (intros; unfold context_rank; apply sum_sizes_app).
    unfold generic_ctx, generic_faces. fold G. rewrite append.
    destruct (base_of H) as [[Xs Z]|] eqn:base.
    - change (sum_sizes (fun A => S (type_rank cost A)) (repeat star (S (length Xs))) +
        context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H))) <=
        2*(S g)+2*g*(4*g+3)).
      rewrite PostcomposeRank.sum_sizes_repeat.
      change (S (length Xs)*2 + context_rank cost
        (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H))) <=
        2*(S g)+2*g*(4*g+3)). unfold inputs in arity. rewrite base in arity. lia.
    - change (0 + context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)])
        (seq 0 (dim H))) <= 2*(S g)+2*g*(4*g+3)). lia. }
  assert (slots : shape_size H <= 3*g+1).
  { unfold shape_size, inputs in *. destruct (base_of H) as [[Xs Z]|]; lia. }
  pose proof (transport_boundary_arguments_rank cost n H [] t parts (Forall_nil _) t_small) as actual.
  unfold transport_boundary_arguments in actual. apply Forall_app in actual as [real_boundary _].
  pose proof (PostcomposeRank.sum_sizes_upper _ _ _ real_boundary) as real_rank.
  rewrite TransportBoundaryRank.shape_slots in real_rank.
  unfold refl, over_generic. fold G. eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
  unfold context_rank, arguments_rank. rewrite !sum_sizes_app.
  change (3 + (context_rank cost (generic_ctx 0 H) + (S (type_rank cost (ty_of G)) + 0)) +
    (1 + type_rank cost (ty_of G) + 1 + 1) + (sum_sizes (term_rank cost) (shape_args H) + (term_rank cost t+0))
    <= 64*S g*S g*n).
  nia.
Qed.

Local Lemma type_geometry_weight cost A : type_geometry A <= type_rank cost A.
Proof.
  assert (positive : forall t, 1 <= term_rank cost t) by (destruct t; cbn [term_rank]; lia).
  assert (list_weight : forall xs, length xs <= sum_sizes (term_rank cost) xs).
  { induction xs as [|x xs IH]; [reflexivity|].
    change (S (length xs) <= term_rank cost x + sum_sizes (term_rank cost) xs).
    specialize (positive x). lia. }
  induction A as [|Xs Z|k g A IH t u]; [reflexivity| |cbn [type_geometry type_rank]; lia].
  specialize (list_weight Xs). cbn [type_geometry type_rank]. lia.
Qed.

Lemma view_geometry_budget cost n A : type_rank cost A <= n ->
  length (inputs (view A)) <= n /\ dim (view A) <= n /\ hom_parts_rank cost n (view A).
Proof.
  intro smaller. pose proof (type_geometry_weight cost A) as geometry. rewrite view_geometry_rank in geometry.
  split; [lia|split; [lia|]]. eapply hom_parts_rank_monotone; [exact smaller|apply view_parts_rank].
Qed.

Lemma reflexivity_on_view_rank cost n A t :
  1 <= n -> type_rank cost A <= n -> term_rank cost t <= n ->
  term_rank cost (refl (view A) t) <= 64 * S n * S n * n.
Proof.
  intros positive A_small t_small. destruct (view_geometry_budget cost n A A_small) as (arity & degree & parts).
  now apply reflexivity_on_hom_rank.
Qed.

Lemma reflexivity_type_rank cost n A t :
  1 <= n -> type_rank cost A <= n -> term_rank cost t <= n ->
  term_rank cost (reflT A t) <= 64 * S n * S n * n.
Proof.
  intros positive A_small t_small. destruct (view_geometry_budget cost n A A_small) as (arity & degree & parts).
  unfold reflT. apply reflexivity_on_hom_rank; [exact positive| | | |exact t_small].
  all: unfold last_gap; destruct (faces (view A)); assumption.
Qed.
