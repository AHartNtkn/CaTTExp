(* The context and the displayed arguments of a numbered cell boundary. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank
  TransportBoundaryRank ReflexivityRank.

Definition hom_extent g H : Prop := length (inputs H) <= g /\ dim H <= g.

Definition bounded_cell cost g n c : Prop :=
  hom_extent g (hom_of c) /\ hom_parts_rank cost n (hom_of c) /\ term_rank cost (term c) <= n.

Lemma hom_extent_monotone a b H : a <= b -> hom_extent a H -> hom_extent b H.
Proof. unfold hom_extent. lia. Qed.

Lemma bounded_cell_monotone cost a b n m c :
  a <= b -> n <= m -> bounded_cell cost a n c -> bounded_cell cost b m c.
Proof.
  intros geometry rank (shape & parts & body).
  split; [now apply hom_extent_monotone with (a := a)|].
  split; [now apply hom_parts_rank_monotone with (a := n)|lia].
Qed.

Lemma upto_extent g H i : hom_extent g H -> hom_extent g (upto i H).
Proof.
  intros (arity & degree). split.
  - now rewrite PostcomposeRank.upto_arity.
  - pose proof (PostcomposeRank.upto_dim H i). lia.
Qed.

Lemma boundary_end_ranks cost n H i :
  1 <= n -> hom_parts_rank cost n H ->
  term_rank cost (src H i) <= n /\ term_rank cost (tgt H i) <= n.
Proof.
  intros positive (_ & _ & boundary). unfold src, tgt.
  destruct (Nat.lt_ge_cases i (length (faces H))) as [inside|outside].
  - pose proof (nth_In (faces H) dface inside) as selected.
    rewrite Forall_forall in boundary. specialize (boundary _ selected).
    now destruct (nth i (faces H) dface) as [[k s] t].
  - rewrite nth_overflow by exact outside. split; exact positive.
Qed.

Lemma bounded_face cost g n H side i :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  bounded_cell cost g n (face side i H).
Proof.
  intros positive shape parts. unfold bounded_cell, face. cbn [hom_of term].
  split; [now apply upto_extent|]. split; [now apply PostcomposeRank.upto_parts_rank|].
  destruct (boundary_end_ranks cost n H i positive parts). now destruct side.
Qed.

Lemma with_face_extent g H k a b : hom_extent g H -> hom_extent (S g) (with_face H k a b).
Proof.
  intros (arity & degree). split.
  - change (length (inputs H) <= S g). lia.
  - change (length (faces H ++ [(k,a,b)]) <= S g).
    unfold dim in degree. rewrite length_app. cbn [length]. lia.
Qed.

Lemma with_face_parts_rank cost n H k a b :
  hom_parts_rank cost n H -> term_rank cost a <= n -> term_rank cost b <= n ->
  hom_parts_rank cost n (with_face H k a b).
Proof.
  intros (ins & out & fs) a_small b_small. split; [exact ins|].
  split; [exact out|]. cbn [with_face faces].
  apply Forall_app. split; [exact fs|]. repeat constructor; assumption.
Qed.

Lemma generic_boundary_rank cost g o H :
  hom_extent g H -> hom_extent g (generic o H) /\ hom_parts_rank cost 1 (generic o H).
Proof.
  intros (arity & degree).
  destruct (generic_hom_parts_rank cost o H) as (same_arity & same_degree & parts).
  split; [split; lia|exact parts].
Qed.

Lemma ranked_hom_type cost g n H :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  type_rank cost (ty_of H) <= (4*g+2)*n.
Proof.
  intros positive (arity & degree) parts.
  pose proof (hom_type_rank_bound cost g n H positive arity degree parts). nia.
Qed.

Lemma generic_context_rank cost g o H :
  hom_extent g H -> context_rank cost (generic_ctx o H) <= 2*(S g)+2*g*(4*g+3).
Proof.
  intros shape. destruct shape as (arity & degree).
  destruct (generic_boundary_rank cost g o H (conj arity degree)) as ((generic_arity & generic_degree) & parts).
  pose proof (ReflexivityRank.generic_face_context_rank cost g H (generic o H)
    generic_arity generic_degree degree parts) as faces_small.
  unfold generic_ctx, generic_faces, context_rank. rewrite sum_sizes_app.
  destruct (base_of H) as [[Xs Z]|] eqn:base.
  - rewrite PostcomposeRank.sum_sizes_repeat.
    unfold inputs in arity. rewrite base in arity.
    change (S (length Xs)*2 + context_rank cost
      (flat_map (fun i => [ty_of (upto i (generic o H)); ty_of (upto i (generic o H))]) (seq 0 (dim H))) <=
      2*(S g)+2*g*(4*g+3)). lia.
  - change (0 + context_rank cost
      (flat_map (fun i => [ty_of (upto i (generic o H)); ty_of (upto i (generic o H))]) (seq 0 (dim H))) <=
      2*(S g)+2*g*(4*g+3)). lia.
Qed.

Lemma shape_arguments_rank cost g n H :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  arguments_rank cost (shape_args H) <= (3*g+1)*n.
Proof.
  intros positive (arity & degree) parts.
  pose proof (transport_boundary_arguments_rank cost n H [] (var 0) parts (Forall_nil _) positive) as all_parts.
  unfold transport_boundary_arguments in all_parts. apply Forall_app in all_parts as [actual _].
  pose proof (PostcomposeRank.sum_sizes_upper _ _ _ actual) as counted.
  rewrite TransportBoundaryRank.shape_slots in counted.
  unfold shape_size, inputs in *. destruct (base_of H) as [[Xs Z]|]; unfold arguments_rank; nia.
Qed.

(* A coherence pays for fixed overhead, a generated type, and its raw
   arguments separately. Only the last part scales with raw operands. *)
Lemma scaled_coherence_budget fixed model arguments b n cap :
  1 <= n -> fixed + model + arguments <= cap ->
  fixed + model*b + arguments*n <= cap*(1+b)*n.
Proof.
  intros positive room. rewrite <- Nat.mul_assoc.
  set (scale := (1+b)*n).
  assert (model_scale : b <= scale) by (unfold scale; nia).
  assert (argument_scale : n <= scale) by (unfold scale; nia).
  eapply Nat.le_trans with ((fixed+model+arguments)*scale).
  - rewrite !Nat.mul_add_distr_r. apply Nat.add_le_mono.
    + apply Nat.add_le_mono.
      * rewrite <- Nat.mul_1_r at 1. apply Nat.mul_le_mono_l. lia.
      * now apply Nat.mul_le_mono_l.
    + now apply Nat.mul_le_mono_l.
  - now apply Nat.mul_le_mono_r.
Qed.
