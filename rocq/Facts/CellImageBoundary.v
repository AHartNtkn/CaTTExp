(* Combining preservation of the generator conditions with preservation
   of the signed boundary equation. *)
From Stdlib Require Import Lists.List ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots CoherenceDomain GraftBoundary ImageBoundary ImageNodeBoundary
  PlanarCellImage SimultaneousWhiskGeneratorZero.
From CaTTExp.FreeStructure Require Import DirectedComplex.
Import ListNotations.

Theorem image_is_cell D xs E ys rho v g ins out n a b z :
  generator_image_assignment D xs E ys rho v ->
  (forall G, In G z -> image_generator_boundary D E v G) ->
  (forall X, In X xs -> In (rho X) ys) ->
  is_cell D xs g ins out n a b z ->
  is_cell E ys g (map rho ins) (rho out) n
    (flat_map (image v) a) (flat_map (image v) b) (flat_map (image v) z).
Proof.
  intros assignment boundary objects (inputs & output & formed & balanced).
  repeat split.
  - apply Forall_map. eapply Forall_impl; [|exact inputs]. apply objects.
  - now apply objects.
  - eapply image_chain_formed; eassumption.
  - eapply image_boundary_balance; [|exact balanced].
    now apply Forall_forall.
Qed.

Theorem degree_zero_image_generator_boundary D xs E ys rho v ins out G :
  generator_image_assignment D xs E ys rho v ->
  piece D xs G ins out -> degree D G = 0%nat ->
  image_generator_boundary D E v G.
Proof.
  intros assignment piece_G degree_G.
  destruct (zero_degree_piece_boundary_and_gap D G degree_G) as [empty all_gaps].
  unfold image_generator_boundary. rewrite empty.
  pose proof (image_generator_formed D E xs ys rho v assignment
    0%nat 0%nat ins out G piece_G (all_gaps 0%nat 0%nat)) as occurrences.
  assert (image_boundaries : chain_boundary E (image v G) = nil).
  { induction occurrences as [|H tail (_ & grade & _) tail_ok IH]; [reflexivity|].
    destruct (zero_degree_piece_boundary_and_gap E H (eq_trans grade degree_G)) as [zero _].
    change (signed_cells (boundary E H) ++ chain_boundary E tail = nil).
    now rewrite zero, IH. }
  now rewrite image_boundaries.
Qed.

Theorem image_is_cell_at_objects D xs E ys rho v g ins out n a b z :
  generator_image_assignment D xs E ys rho v ->
  (forall G, In G z -> image_generator_boundary D E v G) ->
  Forall (fun X => D X = star) ins -> D out = star ->
  is_cell D xs g ins out n a b z ->
  is_cell E ys g (map rho ins) (rho out) n
    (flat_map (image v) a) (flat_map (image v) b) (flat_map (image v) z).
Proof.
  intros assignment boundary input_types out_type (inputs & output & formed & balanced).
  repeat split.
  - apply Forall_map, Forall_forall. intros X occurs.
    pose proof (proj1 (Forall_forall _ _) inputs X occurs) as known.
    pose proof (proj1 (Forall_forall _ _) input_types X occurs) as object.
    exact (proj1 (generator_object_image _ _ _ _ _ _ assignment X known object)).
  - exact (proj1 (generator_object_image _ _ _ _ _ _ assignment out output out_type)).
  - eapply image_chain_formed; eassumption.
  - eapply image_boundary_balance; [|exact balanced].
    now apply Forall_forall.
Qed.

Open Scope Z_scope.

Section ExtendAssignment.
Context (D E : look) (xs ys : list nat) (rho : nat -> nat) (v : nat -> list gcell).
Context (assignment : generator_image_assignment D xs E ys rho v).
Context (local_boundaries : forall c, In c xs -> local_name_image_boundary D E v c).

Local Definition boundary_ready G : Prop :=
  image_generator_boundary D E v G /\
  Forall (fun K => degree E K = degree D G) (image v G).

Local Lemma image_piece_boundaries :
  (forall G ins out, piece D xs G ins out ->
    forall g o, stands D g o G -> boundary_ready G) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    forall g o, forest_stands D g o Gs -> Forall boundary_ready Gs).
Proof.
  apply piece_pieces_ind.
  - intros X declared object g o _.
    destruct (generator_object_image D xs E ys rho v assignment X declared object)
      as (_ & _ & val).
    split.
    + unfold image_generator_boundary. cbn [image boundary]. now rewrite val.
    + cbn [image]. rewrite val. repeat constructor.
  - intros c Xs out Gs ins declared output base directed forest IH g o fits.
    split.
    + apply image_node_boundary.
      * intros H inside.
        pose proof (generator_chain_image D xs E ys rho v assignment c Xs out declared base directed) as all.
        destruct (proj1 (Forall_forall _ _) all H inside) as (shaped & grade & at_gap).
        split; [|now split].
        rewrite ((proj1 (PlanarCellImage.piece_leaf_count E ys)) _ _ _ shaped).
        rewrite length_map. exact (forest_length D xs Gs ins Xs forest).
      * intros G inside K in_image.
        pose proof (proj1 (node_stands D g o c Gs) fits) as [_ children_fit].
        destruct (proj1 (Forall_forall _ _) (IH g o children_fit) G inside) as [_ all].
        exact (proj1 (Forall_forall _ _) all K in_image).
      * intros G inside.
        pose proof (proj1 (node_stands D g o c Gs) fits) as [_ children_fit].
        exact (proj1 (proj1 (Forall_forall _ _) (IH g o children_fit) G inside)).
      * now apply local_boundaries.
    + assert (node_piece : piece D xs (GN c Gs) ins out) by (eapply piece_vertex; eassumption).
      pose proof (image_generator_formed D E xs ys rho v assignment
        g o ins out (GN c Gs) node_piece fits) as all.
      eapply Forall_impl; [|exact all].
      intros H (_ & grade & _). exact grade.
  - intros g o _. constructor.
  - intros G Gs ins ins' X Xs head IH_head tail IH_tail g o [head_fit tail_fit].
    constructor; [exact (IH_head g o head_fit)|exact (IH_tail g (o + leaves G)%nat tail_fit)].
Qed.

Theorem image_piece_boundary G ins out g o :
  piece D xs G ins out -> stands D g o G -> image_generator_boundary D E v G.
Proof.
  intros formed fits. exact (proj1 (proj1 image_piece_boundaries G ins out formed g o fits)).
Qed.

Theorem image_is_cell_from_local_boundaries g ins out n a b z :
  Forall (fun X => D X = star) ins -> D out = star ->
  is_cell D xs g ins out n a b z ->
  is_cell E ys g (map rho ins) (rho out) n
    (flat_map (image v) a) (flat_map (image v) b) (flat_map (image v) z).
Proof.
  intros input_types output_type source.
  eapply image_is_cell_at_objects; try eassumption.
  intros G occurs.
  destruct source as (_ & _ & formed & _).
  destruct (proj1 (Forall_forall _ _) formed G occurs) as (shape & _ & gap).
  exact (image_piece_boundary G ins out g 0%nat shape gap).
Qed.

End ExtendAssignment.

Lemma local_name_boundary_from_cell D E ys v c A g a b ins out :
  D c = cell To g A (var a) (var b) ->
  is_cell E ys g ins out (S (levels A)) (v a) (v b) (v c) ->
  local_name_image_boundary D E v c.
Proof.
  intros type (_ & _ & _ & balanced) test.
  unfold local_name_image_boundary in *.
  rewrite (proj1 (chain_boundary_balance_iff E (v c) (v a) (v b)) balanced).
  rewrite evaluate_extend. unfold name_boundary. rewrite type.
  cbn [map evaluate]. ring.
Qed.

Lemma local_name_boundary_degree_zero D E v c :
  levels (D c) = 0%nat ->
  Forall (fun H => degree E H = 0%nat) (v c) ->
  local_name_image_boundary D E v c.
Proof.
  intros zero choices test.
  assert (empty : chain_boundary E (v c) = []).
  { induction choices as [|H tail grade _ IH]; [reflexivity|].
    change (signed_cells (boundary E H) ++ chain_boundary E tail = []).
    now rewrite (proj1 (zero_degree_piece_boundary_and_gap E H grade)), IH. }
  rewrite empty. unfold name_boundary.
  destruct (D c) as [|Xs Z|k g A t u]; [reflexivity|reflexivity|discriminate].
Qed.
