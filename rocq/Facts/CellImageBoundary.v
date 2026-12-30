(* Combining preservation of the generator conditions with preservation
   of the signed boundary equation. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ImageBoundary PlanarCellImage SimultaneousWhiskGeneratorZero.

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
  piece D xs G ins out -> degree D G = 0 ->
  image_generator_boundary D E v G.
Proof.
  intros assignment piece_G degree_G.
  destruct (zero_degree_piece_boundary_and_gap D G degree_G) as [empty all_gaps].
  unfold image_generator_boundary. rewrite empty.
  pose proof (image_generator_formed D E xs ys rho v assignment
    0 0 ins out G piece_G (all_gaps 0 0)) as occurrences.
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
