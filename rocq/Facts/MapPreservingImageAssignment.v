(* A generator assignment sends every declared map to one map at the
   assigned objects. Positive-dimensional values remain chains. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import ImageAssociativity PlanarCellImage PlanarMapSubstitution
  PlanarMapValues.
Import ListNotations.

Record map_preserving_generator_image_assignment D xs E ys (rho : nat -> nat)
    (v : nat -> list gcell) : Prop := {
  map_preserving_generators : generator_image_assignment D xs E ys rho v;
  generator_map_image : forall c ins out, In c xs ->
    D c = maps (map var ins) (var out) ->
    is_map E ys (map rho ins) (rho out) (v c)
}.

Lemma map_preserving_maps D xs E ys rho v :
  map_preserving_generator_image_assignment D xs E ys rho v ->
  map_image_assignment D xs E ys rho v.
Proof.
  intros [generators map_values]. constructor.
  - exact (generator_object_image D xs E ys rho v generators).
  - exact map_values.
Qed.

Theorem generator_planar_map_image D xs E T ys rho v c ins out :
  planar E T -> Permutation (tree_vars T) ys -> NoDup ys ->
  map_preserving_generator_image_assignment D xs E ys rho v ->
  In c xs -> D c = maps (map var ins) (var out) ->
  exists f : planar_map E T (map rho ins) (rho out),
    planar_map_chain E T (map rho ins) (rho out) f = v c.
Proof.
  intros target names distinct assignment declared typed.
  apply (planar_map_chain_complete E T target ys names distinct).
  exact (generator_map_image D xs E ys rho v assignment c ins out declared typed).
Qed.

Theorem generator_image_assignment_compose D E F xs ys zs rho sigma v w :
  generator_image_assignment D xs E ys rho v ->
  generator_image_assignment E ys F zs sigma w ->
  generator_image_assignment D xs F zs (fun X => sigma (rho X))
    (compose_image_assignment w v).
Proof.
  intros first second. constructor.
  - intros X declared typed.
    destruct (generator_object_image D xs E ys rho v first X declared typed)
      as (known & object & source_value).
    destruct (generator_object_image E ys F zs sigma w second (rho X) known object)
      as (found & output & middle_value).
    split; [exact found|]. split; [exact output|].
    unfold compose_image_assignment. rewrite source_value. cbn [flat_map image].
    now rewrite app_nil_r, middle_value.
  - intros c ins out declared base directed.
    unfold compose_image_assignment. rewrite <- map_map.
    apply (image_chain_formed E F ys zs sigma w second).
    exact (generator_chain_image D xs E ys rho v first c ins out declared base directed).
Qed.

Theorem map_preserving_generator_image_assignment_compose D E F xs ys zs rho sigma v w :
  map_preserving_generator_image_assignment D xs E ys rho v ->
  map_preserving_generator_image_assignment E ys F zs sigma w ->
  map_preserving_generator_image_assignment D xs F zs (fun X => sigma (rho X))
    (compose_image_assignment w v).
Proof.
  intros first second. constructor.
  - apply (generator_image_assignment_compose D E F xs ys zs rho sigma v w).
    + exact (map_preserving_generators D xs E ys rho v first).
    + exact (map_preserving_generators E ys F zs sigma w second).
  - intros c ins out declared typed.
    unfold compose_image_assignment. rewrite <- map_map.
    apply (map_image_preserves E F ys zs sigma w (map_preserving_maps E ys F zs sigma w second)).
    exact (generator_map_image D xs E ys rho v first c ins out declared typed).
Qed.

Theorem map_image_compose D E F xs ys zs rho sigma v w ins out z :
  pasting D xs ->
  map_preserving_generator_image_assignment D xs E ys rho v ->
  map_preserving_generator_image_assignment E ys F zs sigma w ->
  is_map D xs ins out z ->
  flat_map (image w) (flat_map (image v) z) =
  flat_map (image (compose_image_assignment w v)) z.
Proof.
  intros source first second formed.
  assert (pieces : Forall (fun G => piece D xs G ins out) z).
  { destruct formed as (G & -> & shape & _). now constructor. }
  pose proof (image_compose_piece_chain D E F xs ys zs rho sigma v w ins out z source
    (map_preserving_generators D xs E ys rho v first)
    (map_preserving_generators E ys F zs sigma w second) pieces) as composed.
  pose proof (map_image_preserves D E xs ys rho v
    (map_preserving_maps D xs E ys rho v first) ins out z formed) as middle.
  destruct (map_image_preserves E F ys zs sigma w (map_preserving_maps E ys F zs sigma w second)
    _ _ _ middle) as (H & single & _).
  rewrite single in composed |- *.
  symmetry. now apply Permutation_length_1_inv in composed.
Qed.
