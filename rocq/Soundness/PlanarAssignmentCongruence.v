(* Permuting the cells in a declared image, or changing its assignment
   away from the declarations, does not change its image as a chain. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CartesianChoices CoherenceDomain.
Import ListNotations.

Section Images.
  Context (D : look) (xs : list nat) (v w : nat -> list gcell)
    (agrees : forall x, In x xs -> Permutation (v x) (w x)).

  Local Definition arguments value Gs := cartesian_choices (map (image value) Gs).

  Lemma planar_chain_congruence_mutual :
    (forall G ins out, piece D xs G ins out -> Permutation (image v G) (image w G)) /\
    (forall Gs ins outs, pieces D xs Gs ins outs -> Permutation (arguments v Gs) (arguments w Gs)).
  Proof.
    apply piece_pieces_ind.
    - intros X present _. now apply agrees.
    - intros c ins out Gs inputs present typed base directed formation same.
      change (Permutation
        (flat_map (fun G => map (fun Ks => fst (graft G Ks)) (arguments v Gs)) (v c))
        (flat_map (fun G => map (fun Ks => fst (graft G Ks)) (arguments w Gs)) (w c))).
      etransitivity.
      + apply Permutation_flat_map, agrees, present.
      + apply CartesianChoices.flat_map_permute_choices. intros. now apply Permutation_map.
    - reflexivity.
    - intros G Gs ins ins' X Xs head same_head tail same_tail.
      change (Permutation
        (flat_map (fun x => map (cons x) (arguments v Gs)) (image v G))
        (flat_map (fun x => map (cons x) (arguments w Gs)) (image w G))).
      transitivity (flat_map (fun x => map (cons x) (arguments v Gs)) (image w G)).
      + now apply Permutation_flat_map.
      + apply CartesianChoices.flat_map_permute_choices. intros. now apply Permutation_map.
  Qed.

  Theorem planar_chain_image_congruence ins out z :
    Forall (fun G => piece D xs G ins out) z ->
    Permutation (flat_map (image v) z) (flat_map (image w) z).
  Proof.
    induction 1 as [|G Gs head tail IH]; [reflexivity|].
    cbn [flat_map]. apply Permutation_app; [|exact IH].
    exact (proj1 planar_chain_congruence_mutual _ _ _ head).
  Qed.
End Images.
