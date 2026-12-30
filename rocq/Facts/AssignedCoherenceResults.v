(* A certified template endpoint gives the image endpoint of its
   coherence. Contraction alignment identifies the displayed argument. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedCoherenceArguments CellImageBoundary ContractionChecks
  ContractionValueAlignment ImageNodeBoundary PlanarCellImage ValueImageSubstitution.
Import ListNotations.

Theorem assigned_coherence_from_arguments Θ B s st E ys rho v z :
  length s = length Θ ->
  ct Θ st ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) B) z ->
  generator_image_assignment (now Θ st) (rest st) E ys rho v ->
  (forall c, In c (rest st) -> assigned_value_of E ys (at_ s c) (v c)) ->
  assigned_value_of E ys (coh Θ B s) (flat_map (image v) z).
Proof.
  intros width contracted witness assignment arguments.
  eapply assigned_coherence; [exact width|exact contracted|exact witness|exact assignment|].
  intros c present. pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c present) as bound.
  pose proof (arguments c present) as arg.
  unfold at_ in arg.
  now rewrite (nth_indep _ (var (c - length s)) (var 0)) in arg by (rewrite width; exact bound).
Qed.

Local Lemma transported_endpoint_value Θ s st E ys rho v t a :
  ct Θ st ->
  generator_image_assignment (now Θ st) (rest st) E ys rho v ->
  (forall c, In c (rest st) -> assigned_value_of E ys (at_ s c) (v c)) ->
  assigned_value_of (now Θ st) (rest st) (sub (kappa st) t) a ->
  equivalent_kernel_values E ys (sub (at_ s) (sub (kappa st) t)) (sub (at_ s) t) ->
  exists b, value_of E ys (sub (at_ s) t) b /\ Permutation (flat_map (image v) a) b.
Proof.
  intros contracted assignment args endpoint aligned.
  destruct (assigned_value_image_substitution_closed _ E _ ys rho v (at_ s) _ a
    (Logic.proj2 contracted) assignment args endpoint) as (middle & middle_certified & same_middle).
  destruct (Logic.proj1 aligned middle (assigned_value_is_value _ _ _ _ middle_certified))
    as (b & value_b & same_b).
  exists b. split; [exact value_b|now transitivity middle].
Qed.

Theorem assigned_directed_coherence_result Θ B s st E ys rho v g l r ins out a b z :
  length s = length Θ ->
  ct Θ st ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) (cell To g B l r)) z ->
  generator_image_assignment (now Θ st) (rest st) E ys rho v ->
  (forall c, In c (rest st) -> local_name_image_boundary (now Θ st) E v c) ->
  (forall c, In c (rest st) -> assigned_value_of E ys (at_ s c) (v c)) ->
  assigned_value_of (now Θ st) (rest st) (sub (kappa st) l) a ->
  assigned_value_of (now Θ st) (rest st) (sub (kappa st) r) b ->
  equivalent_kernel_values E ys (sub (at_ s) (sub (kappa st) l)) (sub (at_ s) l) ->
  equivalent_kernel_values E ys (sub (at_ s) (sub (kappa st) r)) (sub (at_ s) r) ->
  Forall (fun X => now Θ st X = star) ins -> now Θ st out = star ->
  is_cell (now Θ st) (rest st) g ins out (S (levels B)) a b z ->
  assigned_value_of E ys (coh Θ (cell To g B l r) s) (flat_map (image v) z) /\
  exists a' b', value_of E ys (sub (at_ s) l) a' /\ value_of E ys (sub (at_ s) r) b' /\
    is_cell E ys g (map rho ins) (rho out) (S (levels B)) a' b' (flat_map (image v) z).
Proof.
  intros width contracted witness assignment boundaries args left right aligns_left aligns_right
    input_types output_type cell.
  split.
  - now apply assigned_coherence_from_arguments with (st := st) (rho := rho).
  - destruct (transported_endpoint_value Θ s st E ys rho v l a contracted assignment args left aligns_left)
      as (a' & value_a & same_a).
    destruct (transported_endpoint_value Θ s st E ys rho v r b contracted assignment args right aligns_right)
      as (b' & value_b & same_b).
    exists a', b'. split; [exact value_a|]. split; [exact value_b|].
    eapply AssignedCoherenceArguments.image_cell_endpoints_permutation; [exact same_a|exact same_b|].
    exact (image_is_cell_from_local_boundaries _ E _ ys rho v assignment boundaries
      g ins out (S (levels B)) a b z input_types output_type cell).
Qed.

Theorem assigned_equality_coherence_result Θ B s st E ys rho v g l r a b :
  length s = length Θ ->
  ct Θ st ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) (cell Eq g B l r)) [] ->
  generator_image_assignment (now Θ st) (rest st) E ys rho v ->
  (forall c, In c (rest st) -> assigned_value_of E ys (at_ s c) (v c)) ->
  assigned_value_of (now Θ st) (rest st) (sub (kappa st) l) a ->
  assigned_value_of (now Θ st) (rest st) (sub (kappa st) r) b ->
  Permutation a b ->
  equivalent_kernel_values E ys (sub (at_ s) (sub (kappa st) l)) (sub (at_ s) l) ->
  equivalent_kernel_values E ys (sub (at_ s) (sub (kappa st) r)) (sub (at_ s) r) ->
  (forall a a', value_of E ys (sub (at_ s) l) a ->
    value_of E ys (sub (at_ s) l) a' -> Permutation a a') ->
  (forall b b', value_of E ys (sub (at_ s) r) b ->
    value_of E ys (sub (at_ s) r) b' -> Permutation b b') ->
  assigned_value_of E ys (coh Θ (cell Eq g B l r) s) [] /\
  equivalent_kernel_values E ys (sub (at_ s) l) (sub (at_ s) r).
Proof.
  intros width contracted witness assignment args left right same aligns_left aligns_right unique_left unique_right.
  split.
  - exact (assigned_coherence_from_arguments Θ (cell Eq g B l r) s st E ys rho v []
      width contracted witness assignment args).
  - destruct (transported_endpoint_value Θ s st E ys rho v l a contracted assignment args left aligns_left)
      as (a' & value_a & same_a).
    destruct (transported_endpoint_value Θ s st E ys rho v r b contracted assignment args right aligns_right)
      as (b' & value_b & same_b).
    assert (endpoints : Permutation a' b').
    { transitivity (flat_map (image v) a); [now symmetry|].
      transitivity (flat_map (image v) b); [now apply Permutation_flat_map|exact same_b]. }
    split; intros z value_z.
    + exists b'. split; [exact value_b|]. now transitivity a'; [apply unique_left|].
    + exists a'. split; [exact value_a|]. transitivity b'; [now apply unique_right|now symmetry].
Qed.
