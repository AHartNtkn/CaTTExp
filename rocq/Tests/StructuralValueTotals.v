(* A pullback-shaped last signature whose equality has bare endpoints. *)
From CaTTExp.Checker Require Import Check RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import PlaceChecks PlacesSound SourceSubstitution.

Local Definition hidden := [carrier].
Local Definition Z := var 0.
Local Definition companion := field (maps [var 0] (wk 1 (core Z))) [Some 1].
Local Definition map_to_top (source : nat -> tm) := field (maps [source 1] top) [Some 1].
Local Definition map_equality (source : nat -> tm) :=
  field (eqT (maps [source 2] top) (var 0) (var 0)) [Some 1].
Local Definition last_slice source :=
  Sg Last [map_equality source; map_to_top source; companion; carrier].
Local Definition structural_total := last_slice var.
Local Definition wrong_source_total := last_slice (fun _ => top).

Local Lemma structural_total_is_a_slice :
  sliced hidden Z [] (entries structural_total).
Proof.
  change (sliced hidden Z [] [map_equality var; map_to_top var; companion; carrier]).
  apply sliced_fixed with (Xs := [var 2]) (T := top) (q := var 1).
  - apply sliced_fixed with (Xs := [var 1]) (T := top) (q := var 0).
    + apply sliced_carrier; [constructor|]. right. now exists [Some 1].
    + reflexivity.
    + now exists top.
    + apply over_one, lies_carrier with (A := maps [var 0] (wk 1 (core Z))).
      * exact (carrier_at_prefix [companion] []).
      * reflexivity.
      * change (maps [var 1] (wk 1 (wk 1 (core Z))) = maps [var 1] (wk 2 (core Z))).
        now rewrite wk_add.
  - reflexivity.
  - now exists top.
  - apply over_one, lies_carrier with (A := maps [var 0] (wk 1 (core Z))).
    + exact (carrier_at_prefix [map_to_top var; companion] []).
    + reflexivity.
    + change (maps [var 2] (wk 2 (wk 1 (core Z))) = maps [var 2] (wk 3 (core Z))).
      now rewrite wk_add.
Qed.

Local Lemma structural_total_is_a_value :
  star_term [] hidden (Some Z) (structure Z structural_total).
Proof.
  apply structure_ok with (m := LastOnly).
  - reflexivity.
  - right. cbn [option_map total]. now rewrite wk_zero.
  - apply (check_placed_sound (checks_at 7) (checks_at_sound 7)).
    vm_compute. reflexivity.
  - reflexivity.
  - exact structural_total_is_a_slice.
Qed.

Lemma structural_total_is_fixed :
  fixed [] hidden (Some Z) (gen structural_total 0).
Proof.
  rewrite <- (wk_zero (gen structural_total 0)).
  apply (fixed_total [] hidden Z (val_source (structure Z structural_total))
    (gen structural_total 0) (gen structural_total 1)).
  exact (slice_origin_structure hidden Z Z structural_total structural_total_is_a_value).
Qed.

Example pullback_shape_recovers_its_structural_total :
  value_of_total hidden (gen structural_total 0) = None /\
  displayed_pullback_args structural_total = None /\
  fixed_b 9 [] hidden (Some Z) (gen structural_total 0) = true.
Proof. vm_compute. now repeat split. Qed.

Example structural_decoder_retains_placement_checks :
  opt (value_of_structure wrong_source_total) = true /\
  term_b 8 [] hidden (Some Z) (structure Z wrong_source_total) = false /\
  fixed_b 9 [] hidden (Some Z) (gen wrong_source_total 0) = false.
Proof. vm_compute. now repeat split. Qed.
