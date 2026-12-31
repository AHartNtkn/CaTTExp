(* H.6 requires lift data in the value of d : S → X. *)
From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath.
From CaTTExp.Facts Require Import NaturalityCheckComplete PlacementDepthComplete.

Local Definition family_context := [maps [var 0] (var 1); star; star].
Local Definition carrier_entries := [el Cocart After; carrier].
Local Definition d_entries := fld carrier_entries (maps [var 11] (var 8)).

(* Only E and p are given. Using p in the six lift positions preserves the
   declared base, total and projection, so the first lift check can fail. *)
Local Definition family_without_lifts :=
  itself (var 12) (Fam Cocart After (repeat (var 10) 7 ++ [var 11])).
Local Definition d_without_lifts := Sg First (valued d_entries family_without_lifts).

Example projection_data_alone_do_not_type_the_over_value :
  match check_kernel [] (j_tm family_context (gen d_without_lifts 0) star) with
  | other_type (var 10) _ _ => true
  | _ => false
  end = true.
Proof.
  unfold check_kernel, check_ordered_fast, check_ordered_with_fast_depth.
  set (stage := check_ordered_stage [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b ordered_fast_depth _).
  assert (refused : match stage with other_type (var 10) _ _ => true | _ => false end = true).
  { unfold stage. vm_compute. reflexivity. }
  destruct stage; [discriminate|discriminate|exact refused|discriminate|discriminate|discriminate].
Qed.

Example entry_into_the_total_space_of_el_refused :
  let P := Sg First (fld carrier_entries (maps [var 9] (var 7))) in
  let J := j_side (s_any P) in
  check_kernel [] J = side_fails J.
Proof. lazy. reflexivity. Qed.
