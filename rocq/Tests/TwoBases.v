(* A carrier over Core(Z) and ⋆ is allowed in a first signature over Core(Z). *)
From Stdlib Require Import List.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import SideChecks.
Import ListNotations.

Local Definition two_bases (B : tm) : list entry :=
  [el Cocart After; proj (wk 1 B); carrier].
Local Definition valid_slice := Sg First (two_bases (core (var 0))).
Local Definition wrong_slice :=
  Sg First (proj (wk 11 (var 0)) :: carrier :: entries valid_slice).

Example sliced_carrier_over_star :
  first_or_last valid_slice.
Proof.
  apply (first_or_last_b_sound 60). vm_compute. reflexivity.
Qed.

Example nonsliced_two_bases_refused :
  side_b_at 60 (s_signature wrong_slice) = false.
Proof. vm_compute. reflexivity. Qed.

Example noncore_second_base_refused :
  side_b_at 60 (s_signature (Sg First (two_bases (var 0)))) = false.
Proof. vm_compute. reflexivity. Qed.

Example last_two_bases_refused :
  side_b_at 60 (s_signature (Sg Last (entries valid_slice))) = false.
Proof. vm_compute. reflexivity. Qed.

Definition sliced_carrier_over_star_judgment : judgment :=
  j_tm [star] (gen valid_slice 0) star.
