From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import StandaloneJudgmentDecision.
Import ListNotations.

Definition arrow_source := [maps [var 1] (var 0); star; star].
Definition arrow_swapped := [maps [var 0] (var 1); star; star].
Definition equality_source := [cell Eq 0 star (var 1) (var 0); star; star].
Definition equality_telescope := [cell Eq 0 star (var 1) (var 0); star].
Definition equality_point := [refl_at 0 star (var 0); var 0].

Example the_single_edge_is_pasting : check_pasting_b [star] = true.
Proof. vm_compute. reflexivity. Qed.

Example two_unrelated_objects_are_not_pasting : check_pasting_b [star; star] = false.
Proof. vm_compute. reflexivity. Qed.

(* Lazy reduction follows the standalone decisions through the fast checker
   without compiling the ranked fallback for the VM. *)
Example context_contracts_along_equality :
  check_context_contraction_b [] equality_source [star] (equality_point ++ [var 0]) = true.
Proof. lazy. reflexivity. Qed.

Example context_can_swap_independent_declarations :
  check_context_contraction_b [] arrow_source arrow_swapped [var 0; var 2; var 1] = true.
Proof. lazy. reflexivity. Qed.

Example wrong_context_contraction_point_is_refused :
  check_context_contraction_b [] arrow_source arrow_swapped [var 0; var 1; var 2] = false.
Proof. lazy. reflexivity. Qed.

Example equality_telescope_contracts :
  check_telescope_contraction_b [] [star] (ePt true 0 star (var 0))
    equality_telescope equality_point = true.
Proof. lazy. reflexivity. Qed.

Example wrong_telescope_contraction_point_is_refused :
  check_telescope_contraction_b [] [star] (ePt true 0 star (var 0))
    equality_telescope [var 0; var 0] = false.
Proof. lazy. reflexivity. Qed.

Example multimap_is_recognized :
  check_multimap_b [] [maps [var 0] (var 0); star] (var 0) [var 1] (var 1) = true.
Proof. lazy. reflexivity. Qed.

Example first_signature_is_recognized :
  check_signature_b [] [] First [carrier] = true.
Proof. lazy. reflexivity. Qed.

Example last_signature_is_recognized :
  check_signature_b [] [] Last [carrier] = true.
Proof. lazy. reflexivity. Qed.
