(* Both gap orientations through the public Thm 12 checker. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp.Tests Require Import Common VerifiedCorpus.
From CaTTExp.Facts Require Import InterchangerValues.
Import ListNotations.

Local Definition gap (first : bool) := if first then 0 else 1.
Local Definition left_map := maps [var 0] (var 1).
Local Definition right_map := maps [var 1] (var 2).

Local Definition interchanger_context first :=
  tel_ctx [star; star; star;
    left_map; left_map; cell To (gap first) left_map (var 3) (var 4);
    right_map; right_map; cell To (gap first) right_map (var 6) (var 7)].

Local Definition reverse_boundary first :=
  lower_ty 9 (reverse_interchanger_type first 0 1 2 3 5 4 6 8 7).

Local Definition forward_boundary first :=
  match reverse_boundary first with
  | cell To g A t u => cell To g A u t
  | A => A
  end.

Local Definition interchanger_instance first A :=
  let Γ := interchanger_context first in
  j_tm Γ (coh Γ A (map var (seq 0 (length Γ)))) A.

Definition interchanger_positive_tests (_ : unit) : list test :=
  flat_map (fun first => [J (j_ty (interchanger_context first) (reverse_boundary first));
    J (interchanger_instance first (forward_boundary first))]) [true; false].

Definition interchanger_reverse_tests (_ : unit) : list test :=
  map (fun first => J (interchanger_instance first (reverse_boundary first))) [true; false].

Local Definition interchanger_groups (_ : unit) : list (bool * (unit -> list test)) :=
  [(true, interchanger_positive_tests); (false, interchanger_reverse_tests)].

Example interchanger_directions_check :
  mismatched_groups verified_matches (interchanger_groups tt) 0 = [].
Proof. apply verified_groups_from_stage. vm_compute. reflexivity. Qed.

Local Definition rejects_at_coherence (t : test) : bool :=
  match t tt with
  | Check_judgment (j_tm _ (coh Γ A _) _ as J) =>
      match stage_check [] J with
      | side_fails (j_side (s_coherent D B)) => ctx_eqb Γ D && eqty A B
      | _ => false
      end
  | _ => false
  end.

Example each_reverse_fails_its_coherence_side_condition :
  forallb rejects_at_coherence (interchanger_reverse_tests tt) = true.
Proof. vm_compute. reflexivity. Qed.
