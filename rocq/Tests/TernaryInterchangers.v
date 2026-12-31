(* Interchangers at the adjacent input pairs of a ternary multimap. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp.Tests Require Import Common VerifiedCorpus.
Import ListNotations.

Local Definition left_branch := maps [var 0] (var 1).
Local Definition right_branch := maps [var 2] (var 3).

(* In both cases input 4 goes directly into the ternary multimap. *)
Local Definition beside (last_pair : bool) (left right : tm) : list tm :=
  if last_pair then [var 4; left; right] else [left; right; var 4].

Local Definition declarations last_pair :=
  [star; star; star; star; star; star;
   left_branch; left_branch; cell To 1 left_branch (var 6) (var 7);
   right_branch; right_branch; cell To 0 right_branch (var 9) (var 10);
   maps (beside last_pair (var 1) (var 3)) (var 5)].

Local Definition result_inputs last_pair := beside last_pair (var 0) (var 2).

(* The left cell is after its input and the right cell is before its input.
   These gaps coincide between the two adjacent inputs of the composite. *)
Local Definition gap (last_pair : bool) := if last_pair then 2 else 1.

Local Definition branch_plugs (last_pair left_target right_target : bool) : plugs :=
  let left := Some ([var 0], var (if left_target then 7 else 6)) in
  let right := Some ([var 2], var (if right_target then 10 else 9)) in
  if last_pair then [None; left; right] else [left; right; None].

Local Definition corner last_pair left_target right_target :=
  term (whisk (branch_plugs last_pair left_target right_target) None
    (map_cel (beside last_pair (var 1) (var 3)) (var 5) (var 12))).

Local Definition step_cell last_pair from_left from_right to_left to_right : cel :=
  let H := Hom (Some (result_inputs last_pair, var 5)) (gap last_pair)
    [(To, corner last_pair from_left from_right, corner last_pair to_left to_right)] in
  Cel H (gencoh (declarations last_pair) (ty_of H) (vs 0 13)).

Local Definition right_then_left last_pair :=
  term (seqc (step_cell last_pair false false false true)
    (step_cell last_pair false true true true)).

Local Definition left_then_right last_pair :=
  term (seqc (step_cell last_pair false false true false)
    (step_cell last_pair true false true true)).

Local Definition boundary last_pair (reverse : bool) :=
  let B := maps (result_inputs last_pair) (var 5) in
  let H := cell To (gap last_pair) B (corner last_pair false false) (corner last_pair true true) in
  let src := right_then_left last_pair in
  let dst := left_then_right last_pair in
  lower_ty 13 (if reverse then cell To (gap last_pair) H dst src else cell To (gap last_pair) H src dst).

Local Definition instance last_pair reverse :=
  let Γ := tel_ctx (declarations last_pair) in
  let A := boundary last_pair reverse in
  j_tm Γ (coh Γ A (vs 0 13)) A.

Local Definition positive_tests (_ : unit) : list test :=
  flat_map (fun last_pair => [
    J (j_ty (tel_ctx (declarations last_pair)) (boundary last_pair true));
    J (instance last_pair false)]) [false; true].

Local Definition reverse_tests (_ : unit) : list test :=
  map (fun last_pair => J (instance last_pair true)) [false; true].

Local Definition ternary_groups (_ : unit) : list (bool * (unit -> list test)) :=
  [(true, positive_tests); (false, reverse_tests)].

Example ternary_interchangers_check :
  mismatched_groups verified_matches (ternary_groups tt) 0 = [].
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

Example each_ternary_reverse_fails_its_coherence_side_condition :
  forallb rejects_at_coherence (reverse_tests tt) = true.
Proof. vm_compute. reflexivity. Qed.
