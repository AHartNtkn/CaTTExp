From CaTTExp.Tests Require Import Common Refused.
From CaTTExp.Facts Require Import KernelDecidable.

Local Definition identity_type := maps [var 0] (var 0).
Local Definition malformed_type := maps [coh [] star []; var 0] (var 0).

Local Definition nested_identity (Θ : list ty) (s : list tm) : ty :=
  let t := coh Θ identity_type s in cell Eq 0 identity_type t t.

(* A map source list must preserve every input. *)
Example coherence_accepts_identity :
  coherent_b 60 [star] identity_type = true.
Proof. reflexivity. Qed.

Example coherence_rejects_non_variable_input :
  coherent_b 60 [star] malformed_type = false.
Proof. reflexivity. Qed.

(* The unused second object prevents the inner context from being a pasting context. *)
Example coherence_accepts_nested_identity :
  coherent_b 60 [star] (nested_identity [star] [var 0]) = true.
Proof. reflexivity. Qed.

Example coherence_rejects_nested_non_pasting_context :
  coherent_b 60 [star] (nested_identity [star; star] [var 0; var 0]) = false.
Proof. reflexivity. Qed.

(* Moving a cylinder along reflexivity gives the same cell, with a variable
   arrow in the middle input of the multimap. *)
Example coherence_accepts_arrow_move_at_reflexivity :
  let Xs := [v 0; v 1; v 2] in
  let B := maps Xs (v 3) in
  let H := Hom (Some (Xs, v 3)) 1 [(To, v 4, v 5)] in
  let C := Cel H (v 6) in
  let P := maps [] (v 1) in
  let I := Slot (v 1) (v 7) (v 8) (v 9) 1 in
  let D := [star; star; star; star; B; B; ty_of H; P; P; cell To 0 P (v 7) (v 8)] in
  let a := at_end I false C in
  let b := at_end I true C in
  let m := at_arrow I C in
  let moved := arrow_move I C (term a) (refl (hom_of a) (term a))
    (term b) (refl (hom_of b) (term b)) in
  coherent_b 60 (tel_ctx D) (lower_ty (length D) (eq_ (hom_of m) moved (term m))) = true.
Proof. vm_compute; reflexivity. Qed.

Local Definition equality_declaration (_ : nat) :=
  cell Eq 0 identity_type (var 0) (var 0).

Example eval_rejects_equality_variable :
  eval 1 equality_declaration [0] (var 0) = None.
Proof. reflexivity. Qed.

Definition accepted_coherences (_ : unit) : list test :=
  map (fun A => J (j_side (s_coherent [star] A)))
    [identity_type; nested_identity [star] [var 0]].

Definition refused_coherences (_ : unit) : list test :=
  map (fun A => J (j_side (s_coherent [star] A)))
    [malformed_type; nested_identity [star; star] [var 0; var 0]].

Local Definition arrow_map_type := maps [var 0] (var 1).
Local Definition arrow_context := tel_ctx [star; star; arrow_map_type; arrow_map_type;
  cell To 0 arrow_map_type (var 2) (var 3)].
Local Definition arrow_lookup := tyat arrow_context.
Local Definition arrow_names := seq 0 (length arrow_context).
Local Definition arrow_candidate := GN 0 [GE 4].
Local Definition arrow_sources := repeat (GN 2 [GE 4]) 3.
Local Definition arrow_targets := repeat (GN 1 [GE 4]) 3.
Example repeated_arrow_context_is_pasting : pasting_b arrow_lookup arrow_names = true.
Proof. reflexivity. Qed.
(* There is only one generator, so the old search limit was two steps. *)
Example one_arrow_candidate_requires_three_copies :
  filter (fun G => (degree arrow_lookup G =? 1) && stands_b arrow_lookup 0 0 G)
    (gens_of arrow_lookup arrow_names 3 [4]) = [arrow_candidate] /\
  find_cell arrow_lookup arrow_names 0 [4] 3 1 arrow_sources arrow_targets =
    Some (repeat arrow_candidate 3).
Proof. split; reflexivity. Qed.

Local Definition parallel_arrow_context :=
  let A := maps [var 0] (var 1) in
  tel_ctx [star; star; A; A; cell To 1 A (var 2) (var 3)].

Example coherence_in_the_other_gap_refused :
  let Γ := parallel_arrow_context in
  let C := cell To 0 (maps [var 4] (var 3)) (var 2) (var 1) in
  let t := coh Γ C (vs 0 (length Γ)) in
  check_kernel [] (j_tm Γ t C) = side_fails (j_side (s_coherent Γ C)).
Proof. lazy. reflexivity. Qed.

Example coherence_over_horizontally_composable_cells_refused :
  let Γ := tel_ctx two2 in
  let C := lower_ty (length Γ) HH in
  let t := coh Γ C (vs 0 (length Γ)) in
  check_kernel [] (j_tm Γ t C) = side_fails (j_side (s_coherent Γ C)).
Proof. lazy. reflexivity. Qed.
