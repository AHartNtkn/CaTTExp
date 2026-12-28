From CaTTExp.Tests Require Import Common.

Local Definition identity_type := maps [var 0] (var 0).
Local Definition malformed_type := maps [coh [] star []; var 0] (var 0).

Local Definition nested_identity (Θ : list ty) (s : list tm) : ty :=
  let t := coh Θ identity_type s in cell Eq 0 identity_type t t.

(* A map source list must preserve every input. *)
Example coherence_accepts_identity :
  coherent_b depth [star] identity_type = true.
Proof. reflexivity. Qed.

Example coherence_rejects_non_variable_input :
  coherent_b depth [star] malformed_type = false.
Proof. reflexivity. Qed.

(* The unused second object prevents the inner context from being a pasting context. *)
Example coherence_accepts_nested_identity :
  coherent_b depth [star] (nested_identity [star] [var 0]) = true.
Proof. reflexivity. Qed.

Example coherence_rejects_nested_non_pasting_context :
  coherent_b depth [star] (nested_identity [star; star] [var 0; var 0]) = false.
Proof. reflexivity. Qed.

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
