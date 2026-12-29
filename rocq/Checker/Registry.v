(* Admission of opaque definitions, in declaration order. *)
From CaTTExp.Checker Require Import Check.

Inductive registry_result :=
| registry_ok
| variable_body (declaration : nat)
| registry_check_failed (declaration : nat) (failure : result_).

Definition opaque_body_is_variable (o : opaque) : bool :=
  match body o with var _ => true | _ => false end.

(* [earlier] is the already checked prefix. The declaration index is zero-based,
   and each judgment is checked with the supplied fuel. *)
Definition check_definition (fuel : nat) (earlier : list opaque) (o : opaque) : registry_result :=
  if opaque_body_is_variable o then variable_body (length earlier) else
  let D := arity o in let A := result o in
  match all_fine (run earlier fuel []) [j_ty D A; j_tm D (body o) A] with
  | fine => registry_ok
  | failure => registry_check_failed (length earlier) failure
  end.

Fixpoint check_definitions_from (fuel : nat) (earlier pending : list opaque) : registry_result :=
  match pending with
  | [] => registry_ok
  | o :: later =>
      match check_definition fuel earlier o with
      | registry_ok => check_definitions_from fuel (earlier ++ [o]) later
      | failure => failure
      end
  end.

Definition check_definitions (fuel : nat) (Σ : list opaque) : registry_result :=
  check_definitions_from fuel [] Σ.
