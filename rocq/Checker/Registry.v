(* Admission of opaque definitions, in declaration order. *)
From CaTTExp.Checker Require Import Check.

Inductive registry_result :=
| registry_ok
| variable_body (declaration : nat)
| registry_check_failed (declaration : nat) (failure : result_).

Definition opaque_body_is_variable (o : opaque) : bool :=
  match body o with var _ => true | _ => false end.
