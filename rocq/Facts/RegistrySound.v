(* The executable admission check respects the kernel's definition registry. *)
From CaTTExp.Checker Require Import Check Registry.
From CaTTExp.Facts Require Import KernelDecidable.

Local Lemma opaque_body_nonvariable o : opaque_body_is_variable o = false <-> not_var (body o).
Proof.
  destruct o as [D A t]. destruct t; cbn; intuition discriminate.
Qed.

Definition check_kernel_definition (earlier : list opaque) (o : opaque) : registry_result :=
  if opaque_body_is_variable o then variable_body (length earlier) else
  let D := arity o in
  let A := result o in
  match check_kernel earlier (j_ty D A) with
  | fine =>
      match check_kernel earlier (j_tm D (body o) A) with
      | fine => registry_ok
      | failure => registry_check_failed (length earlier) failure
      end
  | failure => registry_check_failed (length earlier) failure
  end.

Theorem check_kernel_definition_spec earlier o :
  definitions_ok earlier ->
  (check_kernel_definition earlier o = registry_ok <->
    not_var (body o) /\ derivable earlier (j_ty (arity o) (result o)) /\
    derivable earlier (j_tm (arity o) (body o) (result o))).
Proof.
  intros checked. unfold check_kernel_definition.
  pose proof (opaque_body_nonvariable o) as body_case.
  destruct (opaque_body_is_variable o) eqn:variable.
  - split; [discriminate|]. intros [nonvariable _]. apply body_case in nonvariable. discriminate.
  - assert (nonvariable : not_var (body o)) by now apply body_case.
    pose proof (check_kernel_b_spec earlier (j_ty (arity o) (result o)) checked) as type_check.
    pose proof (check_kernel_b_spec earlier (j_tm (arity o) (body o) (result o)) checked) as term_check.
    unfold check_kernel_b in type_check, term_check.
    destruct (check_kernel earlier (j_ty (arity o) (result o)));
      destruct (check_kernel earlier (j_tm (arity o) (body o) (result o)));
      cbn in *; intuition congruence.
Qed.

Theorem check_kernel_definition_admitted earlier o :
  definitions_ok earlier -> check_kernel_definition earlier o = registry_ok ->
  definitions_ok (earlier ++ [o]).
Proof.
  intros checked verdict.
  destruct (Logic.proj1 (check_kernel_definition_spec earlier o checked) verdict)
    as (nonvariable & type & term).
  destruct o as [D A t]. now apply one_more.
Qed.
