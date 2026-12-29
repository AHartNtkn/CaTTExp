(* The executable admission check respects the kernel's definition registry. *)
From CaTTExp.Checker Require Import Check Registry.
From CaTTExp.Facts Require Import RunSound.

Local Lemma opaque_body_nonvariable o : opaque_body_is_variable o = false <-> not_var (body o).
Proof.
  destruct o as [D A t]. destruct t; cbn; intuition discriminate.
Qed.

Local Lemma check_definition_sound fuel earlier o :
  definitions_ok earlier -> check_definition fuel earlier o = registry_ok ->
  definitions_ok (earlier ++ [o]).
Proof.
  intros admitted. unfold check_definition.
  destruct (opaque_body_is_variable o) eqn:nonvariable; [discriminate|].
  cbn [all_fine].
  destruct (run earlier fuel [] (j_ty (arity o) (result o))) eqn:type_check; try discriminate.
  destruct (run earlier fuel [] (j_tm (arity o) (body o) (result o))) eqn:body_check; try discriminate.
  intros _. destruct o as [D A t].
  apply one_more; [exact admitted| | |exact (Logic.proj1 (opaque_body_nonvariable (Opaque D A t)) nonvariable)].
  all: eapply run_sound; [eapply derive; [apply r_empty|constructor]|eassumption].
Qed.

Local Lemma check_definitions_from_sound fuel earlier pending :
  definitions_ok earlier -> check_definitions_from fuel earlier pending = registry_ok ->
  definitions_ok (earlier ++ pending).
Proof.
  induction pending as [|o later IH] in earlier |- *.
  - now rewrite app_nil_r.
  - intros admitted. cbn [check_definitions_from].
    destruct (check_definition fuel earlier o) eqn:checked; try discriminate.
    replace (earlier ++ o :: later) with ((earlier ++ [o]) ++ later) by now rewrite <- app_assoc.
    apply IH. eapply check_definition_sound; eassumption.
Qed.

Theorem check_definitions_sound fuel Σ :
  check_definitions fuel Σ = registry_ok -> definitions_ok Σ.
Proof. apply check_definitions_from_sound. constructor. Qed.

Local Lemma check_definition_complete fuel earlier D A t :
  not_var t -> run earlier fuel [] (j_ty D A) = fine -> run earlier fuel [] (j_tm D t A) = fine ->
  check_definition fuel earlier (Opaque D A t) = registry_ok.
Proof.
  intros nonvariable type_check body_check. unfold check_definition.
  rewrite (Logic.proj2 (opaque_body_nonvariable (Opaque D A t)) nonvariable).
  cbn [arity result body all_fine]. now rewrite type_check, body_check.
Qed.

Local Lemma check_definitions_from_app fuel earlier first second :
  check_definitions_from fuel earlier (first ++ second) =
  match check_definitions_from fuel earlier first with
  | registry_ok => check_definitions_from fuel (earlier ++ first) second
  | failure => failure
  end.
Proof.
  induction first as [|o first IH] in earlier |- *.
  - cbn [app check_definitions_from]. now rewrite app_nil_r.
  - cbn [app check_definitions_from].
    destruct (check_definition fuel earlier o); try reflexivity.
    rewrite IH. now rewrite <- app_assoc.
Qed.

(* At a fixed fuel, admission needs successful judgment checks only for the
   declarations in this registry, each checked against its own prefix. *)
Theorem check_definitions_complete fuel Σ :
  definitions_ok Σ ->
  (forall earlier o later, Σ = earlier ++ o :: later ->
    run earlier fuel [] (j_ty (arity o) (result o)) = fine /\
    run earlier fuel [] (j_tm (arity o) (body o) (result o)) = fine) ->
  check_definitions fuel Σ = registry_ok.
Proof.
  intros admitted. induction admitted as [|earlier D A t admitted IH body_ok type_ok nonvariable].
  - reflexivity.
  - intros complete. unfold check_definitions in *.
    rewrite check_definitions_from_app, IH.
    + cbn [app check_definitions_from].
      destruct (complete earlier (Opaque D A t) [] eq_refl) as [type_check body_check].
      now rewrite check_definition_complete.
    + intros prefix o later same. apply (complete prefix o (later ++ [Opaque D A t])).
      now rewrite same, <- app_assoc.
Qed.
