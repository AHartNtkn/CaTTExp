(* Type the two fields appended for membership, using the ordinary
   representation projection and the new field in the second type. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Subst Core.UniverseDeclarations Core.UniverseClosureChecking
  Core.UniverseMembership.
From CaTTExp Require Import Core.UniverseAvailability.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T0 := (declaration_table []).
Local Definition generic_carrier_type :=
  relabel_ty include_fill (image_comparison_type (var 0) (var 1) (var 2)).
Local Definition generic_arrow_type :=
  relabel_ty include_fill (image_arrow_type (var 0) (var 1) (var 2) (var 3)).
Local Definition carrier_prefix := ctx_of (K := K) [star; star; ob 0 1].
Local Definition arrow_prefix := extend carrier_prefix generic_carrier_type.
Local Lemma carrier_type_ok : ok_ty K T0 carrier_prefix generic_carrier_type.
Proof.
  apply (check_ty_sound K T0 (check_premises K T0 60) (check_premises_sound K T0 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma arrow_type_ok : ok_ty K T0 arrow_prefix generic_arrow_type.
Proof.
  apply (check_ty_sound K T0 (check_premises K T0 60) (check_premises_sound K T0 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma carrier_scope : ctx_in carrier_prefix = true.
Proof. reflexivity. Qed.
Local Lemma arrow_scope : ctx_in arrow_prefix = true.
Proof. vm_compute. reflexivity. Qed.

Theorem membership_fields_formed es R B r :
  available_sub es (subs [R; B; r]) = true ->
  ok_tm K (declaration_table es) empty R star ->
  ok_tm K (declaration_table es) empty B star ->
  ok_tm K (declaration_table es) empty r (hom R B) ->
  fields_formed es []
    [member_type 0 (subs [R; B; r]);
     member_type 1 (subs [R; B; r; entry (length es) 0])].
Proof.
  intros provided_names R_typed B_typed r_typed.
  set (input := subs [R; B; r]).
  set (first := member_type 0 input).
  set (more := es ++ [[first]]).
  set (proof_entry := entry (length es) 0).
  assert (args : ok_sub K (declaration_table es) empty input carrier_prefix).
  { apply ok_snoc; [|exact r_typed].
    apply ok_snoc; [|exact B_typed].
    apply ok_snoc; [constructor|exact R_typed]. }
  assert (empty_included : includes_fields [] es) by (intros [|n] i A; discriminate).
  assert (first_typed : ok_ty K (declaration_table es) empty first).
  { exact (ty_subst K _ _ _ _ args carrier_scope _
      (declaration_ty_weaken _ _ _ _ empty_included carrier_type_ok)). }
  assert (found : field_type more (length es) 0 = Some first).
  { unfold field_type, more. rewrite nth_error_app2 by reflexivity.
    now rewrite Nat.sub_diag. }
  assert (prefix : includes_fields es more) by apply includes_append.
  assert (open_prefix : includes_fields es (es ++ [[]])) by apply includes_append.
  assert (entry_typed : ok_tm K (declaration_table more) empty proof_entry first).
  { unfold proof_entry, entry. rewrite <- (proj1 (subst_ids (K := K) 0) first).
    eapply ok_former with (r := {| premises := []; arity := empty; result := first |}).
    - cbn [declaration_table term_rows declaration_rows]. now rewrite found.
    - constructor; [apply ok_is_ty; [constructor|]|constructor].
      exact (declaration_ty_weaken _ _ _ _ prefix first_typed).
    - constructor. }
  assert (arrow_args : ok_sub K (declaration_table more) empty
    (sub_extend input proof_entry) arrow_prefix).
  { apply ok_snoc; [|exact entry_typed].
    apply ok_snoc; [|exact (declaration_tm_weaken _ _ _ _ _ prefix r_typed)].
    apply ok_snoc; [|exact (declaration_tm_weaken _ _ _ _ _ prefix B_typed)].
    apply ok_snoc; [constructor|exact (declaration_tm_weaken _ _ _ _ _ prefix R_typed)]. }
  assert (more_included : includes_fields [] more) by (intros [|n] i A; discriminate).
  pose proof (ty_subst K _ _ _ _ arrow_args arrow_scope _
    (declaration_ty_weaken _ _ _ _ more_included arrow_type_ok)) as second_typed.
  assert (first_available : available_ty (es ++ [[]]) first = true).
  { apply (proj1 (available_substitution (es ++ [[]]))) with (A := generic_carrier_type).
    - vm_compute. reflexivity.
    - exact (proj1 (proj2 (proj2 (proj2 (available_more _ _ open_prefix)))) _ provided_names). }
  assert (second_available : available_ty more
    (member_type 1 (sub_extend input proof_entry)) = true).
  { apply (proj1 (available_substitution more)) with (A := generic_arrow_type).
    - vm_compute. reflexivity.
    - cbn [available_sub]. apply andb_true_iff. split.
      + exact (proj1 (proj2 (proj2 (proj2 (available_more _ _ prefix)))) _ provided_names).
      + cbn [proof_entry entry available_tm available available_data available_sub].
        now rewrite found. }
  constructor.
  - exact (ty_scope _ _ _ _ first_typed).
  - exact first_available.
  - exact (declaration_ty_weaken _ _ _ _ open_prefix first_typed).
  - constructor.
    + exact (ty_scope _ _ _ _ second_typed).
    + exact second_available.
    + exact second_typed.
    + constructor.
Qed.

Print Assumptions membership_fields_formed.
