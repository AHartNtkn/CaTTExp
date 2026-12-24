(* The two conclusion fields of literal closure are formed in a formed
   declaration program as soon as the diagram and family are supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Subst Core.UniverseFamilyMaps Core.UniverseEquivalences
  Core.UniverseClosure Core.UniverseDeclarations Core.UniverseClosureChecking.
From CaTTExp Require Import Core.UniverseAvailability Core.UniverseFamilyFields
  Core.UniverseDeclaredRepresentations Core.UniverseMembershipFields Core.UniverseProgramSpecification.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Definition composite := relabel_tm include_fill UniverseClosure.composite.
Local Definition carrier := relabel_tm include_fill (representations (ids 6)).
Local Definition projection := relabel_tm include_fill (representation_projection (ids 6)).

Local Lemma composite_representation_available state family diagram :
  declarations_formed state ->
  In family (universe_families state) ->
  let es := declaration_fields state in
  available_sub es diagram = true ->
  let total := sub_lookup diagram 5 in
  let base := sub_lookup diagram 0 in
  let map := subst_tm composite diagram in
  available_sub es (subs (representation_data family total base map)) = true.
Proof.
  intros formed member. cbv zeta. intros provided_names.
  set (es := declaration_fields state).
  set (total := sub_lookup diagram 5).
  set (base := sub_lookup diagram 0).
  set (map := subst_tm composite diagram).
  set (arguments := subs ([total; base; map] ++ generated_family family)).
  pose proof (available_sub_lookup es _ 5 provided_names) as total_available.
  pose proof (available_sub_lookup es _ 0 provided_names) as base_available.
  change (available_tm es total = true) in total_available.
  change (available_tm es base = true) in base_available.
  pose proof (proj1 (proj2 (available_substitution es))) as put.
  assert (map_available : available_tm es map = true).
  { apply put; [vm_compute; reflexivity|exact provided_names]. }
  destruct (declared_family_types _ _ formed member) as [labels [decoded family_map]].
  assert (field_available : forall i A, field_type es family i = Some A ->
    available_tm es (entry family i) = true).
  { intros i A found. cbn [entry available_tm available_data available_sub available].
    now rewrite found. }
  assert (arguments_available : available_sub es arguments = true).
  { unfold arguments, generated_family. cbn [app subs fold_left available_sub].
    now rewrite total_available, base_available, map_available,
      (field_available _ _ decoded), (field_available _ _ labels), (field_available _ _ family_map). }
  change (available_sub es
    (subs [subst_tm carrier arguments; base; subst_tm projection arguments]) = true).
  cbn [subs fold_left available_sub].
  rewrite (put carrier arguments), base_available, (put projection arguments); try reflexivity.
  all: try exact arguments_available; vm_compute; reflexivity.
Qed.

Theorem literal_closure_fields_formed state family diagram :
  declarations_formed state ->
  In family (universe_families state) ->
  available_sub (declaration_fields state) diagram = true ->
  ok_sub K (declaration_table (declaration_fields state)) empty diagram declaration_diagram ->
  fields_formed (declaration_fields state) [] (closure_fields (declaration_fields state) family diagram).
Proof.
  intros formed member available args.
  pose proof (composite_representation_available _ _ _ formed member available) as names.
  pose proof (declared_composite_representation_typed _ _ _ formed member args) as [carrier_ok projection_ok].
  set (es := declaration_fields state).
  set (base := sub_lookup diagram 0).
  set (total := sub_lookup diagram 5).
  set (map := subst_tm composite diagram).
  set (R := declared_representation_carrier family total base map).
  set (r := declared_representation_projection family total base map).
  assert (base_ok : ok_tm K (declaration_table es) empty base star).
  { assert (scope : ctx_in declaration_diagram = true) by reflexivity.
    exact (var_subst K _ _ _ _ args scope 0 star eq_refl). }
  change (fields_formed es []
    [member_type 0 (subs [R; base; r]);
     member_type 1 (subs [R; base; r; entry (length es) 0])]).
  exact (membership_fields_formed es R base r names carrier_ok base_ok projection_ok).
Qed.

Print Assumptions literal_closure_fields_formed.

Theorem literal_close_from_formed state family diagram base total :
  declarations_formed state ->
  In family (universe_families state) ->
  let es := declaration_fields state in
  available_sub es diagram = true ->
  ok_sub K (declaration_table es) empty diagram declaration_diagram ->
  literal_presentation_formed es family
    (point_context diagram 0) (fibre_at diagram base_fibre) base ->
  literal_presentation_formed es family
    (point_context diagram 3) (fibre_at diagram total_fibre) total ->
  literal_declaration state (Close family diagram base total)
    {| declaration_fields := es ++ [closure_fields es family diagram];
       universe_families := universe_families state |}.
Proof.
  intros formed member. cbv zeta. intros names typed input output.
  apply literal_close; try assumption.
  - exact (proj1 (sub_scope K _ _ _ _ typed)).
  - exact (literal_closure_fields_formed state family diagram formed member names typed).
Qed.

Print Assumptions literal_close_from_formed.

Local Definition closure_result state family diagram :=
  {| declaration_fields := declaration_fields state ++ [closure_fields (declaration_fields state) family diagram];
     universe_families := universe_families state |}.
Local Definition closure_result_substitution family diagram :=
  representation_data family (sub_lookup diagram 5) (sub_lookup diagram 0)
    (subst_tm composite diagram).

Theorem literal_closure_fields_typed state family diagram base total G :
  declarations_formed state ->
  literal_declaration state (Close family diagram base total) (closure_result state family diagram) ->
  let es := declaration_fields state in
  let n := length es in
  let T := declaration_table (declaration_fields (closure_result state family diagram)) in
  let members := closure_result_substitution family diagram in
  (ok_tm K T G (entry n 0) (member_type 0 (subs members)) *
   ok_tm K T G (entry n 1) (member_type 1 (subs (members ++ [entry n 0]))))%type.
Proof.
  intros prefix closure. cbv zeta.
  assert (formed : declarations_formed (closure_result state family diagram)).
  { eapply (literal_program_formed state [Close family diagram base total]); [exact prefix|].
    eapply literal_cons; [exact closure|constructor]. }
  split; apply declaration_entry_typed; [exact formed| |exact formed|];
    unfold field_type, closure_result; cbn [declaration_fields];
    rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity.
Qed.

Print Assumptions literal_closure_fields_typed.
