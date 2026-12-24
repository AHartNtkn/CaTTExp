(* Read membership of the original family arrow from a literal declaration
   with an identity middle leg. The two witnesses move along its unitor. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.Cells
  Core.FibData Core.Equations Core.Subst Core.UniverseDeclarations Core.UniverseClosureChecking
  Core.UniverseIdentityDiagram Core.UniverseProgramSpecification Core.UniverseClosureFields
  Core.UniverseMembershipTransport Core.UniverseAvailability Core.UniverseFamilyFields.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule declaration_name).
Local Definition original_arrow := mp (v 3) (v 0) (v 4).
Local Definition right_unitor := one_r cell original_arrow.
Local Lemma unitor_ok :
  ok_tm K T family_over_groupoid_context (pf right_unitor) (eq_ty right_unitor).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma composed_arrow_ok :
  ok_tm K T family_over_groupoid_context (lhs right_unitor) (ob 3 0).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition identity_closure_result state family s :=
  UniverseClosureFields.closure_result state family (compose identity_closure_diagram s).

Definition identity_closure_membership_arguments state family s :=
  let B := sub_lookup s 0 in
  let A := sub_lookup s 3 in
  let f := sub_lookup s 4 in
  let n := length (declaration_fields state) in
  declared_membership_transport_arguments family A B (comp A B f B (unit_ star B))
    (entry n 0) (entry n 1) f (subst_tm (pf right_unitor) s).

Theorem literal_identity_closure_membership state family s base total :
  declarations_formed state ->
  In family (universe_families state) ->
  ok_sub K (declaration_table (declaration_fields state)) empty s family_over_groupoid_context ->
  literal_declaration state (Close family (compose identity_closure_diagram s) base total)
    (identity_closure_result state family s) ->
  let A := sub_lookup s 3 in
  let B := sub_lookup s 0 in
  let f := sub_lookup s 4 in
  let next := identity_closure_result state family s in
  let args := identity_closure_membership_arguments state family s in
  let moved := subst_tm transported_membership_comparison args in
  let T := declaration_table (declaration_fields next) in
  (ok_tm K T empty moved (declared_membership_comparison_type family A B f) *
   ok_tm K T empty (subst_tm membership_transport_arrow args)
     (declared_membership_arrow_type family A B f moved))%type.
Proof.
  intros formed known typed close. cbv zeta.
  set (next := identity_closure_result state family s).
  assert (next_formed : declarations_formed next).
  { eapply (literal_program_formed state [Close family (compose identity_closure_diagram s) base total]).
    - exact formed.
    - eapply literal_cons; [exact close|constructor]. }
  assert (again : In family (universe_families next)) by exact known.
  assert (more : includes_fields (declaration_fields state) (declaration_fields next)).
  { apply includes_append. }
  assert (scope : ctx_in family_over_groupoid_context = true) by reflexivity.
  assert (A : ok_tm K (declaration_table (declaration_fields state)) empty (sub_lookup s 3) star)
    by exact (var_subst K _ _ _ _ typed scope 3 star eq_refl).
  assert (B : ok_tm K (declaration_table (declaration_fields state)) empty (sub_lookup s 0) star)
    by exact (var_subst K _ _ _ _ typed scope 0 star eq_refl).
  assert (f : ok_tm K (declaration_table (declaration_fields state)) empty (sub_lookup s 4)
    (hom (sub_lookup s 3) (sub_lookup s 0)))
    by exact (var_subst K _ _ _ _ typed scope 4 (ob 3 0) eq_refl).
  assert (ordinary : includes_fields [] (declaration_fields state))
    by (intros [|n] i X; discriminate).
  pose proof (tm_subst K (declaration_table (declaration_fields state)) _ _ _
    typed scope _ _ (declaration_tm_weaken _ _ _ _ _ ordinary unitor_ok)) as eta.
  pose proof (tm_subst K (declaration_table (declaration_fields state)) _ _ _
    typed scope _ _ (declaration_tm_weaken _ _ _ _ _ ordinary composed_arrow_ok)) as composite_typed.
  destruct (literal_closure_fields_typed state family (compose identity_closure_diagram s)
    base total empty formed close) as [old_c old_d].
  unfold identity_closure_membership_arguments.
  exact (declared_membership_transport next family empty _ _ _ _ _ _ _ next_formed again
    (declaration_tm_weaken _ _ _ _ _ more A) (declaration_tm_weaken _ _ _ _ _ more B)
    (declaration_tm_weaken _ _ _ _ _ more composite_typed) old_c old_d
    (declaration_tm_weaken _ _ _ _ _ more f) (declaration_tm_weaken _ _ _ _ _ more eta)).
Qed.

Print Assumptions literal_identity_closure_membership.

Local Lemma available_field es n i A :
  field_type es n i = Some A -> available_tm es (entry n i) = true.
Proof.
  intros found. cbn [entry available_tm available available_data available_sub].
  now rewrite found.
Qed.

Theorem identity_closure_membership_arguments_available state family s :
  declarations_formed state ->
  In family (universe_families state) ->
  available_sub (declaration_fields state) s = true ->
  available_sub (declaration_fields (identity_closure_result state family s))
    (identity_closure_membership_arguments state family s) = true.
Proof.
  intros formed known source.
  set (older := declaration_fields state).
  set (newer := declaration_fields (identity_closure_result state family s)).
  set (n := length older).
  assert (more : includes_fields older newer) by apply includes_append.
  pose proof (proj1 (proj2 (proj2 (proj2 (available_more _ _ more)))) _ source) as names.
  pose proof (proj1 (proj2 (available_substitution newer))) as put.
  assert (unitor : available_tm newer (subst_tm (pf right_unitor) s) = true).
  { apply put; [vm_compute; reflexivity|exact names]. }
  assert (composite : available_tm newer (subst_tm (lhs right_unitor) s) = true).
  { apply put; [vm_compute; reflexivity|exact names]. }
  destruct (declared_family_types _ _ formed known) as [label_type [total_type map_type]].
  pose proof (available_field _ _ _ _ (more _ _ _ label_type)) as label_ok.
  pose proof (available_field _ _ _ _ (more _ _ _ total_type)) as total_ok.
  pose proof (available_field _ _ _ _ (more _ _ _ map_type)) as map_ok.
  assert (first : available_tm newer (entry n 0) = true).
  { eapply available_field. unfold newer, identity_closure_result, UniverseClosureFields.closure_result, field_type.
    cbn [declaration_fields]. unfold n. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
  assert (second : available_tm newer (entry n 1) = true).
  { eapply available_field. unfold newer, identity_closure_result, UniverseClosureFields.closure_result, field_type.
    cbn [declaration_fields]. unfold n. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
  unfold identity_closure_membership_arguments, declared_membership_transport_arguments,
    membership_transport_arguments, generated_family.
  change (available_sub newer
    (subs [sub_lookup s 3; sub_lookup s 0; subst_tm (lhs right_unitor) s;
      entry family 3; entry family 0; entry family 4; entry n 0; entry n 1; sub_lookup s 4;
      subst_tm (pf right_unitor) s]) = true).
  cbn [subs fold_left available_sub].
  now rewrite (available_sub_lookup _ _ 3 names), (available_sub_lookup _ _ 0 names),
    (available_sub_lookup _ _ 4 names), composite, total_ok, label_ok, map_ok, first, second, unitor.
Qed.

Theorem identity_closure_membership_available state family s :
  declarations_formed state ->
  In family (universe_families state) ->
  available_sub (declaration_fields state) s = true ->
  let es := declaration_fields (identity_closure_result state family s) in
  let args := identity_closure_membership_arguments state family s in
  available_tm es (subst_tm transported_membership_comparison args) = true /\
  available_tm es (subst_tm membership_transport_arrow args) = true.
Proof.
  intros formed known names. apply membership_transport_available.
  now apply identity_closure_membership_arguments_available.
Qed.

Print Assumptions identity_closure_membership_arguments_available.
Print Assumptions identity_closure_membership_available.
