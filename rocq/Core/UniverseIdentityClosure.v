(* Identity closure is one literal declaration. Its first fibre uses the
   terminal presentation; the supplied presentation is for the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Subst Core.Desc Core.UniverseClosure
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.UniverseProgramSpecification
  Core.UniverseAvailability Core.UniverseClosureFields Core.UniverseIdentityDiagram
  Core.UniverseIdentityMembership Core.UniverseMembershipTransport.
From CaTTExp Require Import Core.IdentityFibrePresentation.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Definition declarations := @declaration_table.
Local Definition diagram (s : Sub K) := compose identity_closure_diagram s.
Local Definition base (s : Sub K) := sub_lookup s 0.

Local Lemma point_ok es G :
  ok_tm K (declarations es) G unit_object star.
Proof.
  assert (raw : ok_tm K (declarations []) empty unit_object star).
  { refine (snd (checks_sound K (declarations []) 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (more : includes_fields [] es) by (intros [|n] i B; discriminate).
  assert (trivial : ok_sub K (declarations es) G sub_empty empty) by constructor.
  exact (tm_subst K _ _ _ _ trivial eq_refl _ _
    (declaration_tm_weaken _ _ _ _ _ more raw)).
Qed.

Definition identity_base_presentation s := identity_fibre_presentation (base s) (var 0).

Theorem identity_closure_literal state family s total :
  declarations_formed state ->
  In family (universe_families state) ->
  let es := declaration_fields state in
  ok_sub K (declarations es) empty s family_over_groupoid_context ->
  available_sub es s = true ->
  literal_presentation_formed es family
    (point_context (diagram s) 3) (fibre_at (diagram s) total_fibre) total ->
  literal_declaration state
    (Close family (diagram s) (identity_base_presentation s) total)
    {| declaration_fields := es ++ [closure_fields es family (diagram s)];
       universe_families := universe_families state |}.
Proof.
  intros formed member. cbv zeta. intros typed available total_ok.
  pose proof (identity_closure_diagram_at _ _ _ typed) as diagram_ok.
  apply literal_close_from_formed; try assumption.
  - apply (proj2 (proj2 (available_substitution _))).
    + vm_compute. reflexivity.
    + exact available.
  - set (es := declaration_fields state).
    set (G := point_context (diagram s) 0).
    assert (scope : ctx_in family_over_groupoid_context = true) by reflexivity.
    assert (B_typed : ok_tm K (declarations es) empty (base s) star).
    { exact (var_subst K _ _ _ _ typed scope 0 star eq_refl). }
    assert (formed_point : ok_ctx K (declarations es) G).
    { change (ok_ctx K (declarations es) (extend empty (hom unit_object (base s)))).
      constructor; [constructor|].
      apply ok_arr; [reflexivity|constructor|exact (point_ok _ _)|exact B_typed]. }
    assert (inclusion : ok_sub K (declarations es) G sub_empty empty) by constructor.
    assert (B_in_point : ok_tm K (declarations es) G (base s) star).
    { pose proof (tm_subst K _ _ _ _ inclusion eq_refl _ _ B_typed) as weakened.
      exact (eq_rect _ (fun t => ok_tm K (declarations es) G t star)
        weakened _ (proj1 (proj2 (subst_ids 0)) (base s))). }
    change (literal_presentation_formed es family G (identity_fibre (base s) (var 0))
      (identity_fibre_presentation (base s) (var 0))).
    apply identity_fibre_presentation_formed; try assumption.
    + now apply available_sub_lookup.
    + now apply ok_var.
Qed.

Print Assumptions identity_closure_literal.

Theorem identity_closure_membership_once state family s total :
  declarations_formed state ->
  In family (universe_families state) ->
  let es := declaration_fields state in
  ok_sub K (declarations es) empty s family_over_groupoid_context ->
  available_sub es s = true ->
  literal_presentation_formed es family
    (point_context (diagram s) 3) (fibre_at (diagram s) total_fibre) total ->
  let next := identity_closure_result state family s in
  let args := identity_closure_membership_arguments state family s in
  let c := subst_tm transported_membership_comparison args in
  let d := subst_tm membership_transport_arrow args in
  let A := sub_lookup s 3 in
  let B := sub_lookup s 0 in
  let f := sub_lookup s 4 in
  let T := declarations (declaration_fields next) in
  (literal_program state [Close family (diagram s) (identity_base_presentation s) total] next *
   (available_tm (declaration_fields next) c = true /\
    available_tm (declaration_fields next) d = true) *
   (ok_tm K T empty c (declared_membership_comparison_type family A B f) *
    ok_tm K T empty d (declared_membership_arrow_type family A B f c)))%type.
Proof.
  intros formed known. cbv zeta. intros typed names presentation.
  pose proof (identity_closure_literal state family s total
    formed known typed names presentation) as close.
  split.
  - split.
    + eapply literal_cons; [exact close|constructor].
    + exact (identity_closure_membership_available state family s formed known names).
  - exact (literal_identity_closure_membership state family s (identity_base_presentation s) total
      formed known typed close).
Qed.

Print Assumptions identity_closure_membership_once.
