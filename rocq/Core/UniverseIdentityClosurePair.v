(* Two independently presented families can use identity closure in one
   extended registry, with each pair of membership witnesses available. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Subst Core.UniverseAvailability Core.UniverseDeclarations Core.UniverseClosure
  Core.UniverseClosureChecking Core.UniverseProgramSpecification Core.UniverseIdentityDiagram
  Core.UniverseIdentityClosure Core.UniverseIdentityMembership Core.UniverseMembershipTransport.
From CaTTExp Require Import Core.UniversePresentationExtension.
Import ListNotations.
Local Abbreviation K := (head declaration_name).
Local Definition diagram (s : Sub K) := compose identity_closure_diagram s.
Local Definition closure family s total := Close family (diagram s) (identity_base_presentation s) total.
Local Definition premise state family s total :=
  literal_presentation_formed (declaration_fields state) family
    (point_context (diagram s) 3) (fibre_at (diagram s) total_fibre) total.
Local Definition closed_family state s :=
  ok_sub K (declaration_table (declaration_fields state)) empty s family_over_groupoid_context.
Local Definition member_comparison state family s :=
  subst_tm transported_membership_comparison (identity_closure_membership_arguments state family s).
Local Definition member_arrow state family s :=
  subst_tm membership_transport_arrow (identity_closure_membership_arguments state family s).
Local Definition membership state origin family s :=
  let c := member_comparison origin family s in
  let d := member_arrow origin family s in
  let A := sub_lookup s 3 in let B := sub_lookup s 0 in let f := sub_lookup s 4 in
  let T := declaration_table (declaration_fields state) in
  ((available_tm (declaration_fields state) c = true /\ available_tm (declaration_fields state) d = true) *
   (ok_tm K T empty c (declared_membership_comparison_type family A B f) *
    ok_tm K T empty d (declared_membership_arrow_type family A B f c)))%type.

Theorem literal_identity_closure_pair state family s t left right :
  declarations_formed state ->
  In family (universe_families state) ->
  closed_family state s -> available_sub (declaration_fields state) s = true ->
  closed_family state t -> available_sub (declaration_fields state) t = true ->
  premise state family s left -> premise state family t right ->
  let middle := identity_closure_result state family s in
  let final := identity_closure_result middle family t in
  (literal_program state [closure family s left; closure family t right] final *
   membership final state family s * membership final middle family t)%type.
Proof.
  intros formed known s_ok s_names t_ok t_names left_ok right_ok. cbv zeta.
  set (middle := identity_closure_result state family s).
  destruct (identity_closure_membership_once state family s left formed known s_ok s_names left_ok)
    as [[first s_visible] s_typed].
  pose proof (literal_program_includes _ _ _ first) as more.
  assert (middle_formed : declarations_formed middle) by exact (literal_program_formed _ _ _ formed first).
  assert (middle_known : In family (universe_families middle))
    by exact (literal_program_preserves_family _ _ _ _ first known).
  assert (t_middle : closed_family middle t)
    by exact (declaration_sub_weaken _ _ _ _ _ more t_ok).
  assert (t_visible : available_sub (declaration_fields middle) t = true)
    by exact (proj1 (proj2 (proj2 (proj2 (available_more _ _ more)))) _ t_names).
  assert (right_middle : premise middle family t right)
    by exact (literal_presentation_weaken _ _ _ _ _ _ more right_ok).
  destruct (identity_closure_membership_once middle family t right middle_formed middle_known
    t_middle t_visible right_middle) as [[second t_final_names] t_final_typed].
  split.
  - split.
    + exact (literal_program_append _ _ _ _ _ first second).
    + pose proof (literal_program_includes _ _ _ second) as forward.
      pose proof (proj1 (proj2 (available_more _ _ forward))) as names.
      destruct s_visible as [value_name law_name]. destruct s_typed as [value law].
      split.
      * exact (conj (names _ value_name) (names _ law_name)).
      * exact (declaration_tm_weaken _ _ _ _ _ forward value,
               declaration_tm_weaken _ _ _ _ _ forward law).
  - exact (t_final_names, t_final_typed).
Qed.
Print Assumptions literal_identity_closure_pair.
