(* A literal declaration over the terminal groupoid with an identity
   middle leg. Read membership for the original family in its registry. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.Cells
  Core.FibData Core.Contract Core.UniverseDeclarations Core.UniverseClosureChecking
  Core.UniverseIdentityDiagram Core.UniverseClosure Core.UniverseProgramSpecification Core.UniverseClosureFields
  Core.UniverseMembershipTransport Core.UniverseIdentityMembership Core.UniverseAvailability Core.TopGroupoid
  Core.UniverseIdentityClosure.
From CaTTExp Require Core.Fill.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Definition seed_state :=
  {| declaration_fields := [generated_fields 0 unit_object];
     universe_families := [0] |}.
Local Lemma seed_admitted :
  admit_declaration 60 empty_universe_state (Generate unit_object) = Some seed_state.
Proof.
  pose proof generation_at_terminal as admitted.
  change (admit_generation 60 [] unit_object = Some (declaration_fields seed_state)) in admitted.
  unfold admit_declaration. cbn [empty_universe_state declaration_fields].
  now rewrite admitted.
Qed.
Local Lemma seed_formed : declarations_formed seed_state.
Proof. exact (admit_declaration_sound _ _ _ _ no_declarations seed_admitted). Qed.

Local Definition sample_arguments : Sub K :=
  subs ([unit_object] ++ map (fun x => relabel_tm include_fill (Fill.in_tm x)) [top_c; top_r] ++
    [unit_object; unit_ star unit_object]).
Local Definition diagram := compose identity_closure_diagram sample_arguments.
Local Definition test_fibre := fibre_at diagram base_fibre.
Local Definition presentation :=
  {| expression := SignatureObject test_fibre;
     compared_fibre := refl_ (@rule declaration_name) star test_fibre;
     object_memberships := repeat (entry 0 5, entry 0 6) 3 |}.
Local Lemma arguments_ok :
  ok_sub K (declaration_table (declaration_fields seed_state)) empty sample_arguments
    family_over_groupoid_context.
Proof.
  apply (check_sub_sound K _ (check_premises K _ 60) (check_premises_sound K _ 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma presentation_ok :
  literal_presentation_formed (declaration_fields seed_state) 0
    (point_context diagram 0) test_fibre presentation.
Proof.
  apply (check_literal_presentation_sound 60). vm_compute. reflexivity.
Qed.
Local Definition next := identity_closure_result seed_state 0 sample_arguments.
Example terminal_identity_closure :
  literal_declaration seed_state (Close 0 diagram presentation presentation) next.
Proof.
  apply literal_close_from_formed.
  - exact seed_formed.
  - cbn. now left.
  - vm_compute. reflexivity.
  - exact (identity_closure_diagram_at _ _ _ arguments_ok).
  - exact presentation_ok.
  - exact presentation_ok.
Qed.

Local Definition args := identity_closure_membership_arguments seed_state 0 sample_arguments.
Local Definition moved := subst_tm transported_membership_comparison args.

Example terminal_identity_membership :
  let T := declaration_table (declaration_fields next) in
  let f := unit_ star unit_object in
  (ok_tm K T empty moved (declared_membership_comparison_type 0 unit_object unit_object f) *
   ok_tm K T empty (subst_tm membership_transport_arrow args)
     (declared_membership_arrow_type 0 unit_object unit_object f moved))%type.
Proof.
  exact (literal_identity_closure_membership seed_state 0 sample_arguments presentation presentation
    seed_formed (or_introl eq_refl) arguments_ok terminal_identity_closure).
Qed.

Example terminal_identity_membership_names :
  available_tm (declaration_fields next) moved = true /\
  available_tm (declaration_fields next) (subst_tm membership_transport_arrow args) = true.
Proof.
  apply (identity_closure_membership_available seed_state 0 sample_arguments seed_formed).
  - now left.
  - vm_compute. reflexivity.
Qed.

Print Assumptions terminal_identity_closure.
Print Assumptions terminal_identity_membership.
Print Assumptions terminal_identity_membership_names.

Definition terminal_automatic_identity_program :=
  [Close 0 diagram (identity_base_presentation sample_arguments) presentation].

Example terminal_automatic_identity_closure :
  literal_program seed_state terminal_automatic_identity_program next.
Proof.
  assert (names : available_sub (declaration_fields seed_state) sample_arguments = true)
    by (vm_compute; reflexivity).
  exact (fst (fst (identity_closure_membership_once seed_state 0 sample_arguments presentation
    seed_formed (or_introl eq_refl) arguments_ok names presentation_ok))).
Qed.

Example terminal_automatic_identity_checker :
  exists fuel, check_declarations fuel seed_state terminal_automatic_identity_program = Some next.
Proof.
  destruct (literal_program_checker_witness _ _ _ terminal_automatic_identity_closure) as [fuel accepts].
  now exists fuel.
Qed.

Print Assumptions terminal_automatic_identity_closure.
Print Assumptions terminal_automatic_identity_checker.
