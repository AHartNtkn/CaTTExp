(* Closed declaration programs checked by the ordinary kernel table. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Brep Core.Kernel Core.Contract Core.Structures Core.FibData Core.StructureNames
  Core.UniverseDeclarations Core.UniverseClosure Core.UniverseClosureChecking
  Core.UniverseBodySubstitution Core.Maps.
From CaTTExp Require Core.Desc Core.FillFormers Core.TopGroupoid.
Import ListNotations.

Local Abbreviation K := (head declaration_name).

Definition terminal_diagram : Sub K :=
  relabel_sub include_fill (Fill.in_sub
    (compose (compose GroupoidFibrations.fibration TopGroupoid.over_top)
      (subs [TopGroupoid.top_]))).

Definition terminal_closure_diagram : Sub K :=
  let grp := map (fun t => relabel_tm include_fill (Fill.in_tm t))
    [TopGroupoid.top_c; TopGroupoid.top_r] in
  let bang := subst_tm map_to_unit (subs [unit_object]) in
  subs ([unit_object] ++ grp ++ [unit_object; bang] ++ skipn 1 (sub_list terminal_diagram)).

Definition reflexive_presentation (X : Tm K) witnesses : fibre_presentation :=
  {| expression := SignatureObject X;
     compared_fibre := refl_ (@rule declaration_name) star X;
     object_memberships := witnesses |}.

Definition terminal_base_fibre := fibre_at terminal_closure_diagram base_fibre.
Definition terminal_total_fibre := fibre_at terminal_closure_diagram total_fibre.
Definition seed_membership := (entry 0 5, entry 0 6).

Example terminal_base_slots :
  external_objects 60 1 (SignatureObject terminal_base_fibre) =
    Some [unit_object; unit_object; unit_object].
Proof. vm_compute. reflexivity. Qed.

Example terminal_total_slots :
  external_objects 60 1 (SignatureObject terminal_total_fibre) =
    Some [unit_object; unit_object; unit_object].
Proof. vm_compute. reflexivity. Qed.

Definition base_presentation :=
  reflexive_presentation terminal_base_fibre (repeat seed_membership 3).
Definition total_presentation :=
  reflexive_presentation terminal_total_fibre (repeat seed_membership 3).
Definition terminal_closure_command :=
  Close 0 terminal_closure_diagram base_presentation total_presentation.

Example closure_cannot_precede_its_family :
  check_universe_program 60 [terminal_closure_command; Generate unit_object] = None.
Proof. reflexivity. Qed.

Definition terminal_generation : registry := [generated_fields 0 unit_object].

Example terminal_diagram_checked :
  check_diagram 60 terminal_generation terminal_closure_diagram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma terminal_generation_checked :
  admit_generation 60 [] unit_object = Some terminal_generation.
Proof. exact generation_at_terminal. Qed.

Lemma terminal_base_checked :
  check_presentation 60 terminal_generation 0 (point_context terminal_closure_diagram 0)
    terminal_base_fibre base_presentation = true.
Proof. vm_compute. reflexivity. Qed.

Lemma terminal_total_checked :
  check_presentation 60 terminal_generation 0 (point_context terminal_closure_diagram 3)
    terminal_total_fibre total_presentation = true.
Proof. exact terminal_base_checked. Qed.

Lemma terminal_closure_fields_checked :
  check_fields 60 terminal_generation []
    (closure_fields terminal_generation 0 terminal_closure_diagram) = true.
Proof. vm_compute. reflexivity. Qed.

Local Ltac expose_closure :=
  unfold check_universe_program;
  cbn [check_declarations admit_declaration declaration_fields universe_families
    empty_universe_state terminal_closure_command];
  rewrite terminal_generation_checked;
  cbn [check_declarations admit_declaration declaration_fields universe_families app length];
  unfold check_closure;
  cbn [declaration_fields universe_families existsb Nat.eqb andb];
  rewrite terminal_diagram_checked;
  fold terminal_base_fibre terminal_total_fibre;
  rewrite terminal_base_checked.

Example terminal_closure_checked :
  check_universe_program 60 [Generate unit_object; terminal_closure_command] =
  Some {| declaration_fields := terminal_generation ++
           [closure_fields terminal_generation 0 terminal_closure_diagram];
         universe_families := [0] |}.
Proof.
  expose_closure. now rewrite terminal_total_checked, terminal_closure_fields_checked.
Qed.

Example closure_rejects_missing_evidence :
  check_universe_program 60
    [Generate unit_object;
     Close 0 terminal_closure_diagram base_presentation
       (reflexive_presentation terminal_total_fibre [])] = None.
Proof.
  expose_closure. unfold check_presentation, reflexive_presentation.
  cbn [expression object_memberships].
  change (len (point_context terminal_closure_diagram 3)) with 1.
  now rewrite terminal_total_slots, Bool.andb_false_r.
Qed.

Example closure_rejects_circular_evidence :
  check_universe_program 60
    [Generate unit_object;
     Close 0 terminal_closure_diagram base_presentation
       (reflexive_presentation terminal_total_fibre (repeat (entry 1 0, entry 1 1) 3))] = None.
Proof.
  expose_closure. unfold check_presentation, reflexive_presentation.
  cbn [expression object_memberships].
  change (len (point_context terminal_closure_diagram 3)) with 1.
  rewrite terminal_total_slots. cbn [repeat check_memberships check_membership check_local
    available_tm available_sub available_data entry available field_type terminal_generation andb].
  now rewrite Bool.andb_false_r.
Qed.

Example hierarchy_checks_in_mixed_program :
  check_universe_program 60 [Generate unit_object; Generate (entry 0 0)] =
  Some {| declaration_fields := terminal_generation ++ [generated_fields 1 (entry 0 0)];
         universe_families := [0; 1] |}.
Proof. vm_compute. reflexivity. Qed.

Example open_signature_parameter_reads_its_presentation :
  external_objects 60 0
    (SignatureObject (relabel_tm include_fill (Fill.in_tm FillFormers.NN))) = Some [].
Proof. vm_compute. reflexivity. Qed.

Example fixed_object_reads_one_membership :
  external_objects 60 0 (ExternalObject unit_object) = Some [unit_object].
Proof. reflexivity. Qed.

Example escaped_slot_is_refused :
  external_objects 60 0 (ExternalObject (var 0)) = None.
Proof. reflexivity. Qed.

Print Assumptions terminal_closure_checked.
Print Assumptions closure_rejects_circular_evidence.
Print Assumptions hierarchy_checks_in_mixed_program.

(* A last target may use a pullback of its own carrier maps over a fixed base. *)
Definition pullback_target_signature : Ctx K :=
  ctx_of [star; star; ob 1 0;
    hom (var 1) (Desc.pull (@structure declaration_name) (var 1) (var 0) (var 2) (var 1) (var 2))].

Definition pullback_target_object : Tm K :=
  at_head (@structure declaration_name) StructureNames.s_form false 1 1
    (sig_ix pullback_target_signature) (subs [unit_object]).

Example pullback_target_is_well_typed :
  Typing.checks K (declaration_table []) 60 empty pullback_target_object star = true.
Proof. vm_compute. reflexivity. Qed.

Example pullback_target_reads_the_fixed_base :
  external_objects 60 0 (SignatureObject pullback_target_object) = Some [unit_object].
Proof. vm_compute. reflexivity. Qed.

(* The second opaque field has a type that mentions the first field. *)
Local Abbreviation dependent_registry := ([[star; hom (entry 0 0) (entry 0 0)]] : registry).
Local Definition body (_ j : nat) : Tm K :=
  match j with 0 => unit_object | _ => unit_ star unit_object end.
Local Abbreviation translated := (declaration_body_map dependent_registry body).

Local Lemma closed_body_lookup n j A : field_type dependent_registry n j = Some A ->
  ok_tm K (declaration_table []) empty (body n j) (map_ty translated A).
Proof.
  intros found.
  destruct n as [|[|n]], j as [|[|[|j]]];
    cbn [field_type nth_error] in found; try discriminate;
    injection found as <-;
    refine (snd (checks_sound K (declaration_table []) 30 _ _ _ _));
    vm_compute; reflexivity.
Qed.

Example dependent_field_substitution :
  ok_tm K (declaration_table []) empty (map_tm translated (entry 0 1))
    (hom unit_object unit_object).
Proof.
  change (ok_tm K (declaration_table []) (map_ctx translated empty)
    (map_tm translated (entry 0 1)) (map_ty translated (hom (entry 0 0) (entry 0 0)))).
  apply (declaration_body_substitution_tm dependent_registry [] body closed_body_lookup).
  refine (snd (checks_sound K (declaration_table dependent_registry) 30 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions dependent_field_substitution.
