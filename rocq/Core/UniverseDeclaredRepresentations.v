(* The representation projection at ordinary family arguments in a formed
   declaration registry. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Subst Core.UniverseFamilyMaps Core.UniverseEquivalences
  Core.UniverseClosure Core.UniverseDeclarations Core.UniverseClosureChecking.
From CaTTExp Require Import Core.UniverseFamilyFields.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Definition representation_arguments := relabel_ctx include_fill family_map_parameters.
Local Definition carrier := relabel_tm include_fill (representations (ids 6)).
Local Definition projection := relabel_tm include_fill (representation_projection (ids 6)).
Local Lemma carrier_ok : ok_tm K T representation_arguments carrier star.
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma projection_ok : ok_tm K T representation_arguments projection (hom carrier (var 1)).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Lemma representation_arguments_ok state family G A B f :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  ok_tm K T G A star -> ok_tm K T G B star -> ok_tm K T G f (hom A B) ->
  ok_sub K T G (subs ([A; B; f] ++ generated_family family)) representation_arguments.
Proof.
  intros formed member. cbv zeta. intros source target map.
  destruct (declared_family_typed state family G formed member) as [[labels decoded] family_map].
  apply ok_snoc; [|exact family_map].
  apply ok_snoc; [|exact labels].
  apply ok_snoc; [|exact decoded].
  apply ok_snoc; [|exact map].
  apply ok_snoc; [|exact target].
  apply ok_snoc; [constructor|exact source].
Qed.

Definition declared_representation_carrier family A B f :=
  hd (var 0) (representation_data family A B f).

Definition declared_representation_projection family A B f :=
  nth 2 (representation_data family A B f) (var 0).

Theorem declared_representation_typed state family G A B f :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  ok_tm K T G A star -> ok_tm K T G B star -> ok_tm K T G f (hom A B) ->
  (ok_tm K T G (declared_representation_carrier family A B f) star *
   ok_tm K T G (declared_representation_projection family A B f)
     (hom (declared_representation_carrier family A B f) B))%type.
Proof.
  intros formed member. cbv zeta. intros source target map.
  pose proof (representation_arguments_ok _ _ _ _ _ _ formed member source target map) as args.
  assert (more : includes_fields [] (declaration_fields state)) by (intros [|n] i C; discriminate).
  assert (scope : ctx_in representation_arguments = true) by reflexivity.
  split.
  - exact (tm_subst K _ _ _ _ args scope _ _ (declaration_tm_weaken _ _ _ _ _ more carrier_ok)).
  - exact (tm_subst K _ _ _ _ args scope _ _ (declaration_tm_weaken _ _ _ _ _ more projection_ok)).
Qed.

Local Definition composite := relabel_tm include_fill UniverseClosure.composite.
Local Lemma composite_ok : ok_tm K T declaration_diagram composite (ob 5 0).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem declared_composite_representation_typed state family diagram :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  ok_sub K T empty diagram declaration_diagram ->
  let base := sub_lookup diagram 0 in
  let total := sub_lookup diagram 5 in
  let map := subst_tm composite diagram in
  (ok_tm K T empty (declared_representation_carrier family total base map) star *
   ok_tm K T empty (declared_representation_projection family total base map)
     (hom (declared_representation_carrier family total base map) base))%type.
Proof.
  intros formed member. cbv zeta. intros args.
  assert (more : includes_fields [] (declaration_fields state)) by (intros [|n] i C; discriminate).
  assert (scope : ctx_in declaration_diagram = true) by reflexivity.
  apply (declared_representation_typed _ _ _ _ _ _ formed member).
  - exact (var_subst K _ _ _ _ args scope 5 star eq_refl).
  - exact (var_subst K _ _ _ _ args scope 0 star eq_refl).
  - exact (tm_subst K _ _ _ _ args scope _ _ (declaration_tm_weaken _ _ _ _ _ more composite_ok)).
Qed.

Print Assumptions declared_representation_typed.
Print Assumptions declared_composite_representation_typed.
