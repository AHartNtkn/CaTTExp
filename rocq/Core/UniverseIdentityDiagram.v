(* A family over a groupoid supplies the last leg of a literal closure
   diagram whose middle leg is the identity of the groupoid. *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Cells Core.Structures Core.Subst Core.CheckerComplete Core.CarrierData Core.GroupoidFibrations
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.UniverseAvailability
  Core.MultimapDecidable.
From CaTTExp Require Core.Fill.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Abbreviation base := (@var K 0).

Definition family_over_groupoid_context :=
  relabel_ctx include_fill (Fill.in_ctx Ge).

Definition identity_closure_diagram :=
  let old_fields := sub_list (relabel_sub include_fill (Fill.in_sub fibration)) in
  subs ([base; var 1; var 2; base; unit_ star base] ++ skipn 1 old_fields).

Theorem identity_closure_diagram_ok :
  ok_sub K T family_over_groupoid_context identity_closure_diagram declaration_diagram.
Proof.
  apply (check_sub_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.

Theorem identity_closure_diagram_at es G s :
  ok_sub K (declaration_table es) G s family_over_groupoid_context ->
  ok_sub K (declaration_table es) G (compose identity_closure_diagram s) declaration_diagram.
Proof.
  intros arguments.
  assert (prefix : includes_fields [] es) by (intros [|n] i A; discriminate).
  pose proof (more_sub T (declaration_table es) (declaration_rows_more _ _ prefix)
    (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl
    _ _ _ identity_closure_diagram_ok) as generic.
  apply (sub_subst K (declaration_table es) _ _ _ arguments).
  - vm_compute. reflexivity.
  - exact generic.
  - vm_compute. reflexivity.
Qed.

Print Assumptions identity_closure_diagram_ok.
Print Assumptions identity_closure_diagram_at.

Theorem check_identity_closure_diagram es s :
  ok_sub K (declaration_table es) empty s family_over_groupoid_context ->
  available_sub es s = true ->
  eventually (fun fuel => check_diagram fuel es (compose identity_closure_diagram s)).
Proof.
  intros provided available.
  pose proof (identity_closure_diagram_at _ _ _ provided) as typed.
  pose proof (proj1 (sub_scope K (declaration_table es) _ _ _ typed)) as closed.
  change (sub_in 0 (compose identity_closure_diagram s) = true) in closed.
  assert (template_available : available_sub es identity_closure_diagram = true).
  { vm_compute. reflexivity. }
  pose proof (proj2 (proj2 (available_substitution es))
    identity_closure_diagram s template_available available) as composed_available.
  destruct (complete_sub K _ (declaration_table_refl es) _ _ _ typed) as [bound checked].
  exists bound. intros fuel enough. unfold check_diagram.
  exact (andb_true_intro (conj (andb_true_intro (conj closed composed_available)) (checked fuel enough))).
Qed.

Print Assumptions check_identity_closure_diagram.
