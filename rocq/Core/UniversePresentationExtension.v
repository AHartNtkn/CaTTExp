(* Literal presentations and selected families survive extending the
   declaration registry. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.MultimapDecidable Core.UniverseAvailability Core.UniverseDeclarations Core.UniverseClosure
  Core.UniverseClosureChecking Core.UniverseClosureFields Core.UniverseProgramSpecification.
Import ListNotations.
Local Abbreviation K := (head declaration_name).

Lemma declaration_ctx_weaken earlier later G :
  includes_fields earlier later ->
  ok_ctx K (declaration_table earlier) G ->
  ok_ctx K (declaration_table later) G.
Proof.
  intros more. apply (more_ctx (declaration_table earlier) (declaration_table later)
    (declaration_rows_more _ _ more) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl).
Qed.

Lemma declaration_sub_weaken earlier later G s D :
  includes_fields earlier later ->
  ok_sub K (declaration_table earlier) G s D ->
  ok_sub K (declaration_table later) G s D.
Proof.
  intros more. apply (more_sub (declaration_table earlier) (declaration_table later)
    (declaration_rows_more _ _ more) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl).
Qed.

Lemma local_formed_weaken earlier later G t A :
  includes_fields earlier later -> local_formed earlier G t A -> local_formed later G t A.
Proof.
  intros more [visible [formed typed]]. split.
  - exact (proj1 (proj2 (available_more _ _ more)) _ visible).
  - split.
    + exact (declaration_ctx_weaken _ _ _ more formed).
    + exact (declaration_tm_weaken _ _ _ _ _ more typed).
Qed.

Lemma memberships_formed_weaken earlier later family G objects witnesses :
  includes_fields earlier later ->
  memberships_formed earlier family G objects witnesses ->
  memberships_formed later family G objects witnesses.
Proof.
  intros more checked.
  induction checked as [|X tail [c d] rest selected checked IH]; [constructor|].
  constructor; [|exact IH].
  change (membership_formed later family G X (c,d)).
  destruct selected as [value law]. split; now apply (local_formed_weaken earlier).
Qed.

Theorem literal_presentation_weaken earlier later family G X p :
  includes_fields earlier later ->
  literal_presentation_formed earlier family G X p ->
  literal_presentation_formed later family G X p.
Proof.
  intros more [typed comparison objects slots witnesses].
  exact {| displayed_object_typed := local_formed_weaken _ _ _ _ _ more typed;
    fibre_comparison_typed := local_formed_weaken _ _ _ _ _ more comparison;
    presented_slots := objects;
    presented_slots_spec := slots;
    presented_memberships := memberships_formed_weaken _ _ _ _ _ _ more witnesses |}.
Qed.

Lemma literal_program_includes state ds final :
  literal_program state ds final ->
  includes_fields (declaration_fields state) (declaration_fields final).
Proof.
  intros checked. destruct (literal_program_field_blocks _ _ _ checked) as [blocks [same _]].
  rewrite same. apply includes_append.
Qed.

Theorem literal_program_preserves_family state ds final family :
  literal_program state ds final ->
  In family (universe_families state) ->
  In family (universe_families final).
Proof.
  intros checked. induction checked as [|state command next rest final step checked IH]; [tauto|].
  intros old. apply IH. destruct step; cbn [universe_families]; [now apply in_or_app; left|exact old].
Qed.

Theorem literal_closure_after_extension state ds final family diagram base total :
  declarations_formed state ->
  literal_program state ds final ->
  In family (universe_families state) ->
  let es := declaration_fields state in
  available_sub es diagram = true ->
  ok_sub K (declaration_table es) empty diagram declaration_diagram ->
  literal_presentation_formed es family
    (point_context diagram 0) (fibre_at diagram base_fibre) base ->
  literal_presentation_formed es family
    (point_context diagram 3) (fibre_at diagram total_fibre) total ->
  literal_program state (ds ++ [Close family diagram base total])
    {| declaration_fields := declaration_fields final ++
          [closure_fields (declaration_fields final) family diagram];
       universe_families := universe_families final |}.
Proof.
  intros prefix checked old. cbv zeta. intros names typed first last.
  pose proof (literal_program_includes _ _ _ checked) as more.
  apply (literal_program_append _ _ _ _ _ checked).
  eapply literal_cons; [|constructor].
  apply literal_close_from_formed.
  - exact (literal_program_formed _ _ _ prefix checked).
  - exact (literal_program_preserves_family _ _ _ _ checked old).
  - exact (proj1 (proj2 (proj2 (proj2 (available_more _ _ more)))) _ names).
  - exact (declaration_sub_weaken _ _ _ _ _ more typed).
  - exact (literal_presentation_weaken _ _ _ _ _ _ more first).
  - exact (literal_presentation_weaken _ _ _ _ _ _ more last).
Qed.
Print Assumptions literal_presentation_weaken.
Print Assumptions literal_program_preserves_family.
Print Assumptions literal_closure_after_extension.
