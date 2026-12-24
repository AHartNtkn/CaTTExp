(* The fibre of the identity has the terminal presentation with no
   external membership obligations. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.IdentityPullback
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.UniverseProgramSpecification
  Core.UniverseAvailability Core.CheckerComplete Core.UniverseSlotSpecification.
From CaTTExp Require Core.Fill.
From CaTTExp Require Import Core.IdentityPullbackDirect.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation T := (declaration_table []).

Definition identity_fibre_context := ctx_of [star; hom unit_object (var 0)].
Definition identity_fibre (B z : Tm K) := pull st B B (unit_ star B) unit_object z.
Local Definition generic_comparison :=
  subst_tm identity_projection_inverse
    (subs [var 0; unit_object; var 1]).
Local Definition generic_comparison_type :=
  eqv star (identity_fibre (var 0) (var 1)) unit_object.
Local Lemma terminal_typed :
  ok_tm K T identity_fibre_context unit_object star.
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma generic_args_ok :
  ok_sub K T identity_fibre_context (subs [var 0; unit_object; var 1])
    identity_projection_context.
Proof.
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact terminal_typed].
  apply ok_snoc; [constructor|apply ok_var; reflexivity].
Qed.
Local Lemma generic_comparison_ok :
  ok_tm K T identity_fibre_context generic_comparison generic_comparison_type.
Proof.
  exact (tm_subst K T _ _ _ generic_args_ok eq_refl _ _ identity_projection_inverse_ok).
Qed.

Local Lemma generic_comparison_available es : available_tm es generic_comparison = true.
Proof. vm_compute. reflexivity. Qed.

Definition identity_fibre_presentation (B z : Tm K) :=
  {| expression := SignatureObject unit_object;
     compared_fibre := subst_tm generic_comparison (subs [B; z]);
     object_memberships := [] |}.

Theorem identity_fibre_presentation_formed es family G B z :
  ok_ctx K (declaration_table es) G ->
  available_tm es B = true ->
  available_tm es z = true ->
  ok_tm K (declaration_table es) G B star ->
  ok_tm K (declaration_table es) G z (hom unit_object B) ->
  literal_presentation_formed es family G (identity_fibre B z) (identity_fibre_presentation B z).
Proof.
  intros formed base_available point_available base_typed point_typed.
  assert (more : includes_fields [] es) by (intros [|n] i A; discriminate).
  assert (available : available_sub es (subs [B; z]) = true).
  { cbn [subs fold_left available_sub]. now rewrite base_available, point_available. }
  assert (args : ok_sub K (declaration_table es) G (subs [B; z]) identity_fibre_context).
  { apply ok_snoc; [apply ok_snoc; [constructor|exact base_typed]|exact point_typed]. }
  assert (scope : ctx_in identity_fibre_context = true) by reflexivity.
  assert (comparison :
    ok_tm K (declaration_table es) G (subst_tm generic_comparison (subs [B; z]))
      (eqv star (identity_fibre B z) unit_object)).
  { exact (tm_subst K (declaration_table es) _ _ _ args scope _ _
      (declaration_tm_weaken _ _ _ _ _ more generic_comparison_ok)). }
  assert (terminal : ok_tm K (declaration_table es) G unit_object star).
  { exact (tm_subst K (declaration_table es) _ _ _ args scope _ _
      (declaration_tm_weaken _ _ _ _ _ more terminal_typed)). }
  refine {| displayed_object_typed := _; fibre_comparison_typed := _;
            presented_slots := []; presented_slots_spec := _; presented_memberships := _ |}.
  - split; [reflexivity|split; [exact formed|exact terminal]].
  - split; [|split; [exact formed|exact comparison]].
    apply (proj1 (proj2 (available_substitution es))); [apply generic_comparison_available|exact available].
  - apply (external_objects_sound 60). vm_compute. reflexivity.
  - constructor.
Qed.

Print Assumptions identity_fibre_presentation_formed.
