(* The comma action of a displayed test triangle agrees, after
   conversion, with the ordinary pullback map for that triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.CarrierData.
From CaTTExp Require Import Core.SectionPrefixFromTestTriangle Core.SectionActionOnPullbacks Core.PullbackTestTriangleChange.
From CaTTExp Require Core.SectionActionPullbackCone Core.SectionExtensionActionArrow.
Import ListNotations.
Module Prefix := SectionPrefixFromTestTriangle.
Module Action := SectionActionOnPullbacks.
Module Span := SectionExtensionActionArrow.
Module Change := PullbackTestTriangleChange.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation S0 := (v 0).

Definition section_action_from_triangle_context :=
  extend (extend section_prefix_test_context (datum_c st S0)) (datum_r st cell S0 11).
Local Abbreviation G := section_action_from_triangle_context.
Local Lemma test_prefix_ok : ok_sub K bare_kernel G (ids 11) section_prefix_test_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Local Definition action_args := sub_extend (sub_extend section_prefix_test_args (v 11)) (v 12).
Local Lemma action_args_ok :
  ok_sub K bare_kernel G action_args SectionActionPullbackCone.section_action_groupoid_context.
Proof.
  pose proof (section_prefix_test_args_at _ _ test_prefix_ok) as args.
  rewrite (proj2 (proj2 (subst_ids 11))) in args.
  apply ok_snoc; [apply ok_snoc; [exact args|]|]; now apply ok_var.
Qed.

Local Definition map_prefix := subs [v 1; S0; v 2; v 5; v 6; v 7; v 8; v 9; Prefix.usual; v 10].
Local Definition map_args := sub_extend map_prefix section_prefix_test_label.
Local Lemma map_args_ok :
  ok_sub K bare_kernel G map_args pullback_test_triangle_change_context.
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ test_prefix_ok eq_refl _ _ section_prefix_test_label_ok) as label.
  rewrite (proj1 (subst_ids 11)), (proj1 (proj2 (subst_ids 11))) in label.
  apply ok_snoc; [|exact label].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.
Local Definition P := Action.P.
Local Definition Q := Action.Q.
Local Definition determined := subst_tm (lhs (assoc cell Action.q Span.h Action.i)) action_args.
Local Definition raw := subst_tm (tm Action.j) action_args.
Local Definition supplied := subst_tm (tm (Change.updated (v 9))) map_args.
Definition section_action_from_triangle_type := eqv (hom P Q) determined supplied.

Local Definition action_comparison c :=
  eqn P Q determined raw (subst_tm (section_action_on_pullbacks_from_cone c) action_args).
Local Definition label_comparison :=
  eqn P Q raw supplied (subst_tm pullback_test_triangle_change map_args).

Definition section_action_from_triangle_path c :=
  pf (thn cell (action_comparison c) label_comparison).

Local Lemma context_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma action_comparison_ok c :
  ok_tm K bare_kernel SectionActionPullbackCone.section_action_groupoid_context
    c SectionActionPullbackCone.section_action_pullback_cone_type ->
  good G (action_comparison c).
Proof.
  intro dc.
  exact (tm_subst K bare_kernel _ _ _ action_args_ok eq_refl _ _
    (section_action_on_pullbacks_from_cone_ok c dc)).
Qed.
Local Lemma label_comparison_ok : good G label_comparison.
Proof.
  exact (tm_subst K bare_kernel _ _ _ map_args_ok eq_refl _ _ pullback_test_triangle_change_ok).
Qed.
Theorem section_action_from_triangle_path_ok c :
  ok_tm K bare_kernel SectionActionPullbackCone.section_action_groupoid_context
    c SectionActionPullbackCone.section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_from_triangle_path c) section_action_from_triangle_type.
Proof.
  intro dc.
  exact (good_thn G context_ok (action_comparison c) label_comparison
    (action_comparison_ok c dc) label_comparison_ok eq_refl eq_refl eq_refl).
Qed.

Theorem section_action_from_triangle_ok :
  { a : Tm K & ok_tm K bare_kernel G a section_action_from_triangle_type }.
Proof.
  destruct SectionActionPullbackCone.section_action_pullback_cone_ok as [c dc].
  exists (section_action_from_triangle_path c).
  exact (section_action_from_triangle_path_ok c dc).
Qed.
Print Assumptions section_action_from_triangle_ok.
