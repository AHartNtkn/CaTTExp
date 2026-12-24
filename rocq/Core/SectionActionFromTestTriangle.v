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
Local Definition action_args := sub_extend (sub_extend section_prefix_test_args (v 11)) (v 12).
Local Lemma action_args_ok :
  ok_sub K bare_kernel G action_args SectionActionPullbackCone.section_action_groupoid_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Local Definition map_args :=
  subs [v 1; S0; v 2; v 5; v 6; v 7; v 8; v 9; Prefix.usual; v 10; section_prefix_test_label].
Local Lemma map_args_ok :
  ok_sub K bare_kernel G map_args pullback_test_triangle_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.
Local Definition P := Action.P.
Local Definition Q := Action.Q.
Local Definition determined := subst_tm (lhs (assoc cell Action.q Span.h Action.i)) action_args.
Local Definition raw := subst_tm (tm Action.j) action_args.
Local Definition supplied := subst_tm (tm (Change.updated (v 9))) map_args.
Definition section_action_from_triangle_type := eqv (hom P Q) determined supplied.

Local Definition join_context :=
  let H := ob 0 1 in ctx_of [star; star; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4)].
Local Definition join :=
  pf (thn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 5)) (eqn (v 0) (v 1) (v 3) (v 4) (v 6))).
Local Lemma join_ok : ok_tm K bare_kernel join_context join (eqv (ob 0 1) (v 2) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition join_prefix := subs [P; Q; determined; raw; supplied].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 5 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.

Theorem section_action_from_triangle_ok :
  { a : Tm K & ok_tm K bare_kernel G a section_action_from_triangle_type }.
Proof.
  destruct section_action_on_pullbacks_ok as [p dp].
  pose (args := sub_extend (sub_extend join_prefix (subst_tm p action_args))
    (subst_tm pullback_test_triangle_change map_args)).
  assert (typed : ok_sub K bare_kernel G args join_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ map_args_ok eq_refl _ _ pullback_test_triangle_change_ok)].
    apply ok_snoc; [exact join_prefix_ok|exact (tm_subst K bare_kernel _ _ _ action_args_ok eq_refl _ _ dp)]. }
  exists (subst_tm join args). exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ join_ok).
Qed.
Print Assumptions section_action_from_triangle_ok.
