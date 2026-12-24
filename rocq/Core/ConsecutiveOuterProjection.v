(* The round trip on the consecutive pullback has its prescribed
   right-projection comparison. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.PullbackCompositeRoundTrip Core.PullbackComposition Core.FibData Core.Equations Core.Cells Core.Subst Core.PointMorphisms Core.CommaPullbackInverse.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.ConsecutiveOuterRoundTrip Core.ConeUnitProjection Core.ProjectedPathJoin.
Import ListNotations.
Module Comp := ConsecutiveOuterRoundTrip.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := consecutive_restriction_context.
Local Abbreviation Q := PullbackCompositeRoundTrip.Q.
Local Abbreviation S := (v 5).
Local Definition output := PullbackCompositeRoundTrip.s.
Local Definition middle := lk 5 PullLifts.PS PullbackCompositeRoundTrip.outer_span Comp.source 7 S.
Local Definition beta := lk 5 PullLifts.PS PullbackCompositeRoundTrip.outer_span Comp.target 7 S.
Local Definition front := path cell (assoc cell PullbackCompositeRoundTrip.k PullbackCompositeRoundTrip.h output)
  [pre_ cell PullbackCompositeRoundTrip.k (turn cell beta); turn cell Comp.beta].
Local Definition back := turn cell (one_l cell output).
Local Definition projected := post_ cell (thn cell Comp.first_path Comp.second_path) output.

Local Definition solved_fusion := sub_extend (ids 16) PullLiftLoops.FKK.
Local Definition projection_rule_type := subst_ty (PullLifts.pat_ty 7 PullLifts.UX) solved_fusion.
Local Definition projection_rule := subst_tm PullLifts.PAd solved_fusion.
Local Lemma projection_rule_ok :
  ok_tm K bare_kernel (ctx_of PullLiftLoops.Ms) projection_rule projection_rule_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition first_projected := subst_tm projection_rule Comp.fusion_args.
Local Definition span_args := subs PullbackCompositeRoundTrip.outer_span.
Local Definition second_projected := subst_tm (generated_cone_unit_projection false true) span_args.
Local Lemma unit_span_ok : ok_sub K bare_kernel G span_args (Brep.take 5 PullLifts.PS).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition prefix :=
  subs [Q; Q; S; tm output; lhs Comp.first_path; rhs Comp.first_path; rhs Comp.second_path;
    pf Comp.first_path; pf Comp.second_path; tm output; pf front; pf middle; pf back].
Local Lemma prefix_ok : ok_sub K bare_kernel G prefix (Brep.take 13 projected_path_join_context).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ Comp.fusion_args_ok eq_refl _ _
    CommaPullbackInverse.fusion_rule_ok) as fused.
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact Comp.unit_ok].
  apply ok_snoc; [|exact fused].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition consecutive_round_trip_projection := subst_tm projected_path_join
  (sub_extend (sub_extend prefix first_projected) second_projected).
Theorem consecutive_round_trip_projection_ok :
  ok_tm K bare_kernel G consecutive_round_trip_projection
    (eqv (eq_ty projected) (pf projected) (pf (thn cell front back))).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ Comp.fusion_args_ok eq_refl _ _ projection_rule_ok) as first_ok.
  pose proof (tm_subst K bare_kernel _ _ _ unit_span_ok eq_refl _ _
    (generated_cone_unit_projection_ok false true)) as second_ok.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend prefix first_projected) second_projected) projected_path_join_context).
  { apply ok_snoc; [apply ok_snoc; [exact prefix_ok|exact first_ok]|exact second_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.

Print Assumptions consecutive_round_trip_projection_ok.
