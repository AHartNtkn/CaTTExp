(* The pullback round trip, with its comparison over either projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.Desc Core.LastLifts Core.Subst
  Core.Structures Core.StructureNames Core.GroupoidPullback Core.PointMorphisms
  Core.CommaPullbackInverse.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.ConeUnitProjection Core.ProjectedPathJoin.
Import ListNotations.
Module Inverse := CommaPullbackInverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := groupoid_span_context.
Local Abbreviation E := Inverse.E.
Local Abbreviation P := Inverse.P.
Local Abbreviation R := (v 3).
Local Abbreviation p := Inverse.p.
Local Abbreviation q := Inverse.q.
Local Abbreviation span := Inverse.span.
Section Projection.
Variable right_projection : bool.
Local Definition k := if right_projection then 7 else 6.
Local Definition F := if right_projection then R else v 0.
Local Definition output := mp P F (if right_projection then Inverse.r else Inverse.e).
Local Definition f := cmp q p.
Local Definition g := mp P P Inverse.universal_lift.
Local Definition h := id_ P.
Local Definition fusion_args := sub_extend Inverse.fusion_prefix (projT1 Inverse.compatible).
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args Inverse.fusion_context.
Proof. apply ok_snoc; [exact Inverse.fusion_prefix_ok|exact (projT2 Inverse.compatible)]. Qed.
Local Definition first := eqn P P (tm f) (tm g) (subst_tm PullLiftLoops.PFs fusion_args).
Local Definition second := eqn P P (tm g) (tm h) Inverse.universal_unit.
Local Definition comparison := thn cell first second.
Local Definition p_beta :=
  lk 5 PullLifts.PS span [E; Inverse.comma_entry 6; Inverse.comma_entry 7; Inverse.E_converted] k F.
Local Definition q_beta :=
  eqn P F (tm output) (tm (cmp q (mp E F (Inverse.comma_entry k))))
    (if right_projection then Inverse.right_cmp else Inverse.left_cmp).
Local Definition front := path cell (assoc cell q p output)
  [pre_ cell q (Equations.turn cell p_beta); Equations.turn cell q_beta].
Local Definition middle := lk 5 PullLifts.PS span [P; Inverse.e; Inverse.r; Inverse.rho] k F.
Local Definition back := Equations.turn cell (one_l cell output).
Local Definition projected := post_ cell comparison output.
Local Definition solved_fusion := sub_extend (ids 16) PullLiftLoops.FKK.
Local Definition projection_rule_type := subst_ty (PullLifts.pat_ty k (if right_projection then PullLifts.UX else PullLifts.UE)) solved_fusion.
Local Definition projection_rule := subst_tm (if right_projection then PullLifts.PAd else PullLifts.PAt) solved_fusion.
Local Lemma projection_rule_ok :
  ok_tm K bare_kernel Inverse.fusion_context projection_rule projection_rule_type.
Proof.
  assert (solved_ok : ok_sub K bare_kernel Inverse.fusion_context solved_fusion (ctx_of PullLifts.Mg)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  unfold projection_rule, projection_rule_type, k.
  destruct right_projection.
  - exact (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (snd PullLifts.pull_fuse_at)).
  - exact (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (fst PullLifts.pull_fuse_at)).
Qed.
Local Definition first_projected := subst_tm projection_rule fusion_args.
Local Definition second_projected := subst_tm (generated_cone_unit_projection false right_projection) (ids 5).
Local Definition prefix := subs [P; P; F; tm output; tm f; tm g; tm h; pf first; pf second;
  tm output; pf front; pf middle; pf back].
Local Lemma prefix_ok : ok_sub K bare_kernel G prefix (Brep.take 13 projected_path_join_context).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok) as fused.
  cbv delta [prefix front middle back p_beta q_beta output k F].
  destruct right_projection.
  all: (do 4 (apply ok_snoc; [|apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity]);
    apply ok_snoc; [|exact Inverse.universal_unit_ok];
    apply ok_snoc; [|exact fused];
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity).
Qed.
Local Lemma unit_span_ok : ok_sub K bare_kernel G (ids 5) (Brep.take 5 PullLifts.PS).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Definition pullback_round_trip := pf comparison.
Definition pullback_round_trip_at_projection := subst_tm projected_path_join
  (sub_extend (sub_extend prefix first_projected) second_projected).

Local Definition join := pf (thn cell (eqn (v 0) (v 0) (v 1) (v 2) (v 3))
  (eqn (v 0) (v 0) (v 2) (unit_ star (v 0)) (v 4))).
Local Lemma join_ok : ok_tm K bare_kernel Inverse.join_context join Inverse.join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem pullback_round_trip_ok : ok_tm K bare_kernel G pullback_round_trip (eq_ty comparison).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok) as fused.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend Inverse.join_prefix (pf first)) (pf second)) Inverse.join_context).
  { apply ok_snoc; [apply ok_snoc; [exact Inverse.join_prefix_ok|exact fused]|exact Inverse.universal_unit_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ join_ok).
Qed.

End Projection.

Theorem pullback_round_trip_at_projection_ok right_projection :
  ok_tm K bare_kernel G (pullback_round_trip_at_projection right_projection)
    (eqv (eq_ty (projected right_projection)) (pf (projected right_projection))
      (pf (thn cell (front right_projection) (back right_projection)))).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ (projection_rule_ok right_projection)) as first_ok.
  pose proof (tm_subst K bare_kernel _ _ _ unit_span_ok eq_refl _ _
    (generated_cone_unit_projection_ok false right_projection)) as second_ok.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend (prefix right_projection) (first_projected right_projection))
      (second_projected right_projection)) projected_path_join_context).
  { destruct right_projection.
    all: apply ok_snoc; [apply ok_snoc; [apply prefix_ok|exact first_ok]|exact second_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.

Definition pullback_round_trip_projection := pullback_round_trip_at_projection true.
Definition pullback_round_trip_projection_ok := pullback_round_trip_at_projection_ok true.
Print Assumptions pullback_round_trip_ok.
Print Assumptions pullback_round_trip_at_projection_ok.
Print Assumptions pullback_round_trip_projection_ok.
