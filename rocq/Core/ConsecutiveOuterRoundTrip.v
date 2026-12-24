(* The round trip on the consecutive pullback. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms
  Core.LastLifts Core.PullbackComposition Core.PullbackCompositeRoundTrip
  Core.ConeLegReadings Core.CommaPullbackInverse Core.PullbackCompositionBoundary.
From CaTTExp Require Core.CoverPoints Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.ConsecutiveInnerRoundTrip Core.ConsecutiveInnerProjection Core.ConsecutiveOuterCone.
Import ListNotations.
Module Comp := PullbackCompositeRoundTrip.
Module Inner := ConsecutiveInnerRoundTrip.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation G := consecutive_restriction_context.
Local Abbreviation R := (v 3).
Local Abbreviation S := (v 5).
Local Abbreviation P := Comp.P.
Local Abbreviation Q := Comp.Q.
Local Abbreviation F := Comp.F.
Local Abbreviation cp := (path cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation ca := (assoc cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).
Local Abbreviation cQ := Comp.cQ.
Local Abbreviation k := Comp.k.
Local Abbreviation g := Comp.g.
Local Abbreviation h := Comp.h.
Local Abbreviation r := Comp.r.
Local Abbreviation z := Comp.z.
Local Abbreviation q := Comp.q.
Local Abbreviation s := Comp.s.
Local Abbreviation w := Comp.w.
Local Definition xi := eqn Q P (tm (cmp k g)) (tm q) consecutive_inner_round_trip.
Local Definition beta := Inner.right.
Local Definition inner_beta := Comp.r_g.
Local Definition old_beta := Comp.r_g_old.

Local Definition target := [F; tm g; tm z; PullbackComposition.composite_over_R].
Local Definition source := [Q; tm q; tm s; pf cQ].
Local Definition prefix :=
  subs (Comp.outer_span ++ source ++ target ++ [tm k; pf (ct xi); pf beta]).

Local Definition solved_args :=
  subs [Q; P; R; S; F; tm q; tm k; tm g; tm r; tm s; tm z; tm w;
    pf xi; pf beta; pf cQ; pf old_beta; pf inner_beta; Comp.r_g_change; consecutive_inner_projection].
Local Definition solved_path := subst_tm consecutive_outer_cone_comparison solved_args.
Local Definition solved_type :=
  eqv (eq_ty cQ) (pf cQ) (subst_tm (pf PullLiftLoops.Fsol) prefix).
Local Lemma solved_args_ok : ok_sub K bare_kernel G solved_args consecutive_outer_cone_context.
Proof.
  apply ok_snoc; [|exact consecutive_inner_projection_ok].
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
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact consecutive_inner_round_trip_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma solved_path_ok : ok_tm K bare_kernel G solved_path solved_type.
Proof. exact (tm_subst K bare_kernel _ _ _ solved_args_ok eq_refl _ _ consecutive_outer_cone_comparison_ok). Qed.

Local Lemma prefix_ok : ok_sub K bare_kernel G prefix (ctx_of PullLifts.Mg1).
Proof.
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: {
    let H := constr:(@ob K 0 1) in
    let D := constr:(ctx_of [star; star; H; H; eqv H (v 2) (v 3)]) in
    let x := constr:(eqvv 0 1 (v 2) (v 3) 4) in
    assert (generic : ok_tm K bare_kernel D (pf (ct x)) (eq_ty (ct x)))
      by (refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
    assert (args : ok_sub K bare_kernel G (subs [Q; P; lhs xi; rhs xi; pf xi]) D);
    [ apply ok_snoc; [|exact consecutive_inner_round_trip_ok];
      apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
        (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity
    | exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ generic) ]. }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition fusion_args := sub_extend prefix solved_path.
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args (ctx_of PullLiftLoops.Ms).
Proof. apply ok_snoc; [exact prefix_ok|exact solved_path_ok]. Qed.

Local Definition canonical := pair_ st P R (tm r) S (tm w) Q (tm q) (tm s) (pf cQ).
Local Definition first_path := eqn Q Q (tm (cmp k h)) canonical (subst_tm PullLiftLoops.PFs fusion_args).
Local Definition unit := last_unit st cell bare_same (@multimap Empty_set) 5 PullLifts.PS Comp.outer_span.
Local Definition second_path := eqn Q Q canonical (unit_ star Q) unit.
Local Lemma unit_ok : ok_tm K bare_kernel G unit (eq_ty second_path).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_context := CommaPullbackInverse.join_context.
Local Definition join :=
  pf (thn cell (eqn (v 0) (v 0) (v 1) (v 2) (v 3))
    (eqn (v 0) (v 0) (v 2) (unit_ star (v 0)) (v 4))).
Local Lemma join_ok : ok_tm K bare_kernel join_context join CommaPullbackInverse.join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix := subs [Q; lhs first_path; rhs first_path].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 3 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Definition consecutive_pullback_round_trip := pf (thn cell first_path second_path).
Theorem consecutive_pullback_round_trip_ok :
  ok_tm K bare_kernel G consecutive_pullback_round_trip (eqv (hom Q Q) (tm (cmp k h)) (unit_ star Q)).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ CommaPullbackInverse.fusion_rule_ok) as fused.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend join_prefix (pf first_path)) unit) join_context).
  { apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|exact fused]|exact unit_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ join_ok).
Qed.
Print Assumptions consecutive_pullback_round_trip_ok.
