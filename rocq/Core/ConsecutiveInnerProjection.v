(* The projection over the intermediate base of the inner round trip. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms Core.PullbackReconstruction
  Core.PullbackComposition Core.PullbackCompositionBoundary Core.CommaPullbackInverse.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.ConsecutiveInnerRoundTrip Core.PullbackBridgeProjection Core.ProjectedPathJoin.
Import ListNotations.
Module Inner := ConsecutiveInnerRoundTrip.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := consecutive_restriction_context.
Local Abbreviation P := PullbackCompositeRoundTrip.P.
Local Abbreviation Q := PullbackCompositeRoundTrip.Q.
Local Abbreviation R := (v 3).
Local Definition output := PullbackCompositeRoundTrip.r.
Local Definition q := PullbackCompositeRoundTrip.q.
Local Definition k := PullbackCompositeRoundTrip.k.
Local Definition g := PullbackCompositeRoundTrip.g.
Local Definition base_beta := lk 5 PullLifts.PS PullbackCompositeRoundTrip.inner_span
  PullbackCompositeRoundTrip.inner_cone 7 R.
Local Definition front :=
  path cell (assoc cell k g output)
    [pre_ cell k (turn cell base_beta); turn cell Inner.right_lift].
Local Definition back := same cell (cmp q output).
Local Definition overlap := pf (lk 5 PullLifts.PS PullbackCompositeRoundTrip.inner_span
    [Q; subst_tm reconstructed_left Inner.reconstruct_args; subst_tm reconstructed_right Inner.reconstruct_args;
      subst_tm reconstructed_cell Inner.reconstruct_args] 7 R).
Local Definition overlap_path := eqn Q R (tm (cmp q output)) (tm (cmp (mp Q P Inner.lift) output)) overlap.
Local Definition projected := post_ cell (path cell Inner.first [Inner.second]) output.
Local Definition bridge := eqn Q P (tm q) Inner.lift Inner.bridge.
Local Definition bridge_at_base := post_ cell bridge output.
Local Definition projected_second := post_ cell Inner.second output.
Local Definition second_base := subst_tm Reconstruct.reconstructed_right_projection Inner.reconstruct_args.

Module ReverseBridge.
Local Definition m := mpv 1 2 3.
Local Definition l := mpv 0 1 4.
Local Definition r := mpv 0 1 5.
Local Definition e := eqvv 0 1 (tm l) (tm r) 6.
Local Definition a := post_ cell e m.
Local Definition b := eqvv 0 2 (lhs a) (rhs a) 7.
Local Definition projected_second := post_ cell (turn cell e) m.
Definition context :=
  ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; eq_ty e; eq_ty b;
    eqv (eq_ty a) (pf a) (pf b)].
Local Definition inverse_projected_bridge :=
  let m0 := mpv 1 4 5 in let e0 := eqvv 0 1 (v 2) (v 3) 6 in
  let lhs := post_ cell (turn cell e0) m0 in let rhs := turn cell (post_ cell e0 m0) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; star; ob 1 4; eq_ty e0]
    (eq_ty lhs) (pf lhs) (pf rhs)
    [v 0; v 1; tm l; tm r; v 2; tm m; pf e].
Local Definition turn_law_proof :=
  let H := ob 0 1 in let x := eqvv 0 1 (v 2) (v 3) 4 in let y := eqvv 0 1 (v 2) (v 3) 5 in
  FibData.under cell [star; star; H; H; eq_ty x; eq_ty y; eqv (eq_ty x) (pf x) (pf y)]
    (eq_ty (turn cell x)) (pf (turn cell x)) (pf (turn cell y))
    [v 0; v 2; lhs a; rhs a; pf a; pf b; v 8].
Local Definition to_refl :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x] (eq_ty x) (pf x)
    (pf (thn cell x (same cell (rhs_m x))))
    [v 0; v 2; rhs b; lhs b; pf (turn cell b)].
Local Definition expected := thn cell (turn cell b) (same cell (lhs_m b)).
Definition comparison :=
  let y := turn cell a in let z := turn cell b in
  PullbackCompositionBoundary.join projected_second y expected
    inverse_projected_bridge (PullbackCompositionBoundary.join y z expected turn_law_proof to_refl).
Theorem comparison_ok :
  ok_tm K bare_kernel context comparison (eqv (eq_ty projected_second) (pf projected_second) (pf expected)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ReverseBridge.

Local Definition second_prefix := subs [Q; P; R; tm output; tm q; Inner.lift; Inner.bridge; overlap].
Local Lemma second_prefix_ok : ok_sub K bare_kernel G second_prefix (Brep.take 8 ReverseBridge.context).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ Inner.reconstruction_arguments_ok eq_refl _ _ pullback_reconstruction_ok)
    as typed_bridge.
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact typed_bridge].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition second_projected := subst_tm ReverseBridge.comparison (sub_extend second_prefix second_base).
Local Lemma second_projected_ok :
  ok_tm K bare_kernel G second_projected
    (eqv (eq_ty projected_second) (pf projected_second) (pf (thn cell (turn cell overlap_path) back))).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ Inner.reconstruction_arguments_ok eq_refl _ _
    Reconstruct.reconstructed_right_projection_ok) as law.
  assert (args : ok_sub K bare_kernel G (sub_extend second_prefix second_base) ReverseBridge.context).
  { apply ok_snoc; [exact second_prefix_ok|exact law]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ ReverseBridge.comparison_ok).
Qed.

Local Definition projected_rule_args := sub_extend (ids 16) PullLiftLoops.FKK.
Local Definition projected_rule := subst_tm PullLifts.PAd projected_rule_args.
Local Definition first_projected := subst_tm projected_rule Inner.fusion_args.
Local Definition prefix :=
  subs [Q; P; R; tm output; lhs Inner.first; rhs Inner.first; rhs Inner.second;
    pf Inner.first; pf Inner.second; tm (cmp q output); pf front; pf overlap_path; pf back].
Local Definition arguments := sub_extend (sub_extend prefix first_projected) second_projected.
Local Definition without_identity := path cell front [back].
Local Definition projected_rule_type := subst_ty (PullLifts.pat_ty 7 PullLifts.UX) projected_rule_args.
Local Lemma projected_rule_ok :
  ok_tm K bare_kernel (ctx_of PullLiftLoops.Ms) projected_rule projected_rule_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma prefix_ok : ok_sub K bare_kernel G prefix (Brep.take 13 projected_path_join_context).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ Inner.fusion_args_ok eq_refl _ _ CommaPullbackInverse.fusion_rule_ok)
    as fused.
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
  apply ok_snoc; [|exact fused].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition finish_context :=
  let H := ob 0 1 in let B := eqv H (v 2) (v 3) in
  let p := eqvv 0 1 (v 2) (v 3) 4 in
  ctx_of [star; star; H; H; B; B; eqv B (v 5) (pf (thn cell p (same cell (rhs_m p))))].
Local Definition finish_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4).
Local Definition finish := coh_ cell finish_context finish_type (ids 7).
Local Lemma finish_ok : ok_tm K bare_kernel finish_context finish finish_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition finish_prefix := subs [Q; R; lhs front; rhs front; pf front; pf projected].
Local Lemma finish_prefix_ok : ok_sub K bare_kernel G finish_prefix (Brep.take 6 finish_context).
Proof.
  apply ok_snoc.
  2: {

    let D := constr:(ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5)]) in
    let c := constr:(post_ cell (eqvv 0 1 (v 4) (v 5) 6) (mpv 1 2 3)) in
    assert (generic : ok_tm K bare_kernel D (pf c) (eq_ty c))
      by (refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
    assert (args : ok_sub K bare_kernel G
      (subs [Q; P; R; tm output; lhs Inner.first; rhs Inner.second; consecutive_inner_round_trip]) D);
    [apply ok_snoc; [|exact consecutive_inner_round_trip_ok];
      apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
        (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity
    |exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ generic)]. }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity.
Qed.

Definition consecutive_inner_projection :=
  subst_tm finish (sub_extend finish_prefix (subst_tm projected_path_join arguments)).
Definition consecutive_inner_projection_type := eqv (eq_ty projected) (pf projected) (pf front).
Theorem consecutive_inner_projection_ok :
  ok_tm K bare_kernel G consecutive_inner_projection consecutive_inner_projection_type.
Proof.
  assert (args : ok_sub K bare_kernel G arguments projected_path_join_context).
  { apply ok_snoc; [apply ok_snoc; [exact prefix_ok|]|exact second_projected_ok].
    exact (tm_subst K bare_kernel _ _ _ Inner.fusion_args_ok eq_refl _ _ projected_rule_ok). }
  assert (fin : ok_sub K bare_kernel G
    (sub_extend finish_prefix (subst_tm projected_path_join arguments)) finish_context).
  { apply ok_snoc; [exact finish_prefix_ok|].
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok). }
  exact (tm_subst K bare_kernel _ _ _ fin eq_refl _ _ finish_ok).
Qed.

Print Assumptions consecutive_inner_projection_ok.
