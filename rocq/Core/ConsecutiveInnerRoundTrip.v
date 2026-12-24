(* The map from consecutive restriction through the composite to the
   inner pullback agrees with the inner projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms
  Core.PullbackComposition Core.PullbackCompositeRoundTrip Core.PullbackReconstruction
  Core.CommaPullbackInverse Core.PullbackCompositionBoundary.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.ConsecutiveInnerCone.
Import ListNotations.
Module Comp := PullbackCompositeRoundTrip.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := consecutive_restriction_context.
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation S := (v 5).
Local Abbreviation P := Comp.P.
Local Abbreviation Q := Comp.Q.
Local Abbreviation F := Comp.F.
Local Abbreviation p := Comp.p.
Local Abbreviation u := Comp.u.
Local Abbreviation w := Comp.w.
Local Abbreviation a := Comp.a.
Local Abbreviation r := Comp.r.
Local Abbreviation q := Comp.q.
Local Abbreviation s := Comp.s.
Local Abbreviation f := Comp.f.
Local Abbreviation z := Comp.z.
Local Abbreviation k := Comp.k.
Local Abbreviation g := Comp.g.
Local Abbreviation cP := Comp.cP.
Local Abbreviation cQ := Comp.cQ.
Local Abbreviation cF := Comp.cF.
Local Abbreviation cp := (path cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation ca := (assoc cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).
Local Definition reconstruct_args := subs [A; B; tm p; R; tm u; Q; tm q].
Local Definition c :=
  eqn Q B (tm (cmp (cmp q a) p)) (tm (cmp (cmp q r) u))
    (subst_tm reconstructed_cell reconstruct_args).
Local Definition c_flat := PullbackComposition.consecutive_cone.
Local Definition k_cone := [Q; tm (cmp q a); tm s; pf c_flat].
Local Definition left := lk 5 PullLifts.PS Comp.target_span k_cone 6 A.
Local Definition right := lk 5 PullLifts.PS Comp.target_span k_cone 7 S.
Local Definition left_side := side A B (tm p) k left f.
Local Definition right_side := side S B (tm (cmp w u)) k right z.
Local Definition flat_compatibility :=
  Comp.solved_to_paste c_flat left_side right_side (buq k cF)
    (PullLifts.lift_agree Comp.target_span k_cone).

Local Definition same_whisker a p :=
  let a0 := mpv 0 1 3 in let p0 := mpv 1 2 4 in let z := cpost (same cell a0) p0 in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2] (eq_ty z) (pf z)
    (pf (same cell (cmp a0 p0))) [dom a; cod_ a; cod_ p; tm a; tm p].
Local Definition unitor_comparison :=
  let H := ob 0 1 in
  let e i j k := eqvv 0 1 (v i) (v j) k in
  let a_ := e 2 3 8 in let b_ := e 3 4 9 in let c_ := e 4 5 10 in
  let d_ := e 5 6 11 in let e_ := e 6 7 12 in let l := e 2 2 13 in let loop_r := e 5 5 14 in
  let want := cp a_ [b_; c_; d_; e_] in
  let from := cp (cp l [a_; b_; c_; ct loop_r]) [d_; e_] in
  FibData.under cell
    [star; star; H; H; H; H; H; H; eq_ty a_; eq_ty b_; eq_ty c_; eq_ty d_; eq_ty e_; eq_ty l; eq_ty loop_r;
      eqv (eq_ty l) (pf l) (pf (same cell (lhs_m l)));
      eqv (eq_ty loop_r) (pf loop_r) (pf (same cell (lhs_m loop_r)))]
    (eq_ty want) (pf want) (pf from)
    [Q; B; lhs c; rhs (ca q a p); rhs (cpre q cP); rhs c; rhs (cpost cQ u); rhs c_flat;
     pf (ca q a p); pf (cpre q cP); pf (ct (ca q r u)); pf (cpost cQ u); pf (ca s w u);
     pf (cpost (same cell (cmp q a)) p); pf (cpost (same cell (cmp q r)) u);
     same_whisker (cmp q a) p; same_whisker (cmp q r) u].

Local Definition compatibility_args :=
  subs [A; B; R; S; Q; F; tm p; tm u; tm w; tm (cmp q a); tm (cmp q r); tm s;
    tm f; tm z; tm k; pf c; pf cQ; pf cF; pf left; pf right; pf c_flat;
    unitor_comparison; flat_compatibility].
Local Lemma compatibility_args_ok :
  ok_sub K bare_kernel G compatibility_args consecutive_inner_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition right_lift := cp cQ [cpost right w; ca k z w].
Local Definition fusion_prefix :=
  subs (Comp.inner_span ++ [Q; tm (cmp q a); tm (cmp q r); pf c] ++ Comp.inner_cone ++
    [tm k; pf left; pf right_lift]).
Local Definition moved := subst_tm (pf ConsecutiveInnerCone.wanted) compatibility_args.
Local Definition moved_ok : ok_tm K bare_kernel G (subst_tm consecutive_inner_comparison compatibility_args)
    (eqv (eq_ty c) (pf c) moved).
Proof. exact (tm_subst K bare_kernel _ _ _ compatibility_args_ok eq_refl _ _ consecutive_inner_comparison_ok). Qed.

Local Definition expanded_cone_path :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a0 := e 2 3 8 in let b0 := e 3 4 9 in let c0 := e 4 5 10 in
  let d0 := e 6 5 11 in let e0 := e 7 6 12 in
  let src := cp (cp a0 [b0]) [c0; ct (cp e0 [d0])] in
  let dst := cp a0 [b0; c0; ct d0; ct e0] in
  let solver := FibData.under cell [star; star; H; H; H; H; H; H;
    eq_ty a0; eq_ty b0; eq_ty c0; eq_ty d0; eq_ty e0] (eq_ty src) (pf src) (pf dst) in
  solver [Q; B; lhs c; rhs (cpost left p); rhs left_side;
    tm (cmp k (cmp (cmp z w) u));
    rhs (cpost right_lift u); rhs c;
    pf (cpost left p); pf (ca k f p);
    pf (cpre k Comp.g_cone); pf (ca k (cmp z w) u); pf (cpost right_lift u)].
Local Definition solved_cone := subst_tm (pf PullLiftLoops.Fsol) fusion_prefix.
Local Lemma expanded_cone_path_ok :
  ok_tm K bare_kernel G expanded_cone_path (eqv (eq_ty c) moved solved_cone).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix := subs [Q; B; lhs c; rhs c; pf c; moved; solved_cone].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 7 Comp.join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition solved := subst_tm Comp.join
  (sub_extend (sub_extend join_prefix (subst_tm consecutive_inner_comparison compatibility_args)) expanded_cone_path).
Local Lemma solved_ok : ok_tm K bare_kernel G solved (eqv (eq_ty c) (pf c) solved_cone).
Proof.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend join_prefix (subst_tm consecutive_inner_comparison compatibility_args)) expanded_cone_path)
    Comp.join_context).
  { apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|exact moved_ok]|exact expanded_cone_path_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ Comp.join_ok).
Qed.
Local Definition fusion_args := sub_extend fusion_prefix solved.
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args (ctx_of PullLiftLoops.Ms).
Proof.
  apply ok_snoc; [|exact solved_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition lift := subst_tm reconstructed_map reconstruct_args.
Local Definition fusion := subst_tm PullLiftLoops.PFs fusion_args.
Local Definition bridge := subst_tm pullback_reconstruction reconstruct_args.
Local Definition first := eqn Q P (tm (cmp k g)) lift fusion.
Local Definition second := ct (eqn Q P (tm q) lift bridge).
Definition consecutive_inner_round_trip := pf (cp first [second]).

Local Lemma reconstruction_arguments_ok :
  ok_sub K bare_kernel G reconstruct_args pullback_reconstruction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition trans_context :=
  let H := ob 0 1 in ctx_of [star; star; H; H; H; eqv H (v 2) (v 3); eqv H (v 4) (v 3)].
Local Definition trans :=
  pf (cp (eqvv 0 1 (v 2) (v 3) 5) [ct (eqvv 0 1 (v 4) (v 3) 6)]).
Local Lemma trans_ok : ok_tm K bare_kernel trans_context trans (eqv (ob 0 1) (v 2) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition trans_prefix := subs [Q; P; tm (cmp k g); lift; tm q].
Local Lemma trans_prefix_ok : ok_sub K bare_kernel G trans_prefix (Brep.take 5 trans_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Theorem consecutive_inner_round_trip_ok :
  ok_tm K bare_kernel G consecutive_inner_round_trip (eqv (hom Q P) (tm (cmp k g)) (tm q)).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ CommaPullbackInverse.fusion_rule_ok) as fused.
  pose proof (tm_subst K bare_kernel _ _ _ reconstruction_arguments_ok eq_refl _ _ pullback_reconstruction_ok)
    as reconstructed.
  assert (args : ok_sub K bare_kernel G (sub_extend (sub_extend trans_prefix fusion) bridge) trans_context).
  { apply ok_snoc; [apply ok_snoc; [exact trans_prefix_ok|exact fused]|exact reconstructed]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ trans_ok).
Qed.

Print Assumptions consecutive_inner_round_trip_ok.
