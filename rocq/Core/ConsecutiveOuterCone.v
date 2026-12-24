(* The cone compatibility for the outer component of consecutive restriction. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms
  Core.PullbackCompositionBoundary.
From CaTTExp Require Core.CoverPoints.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation cp := (path cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation ca := (assoc cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).
Local Abbreviation Q := (v 0).
Local Abbreviation P := (v 1).
Local Abbreviation R := (v 2).
Local Abbreviation S := (v 3).
Local Abbreviation F := (v 4).
Local Definition q := mp Q P (v 5).
Local Definition k := mp Q F (v 6).
Local Definition g := mp F P (v 7).
Local Definition r := mp P R (v 8).
Local Definition s := mp Q S (v 9).
Local Definition z := mp F S (v 10).
Local Definition w := mp S R (v 11).
Local Definition xi := eqn Q P (tm (cmp k g)) (tm q) (v 12).
Local Definition beta := eqn Q S (tm s) (tm (cmp k z)) (v 13).
Local Definition cQ := eqn Q R (tm (cmp q r)) (tm (cmp s w)) (v 14).
Local Definition old_beta := eqn F R (tm (cmp z w)) (tm (cmp g r)) (v 15).
Local Definition inner_beta := eqn F R (tm (cmp z w)) (tm (cmp g r)) (v 16).
Local Definition right_lift := cp cQ [cpost beta w; ca k z w].
Local Definition alpha_at_base := cpost (ct xi) r.
Local Definition xi_at_base := cpost xi r.
Local Definition first := ca k g r.
Local Definition second := cpre k (ct inner_beta).
Local Definition third := ct right_lift.
Local Definition inner_projected := cp first [second; third].
Local Definition after_reversal := cp right_lift [ct second; ct first].
Local Definition actual_inner := cpre k (ct old_beta).
Local Definition inverse_projected law :=
  let H := ob 0 1 in let e := eqvv 0 1 (v 2) (v 3) 4 in let f := eqvv 0 1 (v 2) (v 3) 5 in
  FibData.under cell [star; star; H; H; eq_ty e; eq_ty f; eqv (eq_ty e) (pf e) (pf f)]
    (eq_ty (ct e)) (pf (ct e)) (pf (ct f))
    [Q; R; lhs xi_at_base; rhs xi_at_base; pf xi_at_base; pf inner_projected; law].
Local Definition project_inverse :=
  let e := eqvv 0 1 (v 2) (v 3) 4 in let m := mpv 1 5 6 in
  let left := cpost (ct e) m in let right := ct (cpost e m) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty e; star; ob 1 5]
    (eq_ty left) (pf left) (pf right)
    [Q; P; lhs xi; rhs xi; pf xi; R; tm r].
Local Definition reverse_brackets :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a0 := e 2 3 6 in let b0 := e 3 4 7 in let d0 := e 5 4 8 in
  let left := ct (cp a0 [b0; ct d0]) in let right := cp d0 [ct b0; ct a0] in
  FibData.under cell [star; star; H; H; H; H; eq_ty a0; eq_ty b0; eq_ty d0]
    (eq_ty left) (pf left) (pf right)
    [Q; R; lhs first; rhs first; rhs second; rhs third;
      pf first; pf second; pf right_lift].
Local Definition reversed law :=
  PullbackCompositionBoundary.join alpha_at_base (ct xi_at_base) after_reversal
    project_inverse (PullbackCompositionBoundary.join (ct xi_at_base) (ct inner_projected) after_reversal
      (inverse_projected law) reverse_brackets).
Local Definition compare_leg :=
  let H := ob 1 2 in let x := eqvv 1 2 (v 4) (v 5) 6 in let y := eqvv 1 2 (v 4) (v 5) 7 in
  let m := mpv 0 1 3 in
  let left := ct (cpre m (ct y)) in let right := ct (cpre m (ct x)) in
  FibData.under cell [star; star; star; ob 0 1; H; H; eq_ty x; eq_ty y; eqv (eq_ty x) (pf x) (pf y)]
    (eq_ty left) (pf left) (pf right)
    [Q; F; R; tm k; lhs old_beta; rhs old_beta; pf old_beta; pf inner_beta; (v 17)].

Local Definition cQ1 := cpost beta w.
Local Definition cQ2 := ca k z w.
Local Definition expand_alpha law :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a := e 2 3 8 in let b := e 3 4 9 in let c := e 4 5 10 in
  let d := e 5 6 11 in let d' := e 5 6 12 in let m := e 6 7 13 in
  let left := cp (cp a [b; c]) [d; m] in let right := cp a [b; c; d'; m] in
  let move := FibData.under cell [star; star; H; H; H; H; H; H;
    eq_ty a; eq_ty b; eq_ty c; eq_ty d; eq_ty d'; eq_ty m; eqv (eq_ty d) (pf d) (pf d')]
    (eq_ty left) (pf left) (pf right)
    [Q; R; lhs cQ; rhs cQ; rhs cQ1; rhs cQ2; lhs actual_inner; lhs first;
     pf cQ; pf cQ1; pf cQ2; pf (ct second); pf (ct actual_inner); pf (ct first); compare_leg] in
  PullbackCompositionBoundary.join alpha_at_base after_reversal
    (cp cQ [cQ1; cQ2; ct actual_inner; ct first]) (reversed law) move.

Local Definition solved_path_of law :=
  CoverPoints.calc [(0, true, cQ); (1, true, cQ1); (2, true, cQ2);
      (3, false, actual_inner); (4, false, first)]
    [(0, 5, alpha_at_base, (fun g _ => cp (g 0) [g 1; g 2; ct (g 3); ct (g 4)]), expand_alpha law)]
    (fun g _ => g 0) (fun g s => cp (s 0) [g 4; g 3; ct (g 2); ct (g 1)]).

Definition consecutive_outer_cone_context :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 0 4; ob 4 1; ob 1 2;
    ob 0 3; ob 4 3; ob 3 2; eq_ty xi; eq_ty beta; eq_ty cQ; eq_ty old_beta; eq_ty inner_beta;
    eqv (eq_ty old_beta) (pf old_beta) (pf inner_beta);
    eqv (eq_ty xi_at_base) (pf xi_at_base) (pf inner_projected)].
Definition consecutive_outer_cone_comparison := solved_path_of (v 18).
Definition consecutive_outer_cone_type :=
  eqv (eq_ty cQ) (pf cQ) (pf (cp alpha_at_base [first; actual_inner; ct cQ2; ct cQ1])).
Theorem consecutive_outer_cone_comparison_ok :
  ok_tm K bare_kernel consecutive_outer_cone_context consecutive_outer_cone_comparison
    consecutive_outer_cone_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions consecutive_outer_cone_comparison_ok.
