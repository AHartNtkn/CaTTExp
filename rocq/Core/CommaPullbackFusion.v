(* Normalize the path used by comma morphisms to the path used in
   composition of ordinary pullback lifts. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.CocartesianForm Core.OverIdentity Core.Subst.
From CaTTExp Require Import Core.GroupoidArrowBoundary.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition h := mp (v 0) (v 3) (v 4).
Local Definition left := mp (v 0) (v 1) (v 2).
Local Definition target := mp (v 3) (v 1) (v 5).
Local Definition base := mp (v 1) (v 7) (v 8).
Local Definition compared_arrow := eqn (v 0) (v 1) (tm left) (tm (cmp h target)) (v 6).
Local Definition after := after_c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8) (v 6).
Local Definition after_direct := thn cell (post_ cell compared_arrow base) (assoc cell h target base).
Local Definition after_types : list (Ty K) :=
  [star; star; ob 0 1; star; ob 0 3; ob 3 1; eq_ty compared_arrow; star; ob 1 7].
Local Definition after_comparison := FibData.under cell after_types
  (eq_ty after_direct) after (pf after_direct) (map v (seq 0 9)).
Local Lemma after_comparison_ok :
  ok_tm K bare_kernel (ctx_of after_types) after_comparison
    (eqv (eq_ty after_direct) after (pf after_direct)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition qL := PullLifts.UE.
Local Definition qR := PullLifts.UX.
Local Definition qh := PullLiftLoops.Fh.
Local Definition baseL := PullLiftLoops.Fp.
Local Definition baseR := PullLiftLoops.Fi.
Local Definition targetL := PullLiftLoops.Fe'.
Local Definition targetR := PullLiftLoops.Fx'.
Local Definition source_left := tm (cmp (lhs_m qL) baseL).
Local Definition source_right := tm (cmp (lhs_m qR) baseR).
Local Definition target_left := tm (cmp qh (cmp targetL baseL)).
Local Definition target_right := tm (cmp qh (cmp targetR baseR)).
Local Definition left_direct := thn cell (post_ cell qL baseL) (assoc cell qh targetL baseL).
Local Definition right_direct := thn cell (post_ cell qR baseR) (assoc cell qh targetR baseR).
Local Definition after_args X e e' m path := subs [v 5; X; e; v 9; v 13; e'; path; v 1; m].
Local Definition left_args := after_args (v 0) (v 6) (v 10) (v 2) (v 14).
Local Definition right_args := after_args (v 3) (v 7) (v 11) (v 4) (v 15).
Local Definition left_change := subst_tm after left_args.
Local Definition right_change := subst_tm after right_args.
Local Definition middle := pf (pre_ cell qh PullLiftLoops.Fc').

Definition comma_pullback_fusion_context := ctx_of PullLifts.Mg1.
Definition comma_carried_cone :=
  path_with_endpoint_changes (v 5) (v 1) source_left target_left target_right source_right
    left_change middle right_change.

Local Definition normalization_context : list (Ty K) :=
  let H := ob 0 1 in
  let P i j := eqv H (v i) (v j) in
  [star; star; H; H; H; H; H; H;
   P 2 3; P 3 4; P 4 5; P 6 5; P 7 6;
   P 2 4; P 7 5;
   eqv (P 2 4) (v 13) (pf (thn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 8))
      (eqn (v 0) (v 1) (v 3) (v 4) (v 9))));
   eqv (P 7 5) (v 14) (pf (thn cell (eqn (v 0) (v 1) (v 7) (v 6) (v 12))
      (eqn (v 0) (v 1) (v 6) (v 5) (v 11))))].
Local Definition normalized :=
  let p i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  pf (path cell (p 2 3 8) [p 3 4 9; p 4 5 10; Equations.turn cell (p 6 5 11); Equations.turn cell (p 7 6 12)]).
Local Definition carried :=
  path_with_endpoint_changes (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 13) (v 10) (v 14).
Local Definition normalize_args :=
  [v 5; v 1; source_left; tm (cmp (cmp qh targetL) baseL); target_left; target_right;
   tm (cmp (cmp qh targetR) baseR); source_right;
   pf (post_ cell qL baseL); pf (assoc cell qh targetL baseL); middle;
   pf (assoc cell qh targetR baseR); pf (post_ cell qR baseR); left_change; right_change;
   subst_tm after_comparison left_args; subst_tm after_comparison right_args].
Definition comma_carried_cone_normalization :=
  FibData.under cell normalization_context (eqv (ob 0 1) (v 2) (v 7)) carried normalized normalize_args.

Theorem comma_carried_cone_normalization_ok :
  ok_tm K bare_kernel comma_pullback_fusion_context comma_carried_cone_normalization
    (eqv (eq_ty PullLiftLoops.Fsol) comma_carried_cone (pf PullLiftLoops.Fsol)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_carried_cone_normalization_ok.
