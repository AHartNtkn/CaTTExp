(* Cancel a shared projection path after reversing the second comparison. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition output := mp (v 1) (v 2) (v 3).
Local Definition e := eqn (v 0) (v 1) (v 4) (v 5) (v 7).
Local Definition d := eqn (v 0) (v 1) (v 6) (v 5) (v 8).
Local Definition lhs := post_ cell (thn cell e (turn cell d)) output.
Local Definition rhs := thn cell (post_ cell e output) (turn cell (post_ cell d output)).
Definition post_inverse_pair_context : Ctx K :=
  let H := ob 0 1 in
  ctx_of [star; star; star; ob 1 2; H; H; H; eq_ty e; eq_ty d].
Definition post_inverse_pair_type := eqv (eq_ty lhs) (pf lhs) (pf rhs).
Definition post_inverse_pair := coh_ cell post_inverse_pair_context post_inverse_pair_type (ids 9).
Theorem post_inverse_pair_ok :
  ok_tm K bare_kernel post_inverse_pair_context post_inverse_pair post_inverse_pair_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition alpha := eqn (v 0) (v 1) (v 2) (v 3) (v 6).
Local Definition beta := eqn (v 0) (v 1) (v 3) (v 5) (v 7).
Local Definition common := eqn (v 0) (v 1) (v 2) (v 4) (v 8).
Local Definition front := eqn (v 0) (v 1) (v 2) (v 4) (v 9).
Local Definition back := eqn (v 0) (v 1) (v 5) (v 4) (v 10).
Definition projected_triangle_cancel_context : Ctx K :=
  let H := ob 0 1 in
  ctx_of [star; star; H; H; H; H; eq_ty alpha; eq_ty beta; eq_ty common; eq_ty front; eq_ty back;
    eqv (eq_ty front) (pf front) (pf common);
    eqv (eq_ty back) (pf back) (pf (path cell (turn cell beta) [turn cell alpha; common]))].
Definition projected_triangle_cancel_type :=
  eqv (eq_ty (thn cell front (turn cell back)))
    (pf (thn cell front (turn cell back))) (pf (thn cell alpha beta)).
Definition projected_triangle_cancel :=
  coh_ cell projected_triangle_cancel_context projected_triangle_cancel_type (ids 13).
Theorem projected_triangle_cancel_ok :
  ok_tm K bare_kernel projected_triangle_cancel_context projected_triangle_cancel projected_triangle_cancel_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions post_inverse_pair_ok.
Print Assumptions projected_triangle_cancel_ok.
