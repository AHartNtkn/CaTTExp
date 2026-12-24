(* The triangle transported along the two sides of its square. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.PullLifts.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition H : Ty K := ob 0 1.
Local Definition p a b c := eqn (v 0) (v 1) (v a) (v b) (v c).
Local Definition x := p 2 3 6.
Local Definition y := p 3 4 7.
Local Definition z := p 5 4 8.
Local Definition x' := p 2 3 9.
Local Definition d := path cell x [y; turn cell z].
Local Definition moved a := cv (v 0) (v 1) (v 2) (v 5) (pf d)
  (v 3) (pf a) (v 4) (pf z).
Definition section_triangle_cancel_context :=
  ctx_of [star; star; H; H; H; H; eq_ty x; eq_ty y; eq_ty z; eq_ty x';
    eqv (eq_ty x) (pf x') (pf x)].
Definition section_triangle_cancel_type := eqv (eq_ty y) (moved x') (pf y).
Local Definition simplify :=
  FibData.under cell [star; star; H; H; H; H; eq_ty x; eq_ty y; eq_ty z]
    (eq_ty y) (moved x) (pf y) (map v (seq 0 9)).
Local Definition cv_change := PullLifts.nn [v 0; v 1; lhs d; rhs d; pf d;
  rhs x; pf x; rhs z; pf z; pf x'; v 10; pf z; refl_ cell (eq_ty z) (pf z)].
Definition section_triangle_cancel :=
  tr2 (v 0) (v 1) (lhs y) (rhs y) (moved x') (moved x) (pf y) cv_change simplify.
Theorem section_triangle_cancel_ok :
  ok_tm K bare_kernel section_triangle_cancel_context section_triangle_cancel section_triangle_cancel_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_triangle_cancel_ok.
