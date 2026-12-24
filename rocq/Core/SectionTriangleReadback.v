(* Recover a triangle from the result of moving it across a square. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition H := ob (K := K) 0 1.
Local Definition p a b i := eqn (v 0) (v 1) (v a) (v b) (v i).
Local Definition d := p 2 5 6.
Local Definition x := p 2 3 7.
Local Definition y := p 3 4 8.
Local Definition z := p 5 4 9.
Local Definition moved := cv (v 0) (v 1) (lhs d) (rhs d) (pf d)
  (rhs x) (pf x) (rhs z) (pf z).
Local Definition joined i := path cell x [p 3 4 i; turn cell z].
Local Definition initial_context := [star; star; H; H; H; H; eq_ty d; eq_ty x; eq_ty y; eq_ty z].
Definition section_triangle_readback_context :=
  ctx_of (initial_context ++ [eqv (eq_ty y) moved (pf y)]).
Local Definition solved_x := path cell d [z; turn cell y].
Local Definition solved_reading := solve (l4 d x z y ++ [v 10]).
Local Definition junction := path cell solved_x [y; turn cell z].
Local Definition simplify :=
  let d0 := p 2 3 6 in let z0 := p 3 5 7 in let y0 := p 4 5 8 in
  let loop := path cell (path cell d0 [z0; turn cell y0]) [y0; turn cell z0] in
  FibData.under cell [star; star; H; H; H; H; eq_ty d0; eq_ty z0; eq_ty y0]
    (eq_ty d0) (pf loop) (pf d0)
    [v 0; v 1; lhs d; rhs d; lhs y; rhs y; pf d; pf z; pf y].
Local Definition compare :=
  let H := ob 0 1 in
  let left i := p 2 3 i in let right := p 5 4 8 in
  let middle := p 3 4 9 in
  let paste i := path cell (left i) [middle; turn cell right] in
  FibData.under cell [star; star; H; H; H; H; eq_ty (left 6); eq_ty (left 7);
    eq_ty right; eq_ty middle; eqv (eq_ty (left 6)) (v 6) (v 7)]
    (eq_ty (paste 6)) (pf (paste 7)) (pf (paste 6))
    [v 0; v 1; v 2; v 3; v 4; v 5; pf x; pf solved_x; pf z; pf y; solved_reading].
Local Definition inverse :=
  FibData.under cell [star; star; H; H; eq_ty (p 2 3 4); eq_ty (p 2 3 5);
    eqv (eq_ty (p 2 3 4)) (v 4) (v 5)] (eq_ty (p 2 3 4)) (v 5) (v 4)
    [v 0; v 1; lhs d; rhs d; pf junction; pf d; simplify].
Definition section_triangle_readback :=
  tr2 (v 0) (v 1) (lhs d) (rhs d) (pf d) (pf junction) (pf (joined 8)) inverse compare.
Definition section_triangle_readback_type := eqv (eq_ty d) (pf d) (pf (joined 8)).
Theorem section_triangle_readback_ok :
  ok_tm K bare_kernel section_triangle_readback_context section_triangle_readback
    section_triangle_readback_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_triangle_readback_ok.
