(* Reverse an evaluation comparison with its matching family triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition X := v 0.
Local Definition M := v 1.
Local Definition R := v 2.
Local Definition m := mp M R (v 3).
Local Definition f := mp X M (v 4).
Local Definition g := mp X M (v 5).
Local Definition a := eqn X M (tm f) (tm g) (v 6).
Local Definition d := eqn X R (tm (cmp f m)) (v 7) (v 8).
Local Definition e := eqn X R (tm (cmp g m)) (v 7) (v 9).
Local Definition q := post_ cell a m.
Local Definition ra := post_ cell (turn cell a) m.
Definition section_evaluation_comparison_reverse_context :=
  ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; eq_ty a; ob 0 2; eq_ty d; eq_ty e;
    eqv (eq_ty d) (pf d) (pf (thn cell q e))].
Local Definition intermediate := thn cell (turn cell q) d.
Local Definition reverse_law :=
  let H := ob (K := K) 0 1 in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let e0 := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in
  let d0 := eqn (v 0) (v 1) (v 2) (v 4) (v 7) in
  FibData.under cell [star; star; H; H; H; eq_ty p; eq_ty e0; eq_ty d0;
    eqv (eq_ty d0) (pf d0) (pf (thn cell p e0))]
    (eq_ty e0) (pf e0) (pf (thn cell (turn cell p) d0))
    [X; R; lhs d; lhs e; rhs d; pf q; pf e; pf d; v 10].
Local Definition post_inverse :=
  FibData.under cell [star; star; star; ob 1 2; ob 0 1; ob 0 1; eq_ty a]
    (eq_ty ra) (pf (turn cell q)) (pf ra) (Row 0 7).
Local Definition swap_post :=
  let H := ob (K := K) 0 1 in
  let p i := eqn (v 0) (v 1) (v 2) (v 3) (v i) in
  let d0 := eqn (v 0) (v 1) (v 3) (v 4) (v 8) in
  let join i := thn cell (p i) d0 in
  FibData.under cell [star; star; H; H; H; eq_ty (p 5); eq_ty (p 6);
    eqv (eq_ty (p 5)) (v 5) (v 6); eq_ty d0]
    (eq_ty (join 5)) (pf (join 5)) (pf (join 6))
    [X; R; lhs e; lhs d; rhs e; pf (turn cell q); pf ra; post_inverse; pf d].
Definition section_evaluation_comparison_reverse :=
  tr2 X R (lhs e) (rhs e) (pf e) (pf intermediate) (pf (thn cell ra d)) reverse_law swap_post.
Theorem section_evaluation_comparison_reverse_ok :
  ok_tm K bare_kernel section_evaluation_comparison_reverse_context section_evaluation_comparison_reverse
    (eqv (eq_ty e) (pf e) (pf (thn cell ra d))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_evaluation_comparison_reverse_ok.
