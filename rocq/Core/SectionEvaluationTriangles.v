(* Compose comparisons between evaluations that preserve their triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.PointMorphisms
  Core.ProjectedPathJoin.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition F i := mp (v 0) (v 1) (v i).
Local Definition m := mp (v 1) (v 2) (v 3).
Local Definition p := eqn (v 0) (v 1) (tm (F 4)) (tm (F 5)) (v 7).
Local Definition q := eqn (v 0) (v 1) (tm (F 5)) (tm (F 6)) (v 8).
Local Definition T i j := eqn (v 0) (v 2) (tm (cmp (F i) m)) (v 9) (v j).
Local Definition d := T 4 10.
Local Definition e := T 5 11.
Local Definition k := T 6 12.
Local Definition pa := post_ cell p m.
Local Definition qa := post_ cell q m.
Local Definition pq := post_ cell (thn cell p q) m.

Definition section_evaluation_triangles_context :=
  ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; eq_ty p; eq_ty q; ob 0 2;
    eq_ty d; eq_ty e; eq_ty k;
    eqv (eq_ty d) (pf d) (pf (thn cell pa e));
    eqv (eq_ty k) (pf (thn cell (turn cell qa) e)) (pf k)].
Module CancelRight.
Local Definition H := ob (K := K) 0 1.
Local Definition x := eqn (v 0) (v 1) (v 2) (v 3) (v 5).
Local Definition y := eqn (v 0) (v 1) (v 3) (v 4) (v 6).
Local Definition t := thn cell x y.
Local Definition z := eqn (v 0) (v 1) (v 2) (v 4) (v 7).
Local Definition step := thn cell t (turn cell y).
Local Definition finish := thn cell z (turn cell y).
Local Definition unit := FibData.under cell [star; star; H; H; H; eq_ty x; eq_ty y]
  (eq_ty x) (pf x) (pf step) (Row 0 7).
Local Definition move :=
  let H := ob 0 1 in
  let a i := eqn (v 0) (v 1) (v 2) (v 4) (v i) in
  let b := eqn (v 0) (v 1) (v 3) (v 4) (v 7) in
  let append i := thn cell (a i) (turn cell b) in
  FibData.under cell [star; star; H; H; H; eq_ty (a 5); eq_ty (a 6); eq_ty b;
    eqv (eq_ty (a 5)) (v 6) (v 5)]
    (eq_ty (append 5)) (pf (append 5)) (pf (append 6))
    [v 0; v 1; v 2; v 3; v 4; pf t; pf z; pf y; v 8].
Definition context := ctx_of [star; star; H; H; H; eq_ty x; eq_ty y; eq_ty z;
  eqv (eq_ty z) (pf z) (pf t)].
Definition proof := tr2 (v 0) (v 1) (lhs x) (rhs x) (pf x) (pf step) (pf finish) unit move.
End CancelRight.

Local Definition first := subst_tm CancelRight.proof
  (subs [v 0; v 2; lhs pa; rhs pa; rhs e; pf pa; pf e; pf d; v 13]).
Module CancelLeft.
Local Definition H := ob (K := K) 0 1.
Local Definition q := eqn (v 0) (v 1) (v 2) (v 3) (v 5).
Local Definition e := eqn (v 0) (v 1) (v 2) (v 4) (v 6).
Local Definition k := eqn (v 0) (v 1) (v 3) (v 4) (v 7).
Local Definition from := thn cell (turn cell q) e.
Local Definition combine t := thn cell (turn cell (turn cell e)) (turn cell t).
Local Definition unit := FibData.under cell [star; star; H; H; H; eq_ty q; eq_ty e]
  (eq_ty q) (pf q) (pf (combine from)) (Row 0 7).
Local Definition move :=
  let H := ob 0 1 in
  let base := eqn (v 0) (v 1) (v 2) (v 4) (v 5) in
  let step i := eqn (v 0) (v 1) (v 3) (v 4) (v i) in
  let paste i := thn cell (turn cell (turn cell base)) (turn cell (step i)) in
  FibData.under cell [star; star; H; H; H; eq_ty base; eq_ty (step 6); eq_ty (step 7);
    eqv (eq_ty (step 6)) (v 6) (v 7)] (eq_ty (paste 6)) (pf (paste 6)) (pf (paste 7))
    [v 0; v 1; v 2; v 3; v 4; pf e; pf from; pf k; v 8].
Definition context := ctx_of [star; star; H; H; H; eq_ty q; eq_ty e; eq_ty k;
  eqv (eq_ty k) (pf from) (pf k)].
Definition proof := tr2 (v 0) (v 1) (lhs q) (rhs q) (pf q) (pf (combine from))
  (pf (combine k)) unit move.
End CancelLeft.

Local Definition second := subst_tm CancelLeft.proof
  (subs [v 0; v 2; lhs qa; rhs qa; rhs e; pf qa; pf e; pf k; v 14]).
Local Definition joined := subst_tm projected_path_join
  (subs (Row 0 11 ++ [pf (turn cell e); pf (turn cell k); first; second])).
Definition section_evaluation_triangles :=
  let H := ob 0 1 in
  let d0 := eqn (v 0) (v 1) (v 2) (v 4) (v 5) in
  let k0 := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in
  let r := eqn (v 0) (v 1) (v 2) (v 3) (v 7) in
  FibData.under cell [star; star; H; H; H; eq_ty d0; eq_ty k0; eq_ty r;
    eqv (eq_ty r) (pf r) (pf (thn cell d0 (turn cell k0)))]
    (eq_ty d0) (pf d0) (pf (thn cell r k0))
    [v 0; v 2; lhs d; lhs k; rhs d; pf d; pf k; pf pq; joined].
Definition section_evaluation_triangles_type := eqv (eq_ty d) (pf d) (pf (thn cell pq k)).
Theorem section_evaluation_triangles_ok :
  ok_tm K bare_kernel section_evaluation_triangles_context section_evaluation_triangles
    section_evaluation_triangles_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_evaluation_triangles_ok.
