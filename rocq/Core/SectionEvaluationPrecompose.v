(* A comparison of sections over the family precomposes along a map
   with a specified triangle over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition M := v 2.
Local Definition R := v 3.
Local Definition g := mp X Y (v 4).
Local Definition m := mp M R (v 5).
Local Definition s := mp X R (v 6).
Local Definition t := mp Y R (v 7).
Local Definition gamma := eqn X R (tm s) (tm (cmp g t)) (v 8).
Local Definition e i := mp Y M (v i).
Local Definition triangle i j := eqn Y R (tm (cmp (e i) m)) (tm t) (v j).
Local Definition alpha := eqn Y M (tm (e 9)) (tm (e 10)) (v 13).
Local Definition over := post_ cell alpha m.
Local Definition pre_triangle g m e theta gamma :=
  path cell (assoc cell g e m) [pre_ cell g theta; turn cell gamma].
Local Definition d := pre_triangle g m (e 9) (triangle 9 11) gamma.
Local Definition d' := pre_triangle g m (e 10) (triangle 10 12) gamma.
Local Definition moved := pre_ cell g alpha.
Local Definition under := post_ cell moved m.
Definition section_evaluation_precompose_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 2 3; ob 0 3; ob 1 3; eq_ty gamma;
    ob 1 2; ob 1 2; eq_ty (triangle 9 11); eq_ty (triangle 10 12); eq_ty alpha;
    eqv (eq_ty (triangle 9 11)) (v 11) (pf (thn cell over (triangle 10 12)))].

Local Definition interim := pre_triangle g m (e 9) (thn cell over (triangle 10 12)) gamma.
Local Definition replace_law :=
  let gg := mp (v 0) (v 1) (v 3) in
  let H := ob 1 2 in
  let a i := eqn (v 1) (v 2) (v 4) (v 5) (v i) in
  let back := eqn (v 0) (v 2) (v 6) (tm (cmp gg (mp (v 1) (v 2) (v 5)))) (v 10) in
  let front := eqn (v 0) (v 2) (v 11) (tm (cmp gg (mp (v 1) (v 2) (v 4)))) (v 12) in
  let path i := path cell front [pre_ cell gg (a i); turn cell back] in
  FibData.under cell [star; star; star; ob 0 1; H; H; ob 0 2; eq_ty (a 7); eq_ty (a 8);
    eqv (eq_ty (a 7)) (v 7) (v 8); eq_ty back; ob 0 2; eq_ty front]
    (eq_ty (path 7)) (pf (path 7)) (pf (path 8))
    [X; Y; R; tm g; lhs (triangle 9 11); tm t; tm s; v 11; pf (thn cell over (triangle 10 12));
     v 14; pf gamma; lhs d; pf (assoc cell g (e 9) m)].
Local Definition distribute :=
  let gg := mp (v 0) (v 1) (v 4) in let mm := mp (v 2) (v 3) (v 5) in
  let a := eqn (v 1) (v 2) (v 8) (v 9) (v 11) in
  let eqn1 := eqn (v 1) (v 3) (tm (cmp (mp (v 1) (v 2) (v 9)) mm)) (v 7) (v 10) in
  let span := eqn (v 0) (v 3) (v 6) (tm (cmp gg (mp (v 1) (v 3) (v 7)))) (v 12) in
  let left := pre_triangle gg mm (mp (v 1) (v 2) (v 8)) (thn cell (post_ cell a mm) eqn1) span in
  let right := thn cell (post_ cell (pre_ cell gg a) mm)
    (pre_triangle gg mm (mp (v 1) (v 2) (v 9)) eqn1 span) in
  FibData.under cell [star; star; star; star; ob 0 1; ob 2 3; ob 0 3; ob 1 3; ob 1 2; ob 1 2;
    eq_ty eqn1; eq_ty a; eq_ty span] (eq_ty left) (pf left) (pf right)
    [X; Y; M; R; tm g; tm m; tm s; tm t; tm (e 9); tm (e 10); v 12; v 13; pf gamma].
Definition section_evaluation_precompose :=
  tr2 X R (lhs d) (rhs d) (pf d) (pf interim) (pf (thn cell under d')) replace_law distribute.
Theorem section_evaluation_precompose_ok :
  ok_tm K bare_kernel section_evaluation_precompose_context section_evaluation_precompose
    (eqv (eq_ty d) (pf d) (pf (thn cell under d'))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_evaluation_precompose_ok.
