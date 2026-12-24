(* A comparison of cone cells with fixed legs induces a path of
   pullback lifts. Its two projections cancel the old lift triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.Subst Core.Equations Core.FibData Core.InductionEvery.
From CaTTExp Require Core.PullLifts.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation G := PullLifts.PS.
Local Definition W := v 5.
Local Definition P := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition H := eqv (hom W (v 1))
  (comp W (v 0) (v 6) (v 1) (v 2)) (comp W (v 3) (v 7) (v 1) (v 4)).
Local Definition lift c := mp W P (pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) W (v 6) (v 7) c).
Local Definition map_type c := eqv (hom W P) (tm (lift (v 8))) (tm (lift c)).
Local Definition identity := same cell (lift (v 8)).
Definition pullback_cone_cell_change_context := motive_ctx G H (v 8).
Local Definition compare c eta :=
  InductionEvery.J cell G H (v 8) (map_type (v 9)) (ids 9) (pf identity) c eta.
Definition pullback_cone_cell_change := compare (v 9) (v 10).
Theorem pullback_cone_cell_change_ok :
  ok_tm K bare_kernel pullback_cone_cell_change_context pullback_cone_cell_change (map_type (v 9)).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition object (right : bool) := if right then v 3 else v 0.
Local Definition leg_tm (right : bool) := if right then v 7 else v 6.
Local Definition output (right : bool) :=
  let p := if right then p_down else p_up in
  mp P (object right) (p st (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Definition triangle (right : bool) c :=
  let beta := if right then pair_down else pair_up in
  eqn W (object right) (leg_tm right) (tm (cmp (lift c) (output right)))
    (beta st cell (v 0) (v 1) (v 2) (v 3) (v 4) W (v 6) (v 7) c).
Local Definition path c eta := eqn W P (tm (lift (v 8))) (tm (lift c)) (compare c eta).
Local Definition projected right c eta := post_ cell (path c eta) (output right).
Local Definition computed right c := thn cell (turn cell (triangle right (v 8))) (triangle right c).
Definition pullback_cone_cell_change_at_type right :=
  let actual := projected right (v 9) (v 10) in
  eqv (eq_ty actual) (pf actual) (pf (computed right (v 9))).
Local Definition beta := J_comp cell G H (v 8) (map_type (v 9)) (ids 9) (pf identity).
Local Definition base (right : bool) :=
  let h := mp (v 0) (v 1) (v 3) in let p := mp (v 1) (v 2) (v 4) in
  let A := eqv (hom (v 0) (v 1)) (tm h) (tm h) in
  let q := eqn (v 0) (v 1) (tm h) (tm h) (v 5) in
  let d := eqn (v 0) (v 2) (v 7) (tm (cmp h p)) (v 8) in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; A;
    eqv A (v 5) (pf (same cell h)); ob 0 2; eq_ty d]
    (eq_ty (post_ cell q p)) (pf (post_ cell q p)) (pf (thn cell (turn cell d) d))
    [W; P; object right; tm (lift (v 8)); tm (output right);
     compare (v 8) (refl_ cell H (v 8)); beta; leg_tm right; pf (triangle right (v 8))].
Definition pullback_cone_cell_change_at right :=
  InductionEvery.J cell G H (v 8) (pullback_cone_cell_change_at_type right) (ids 9)
    (base right) (v 9) (v 10).
Theorem pullback_cone_cell_change_at_ok right :
  ok_tm K bare_kernel pullback_cone_cell_change_context (pullback_cone_cell_change_at right)
    (pullback_cone_cell_change_at_type right).
Proof. destruct right; refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_cone_cell_change_ok.
Print Assumptions pullback_cone_cell_change_at_ok.
