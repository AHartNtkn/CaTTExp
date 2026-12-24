(* Read triangle transport as comparison after projection of the map path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition H := ob (K := K) 0 1.
Local Definition p := eqn (v 0) (v 1) (v 2) (v 3) (v 5).
Local Definition d := eqn (v 0) (v 1) (v 2) (v 4) (v 6).
Local Definition e := eqn (v 0) (v 1) (v 3) (v 4) (v 7).
Local Definition carried := thn cell (turn cell p) d.
Local Definition center := thn cell p carried.
Local Definition expected := thn cell p e.
Definition section_evaluation_forward_law_context :=
  ctx_of [star; star; H; H; H; eq_ty p; eq_ty d; eq_ty e;
    eqv (eq_ty e) (pf carried) (pf e)].
Local Definition unit := FibData.under cell [star; star; H; H; H; eq_ty p; eq_ty d]
  (eq_ty d) (pf d) (pf center) (Row 0 7).
Local Definition move :=
  let r i := eqn (v 0) (v 1) (v 3) (v 4) (v i) in
  let join i := thn cell p (r i) in
  FibData.under cell [star; star; H; H; H; eq_ty p; eq_ty (r 6); eq_ty (r 7);
    eqv (eq_ty (r 6)) (v 6) (v 7)] (eq_ty (join 6)) (pf (join 6)) (pf (join 7))
    [v 0; v 1; v 2; v 3; v 4; pf p; pf carried; pf e; v 8].
Definition section_evaluation_forward_law :=
  tr2 (v 0) (v 1) (lhs d) (rhs d) (pf d) (pf center) (pf expected) unit move.
Theorem section_evaluation_forward_law_ok :
  ok_tm K bare_kernel section_evaluation_forward_law_context section_evaluation_forward_law
    (eqv (eq_ty d) (pf d) (pf expected)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_evaluation_forward_law_ok.
