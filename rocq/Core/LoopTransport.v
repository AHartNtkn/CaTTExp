(* Transport of a loop along a path of its endpoint. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.InductionEvery Core.GroupoidFibrations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Definition transport_loop W A x y p e := carry W A x x y y p p e.
Local Definition W := v 0.
Local Definition A := v 1.
Local Definition H := hom W A.
Local Definition x := v 2.
Local Definition y := v 3.
Local Definition p := v 4.
Local Definition ax := arr H x x.
Local Definition ay := arr H y y.
Local Definition b := unit_ H x.
Local Definition c := unit_ H y.
Local Definition prefix := ctx_of [star; star; H].
Local Definition move := transport_loop W A x y p.
Local Definition law := eqv ax (move c) b.
Definition transport_loop_context := extend (extend prefix H) (eqv H x y).
Local Definition centre :=
  coh_ cell prefix (eqv ax (transport_loop W A x x (refl_ cell H x) b) b) (ids 3).
Definition transport_loop_unit :=
  InductionEvery.J cell prefix H x law (ids 3) centre y p.
Theorem transport_loop_unit_ok : ok_tm K bare_kernel transport_loop_context transport_loop_unit law.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition first_context := extend (extend transport_loop_context ay) (eqv ax (move (v 5)) b).
Local Definition inversion_motive := eqv ay (v 5) c.

(* Elimination with the compatibility as an actual path argument. We
   first transport the source loop back, then compare the triangles. *)
Local Definition h := eqn W A x y p.
Local Definition a := eqn W A y x (pf (turn cell h)).
Local Definition inverse_move := transport_loop W A y x (pf a).
Local Definition cancellation :=
  let T := arr H (v 2) (v 3) in
  let p1 := eqn W A (v 2) (v 4) (v 6) in
  let p2 := eqn W A (v 3) (v 5) (v 7) in
  let e := carry W A (v 4) (v 5) (v 2) (v 3) (pf (turn cell p1)) (pf (turn cell p2))
    (carry W A (v 2) (v 3) (v 4) (v 5) (pf p1) (pf p2) (v 8)) in
  FibData.under cell
    [star; star; H; H; H; H; eq_ty p1; eq_ty p2; arr H (v 4) (v 5)]
    (arr H (v 4) (v 5)) (v 8) e [W; A; x; x; y; y; p; p; v 5].
Local Definition inverse_unit :=
  subst_tm transport_loop_unit (subs [W; A; y; x; pf a]).
Local Definition invert_congruence :=
  let H0 := ob 0 1 in
  let X := arr H0 (v 2) (v 3) in
  let Y := arr H0 (v 4) (v 5) in
  let m e := carry (v 0) (v 1) (v 4) (v 5) (v 2) (v 3) (v 6) (v 7) e in
  FibData.under cell
    [star; star; H0; H0; H0; H0; eqv H0 (v 4) (v 2); eqv H0 (v 5) (v 3); X; X; eqv X (v 8) (v 9)]
    Y (m (v 8)) (m (v 9)) [W; A; x; x; y; y; pf a; pf a; move (v 5); b; v 6].
Local Definition join W A x y f g i p q :=
  let T := arr (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; T; T; T; eqv T (v 4) (v 5); eqv T (v 5) (v 6)]
    T (v 4) (v 6) [W; A; x; y; f; g; i; p; q].
Definition transport_reflects_unit_context := first_context.
Definition transport_reflects_unit :=
  join W A y y (v 5) (inverse_move (move (v 5))) c cancellation
    (join W A y y (inverse_move (move (v 5))) (inverse_move b) c invert_congruence inverse_unit).
Theorem transport_reflects_unit_ok :
  ok_tm K bare_kernel transport_reflects_unit_context transport_reflects_unit inversion_motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions transport_loop_unit_ok.
Print Assumptions transport_reflects_unit_ok.
