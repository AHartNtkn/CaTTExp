(* Right whiskering commutes with changing the endpoints of a directed arrow. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.GroupoidFibrations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition W := v 0.
Local Definition A := v 1.
Local Definition B := v 2.
Local Definition H := hom W A.
Local Definition H' := hom W B.
Local Definition s := v 3.
Local Definition t := v 4.
Local Definition a := v 5.
Local Definition b := v 6.
Local Definition p := eqn W A s a (v 7).
Local Definition q := eqn W A t b (v 8).
Local Definition e := v 9.
Local Definition f := mp A B (v 10).
Local Definition p' := post_ cell p f.
Local Definition q' := post_ cell q f.
Definition arrow_transport_postcomposition_context :=
  ctx_of [star; star; star; H; H; H; H; eq_ty p; eq_ty q; arr H a b; hom A B].
Local Definition source := carry W A s t a b (pf p) (pf q) e.
Local Definition lhs' := whisker W A s t source B (tm f).
Local Definition rhs' := carry W B (lhs p') (lhs q') (rhs p') (rhs q')
  (pf p') (pf q') (whisker W A a b e B (tm f)).
Local Definition target := arr H' (lhs p') (lhs q').
Definition arrow_transport_postcomposition :=
  coh_ cell arrow_transport_postcomposition_context (eqv target lhs' rhs') (ids 11).
Theorem arrow_transport_postcomposition_ok :
  ok_tm K bare_kernel arrow_transport_postcomposition_context
    arrow_transport_postcomposition (eqv target lhs' rhs').
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions arrow_transport_postcomposition_ok.
