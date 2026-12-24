(* Associativity of restricting a section with its family triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation restrict := SectionEvaluationPrecompose.pre_triangle.

Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition Z := v 2.
Local Definition M := v 3.
Local Definition R := v 4.
Local Definition f := mp X Y (v 5).
Local Definition g := mp Y Z (v 6).
Local Definition e := mp Z M (v 7).
Local Definition m := mp M R (v 8).
Local Definition pX := mp X R (v 9).
Local Definition pY := mp Y R (v 10).
Local Definition pZ := mp Z R (v 11).
Local Definition gamma := eqn X R (tm pX) (tm (cmp f pY)) (v 12).
Local Definition delta := eqn Y R (tm pY) (tm (cmp g pZ)) (v 13).
Local Definition triangle := eqn Z R (tm (cmp e m)) (tm pZ) (v 14).
Local Definition composed := path cell gamma [pre_ cell f delta; turn cell (assoc cell f g pZ)].
Local Definition direct := restrict (cmp f g) m e triangle composed.
Local Definition successive := restrict f m (cmp g e) (restrict g m e triangle delta) gamma.
Local Definition comparison := assoc cell f g e.

Definition section_precomposition_associativity_context :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 0 4;
    ob 1 4; ob 2 4; eq_ty gamma; eq_ty delta; eq_ty triangle].
Definition section_precomposition_associativity_type :=
  eqv (eq_ty direct) (pf direct) (pf (thn cell (post_ cell comparison m) successive)).
Definition section_precomposition_associativity :=
  coh_ cell section_precomposition_associativity_context section_precomposition_associativity_type (ids 15).
Theorem section_precomposition_associativity_ok :
  ok_tm K bare_kernel section_precomposition_associativity_context section_precomposition_associativity
    section_precomposition_associativity_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_precomposition_associativity_ok.
