(* Whiskering a triangle by a map identified with an identity. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition W := v 0.
Local Definition P := v 1.
Local Definition L := mp W W (v 2).
Local Definition identity := eqn W W (tm L) (tm (id_ W)) (v 3).
Definition action_unit_return (l : eq_ (K := K)) (f : map_ (K := K)) :=
  turn cell (thn cell (post_ cell l f) (one_l cell f)).

Module Composite.
Local Definition M := v 4.
Local Definition e := mp W M (v 5).
Local Definition m := mp M P (v 6).
Local Definition source := thn cell (post_ cell (action_unit_return identity e) m)
  (assoc cell L e m).
Local Definition target := action_unit_return identity (cmp e m).
Definition context :=
  ctx_of [star; star; ob 0 0; eq_ty identity; star; ob 0 4; ob 4 1].
Definition goal := eqv (eq_ty source) (pf source) (pf target).
Definition proof := coh_ cell context goal (ids 7).
Theorem proof_ok : ok_tm K bare_kernel context proof goal.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Composite.

Module Path.
Local Definition f := mp W P (v 4).
Local Definition g := mp W P (v 5).
Local Definition b := eqn W P (tm f) (tm g) (v 6).
Local Definition a := action_unit_return identity f.
Local Definition c := action_unit_return identity g.
Local Definition moved := cv W P (tm f) (tm g) (pf b) (rhs a) (pf a) (rhs c) (pf c).
Local Definition projected := BU W W (tm L) P (tm f) (tm g) (pf b).
Definition context :=
  ctx_of [star; star; ob 0 0; eq_ty identity; ob 0 1; ob 0 1; eq_ty b].
Definition goal := eqv (eqv (hom W P) (rhs a) (rhs c)) projected moved.
Definition proof := coh_ cell context goal (ids 7).
Theorem proof_ok : ok_tm K bare_kernel context proof goal.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Path.
Print Assumptions Composite.proof_ok.
Print Assumptions Path.proof_ok.
