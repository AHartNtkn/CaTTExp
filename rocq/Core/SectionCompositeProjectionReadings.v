(* Read the triangle of a composite in the form used by comparing
   restrictions. These identities keep the chosen paths as parameters. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition H : Ty K := ob 0 1.
Local Definition e i j k := eqn (v 0) (v 1) (v i) (v j) (v k).

Module Triple.
Local Definition a := e 2 3 8.
Local Definition b := e 3 4 9.
Local Definition c := e 4 5 10.
Local Definition d := e 5 6 11.
Local Definition f := e 6 7 12.
Local Definition g := e 7 13 14.
Local Definition after := path cell c [d; f].
Local Definition combined :=
  turn cell (path cell a [b; turn cell (turn cell after)]).
Definition context : Ctx K :=
  ctx_of [star; star; H; H; H; H; H; H; eq_ty a; eq_ty b; eq_ty c; eq_ty d; eq_ty f; H; eq_ty g].
Local Definition before := thn cell (turn cell combined) g.
Local Definition expanded := path cell a [b; c; d; f; g].
Definition type := eqv (eq_ty before) (pf expanded) (pf before).
Definition proof := coh_ cell context type (ids 15).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Definition reassociate_type := eqv (eq_ty before) (pf (thn cell (path cell a [b; c; d; f]) g)) (pf expanded).
Definition reassociate := coh_ cell context reassociate_type (ids 15).
Theorem reassociate_ok : ok_tm K bare_kernel context reassociate reassociate_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Triple.

Module Double.
Local Definition a := e 2 3 7.
Local Definition b := e 3 4 8.
Local Definition c := e 4 5 9.
Local Definition next := e 5 6 10.
Local Definition front := path cell a [b; c].
Local Definition first := thn cell front (thn cell (Equations.same cell (mp (v 0) (v 1) (v 5))) next).
Local Definition second := thn cell (turn cell (turn cell front)) next.
Definition context : Ctx K :=
  ctx_of [star; star; H; H; H; H; H; eq_ty a; eq_ty b; eq_ty c; eq_ty next].
Definition type := eqv (eq_ty first) (pf first) (pf second).
Definition proof := coh_ cell context type (ids 11).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Double.
Print Assumptions Triple.proof_ok.
Print Assumptions Double.proof_ok.
Print Assumptions Triple.reassociate_ok.
