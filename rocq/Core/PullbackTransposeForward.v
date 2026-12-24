(* Transpose a map over the old base into the ordinary pullback. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Cells Core.Desc Core.Equations
  Core.PullLifts Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation f := (v 6).
Local Abbreviation w := (v 7).
Local Abbreviation a := (v 8).
Local Definition P := pull st A S0 p R u.
Local Definition span := [A; S0; p; R; u].
Local Definition cone := [W; f; w; a].

Definition pullback_transpose_context : Ctx K := PullLifts.PS.
Definition transpose_map := pair_ st A S0 p R u W f w a.
Local Definition left_triangle := lk 5 PullLifts.PS span cone 6 A.
Local Definition right_triangle := lk 5 PullLifts.PS span cone 7 R.
Definition transpose_map_left := pf left_triangle.
Definition transpose_map_over := pf right_triangle.
Theorem pullback_transpose_ok :
  (ok_tm K bare_kernel pullback_transpose_context transpose_map (hom W P) *
   ok_tm K bare_kernel pullback_transpose_context transpose_map_left
      (eqv (hom W A) f (comp W P transpose_map A (p_up st A S0 p R u))) *
   ok_tm K bare_kernel pullback_transpose_context transpose_map_over
      (eqv (hom W R) w (comp W P transpose_map R (p_down st A S0 p R u))))%type.
Proof. repeat split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions pullback_transpose_ok.
