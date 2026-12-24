(* Compare taking the arrow of a path with changing its endpoints. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.CocartesianForm
  Core.PointMorphisms Core.GroupoidFibrations Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation W := (v 0).
Local Abbreviation X := (v 1).
Local Abbreviation H := (ob 0 1).
Local Abbreviation source_left := (v 2).
Local Abbreviation source_right := (v 3).
Local Abbreviation target_left := (v 5).
Local Abbreviation target_right := (v 7).
Local Abbreviation c := (v 4).
Local Abbreviation a := (v 6).
Local Abbreviation b := (v 8).
Local Abbreviation source_type := (arr H source_left source_right).
Local Abbreviation target_type := (arr H target_left target_right).
Local Definition original := arrow_of cell H source_left source_right c.
Local Definition changed :=
  arrow_of cell H target_left target_right
    (cv W X source_left source_right c target_left a target_right b).
Local Definition carry_arrow :=
  carry W X target_left target_right source_left source_right
    (sym_ cell W X source_left target_left a) (sym_ cell W X source_right target_right b) (v 9).

Definition arrow_of_carried_path_context :=
  ctx_of (Dv ++ [source_type; eqv source_type original (v 9)]).
Definition arrow_of_carried_path_type := eqv target_type carry_arrow changed.
Definition arrow_of_carried_path :=
  coh_ cell arrow_of_carried_path_context arrow_of_carried_path_type (ids 11).

Theorem arrow_of_carried_path_ok :
  ok_tm K bare_kernel arrow_of_carried_path_context arrow_of_carried_path arrow_of_carried_path_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions arrow_of_carried_path_ok.
