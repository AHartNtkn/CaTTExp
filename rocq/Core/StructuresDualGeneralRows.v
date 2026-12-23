(* Not in the build (about 45 minutes): the generic images of
   Core/StructuresDualGeneral.v at every row of the survey of Core/StructuresDualSurvey.v.
   Run from rocq/: rocq compile -w none -Q . CaTTExp Core/StructuresDualGeneralRows.v *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.StructuresExamples Core.StructuresDualSurvey Core.StructuresDualGeneral.
Import ListNotations.
(* the nine rows of (nat) and (unit), and the lift cell at z *)
Example inv_rows_gen : map (fun p => svG 4 (fst p) (snd p)) Linv = repeat (true, true) 9. Proof. vm_compute. reflexivity. Qed.
Example lift_z_gen : svG 4 (lc true 1 2) (sig Enat) = (true, true). Proof. vm_compute. reflexivity. Qed.
(* of the 19 rows that need a move: 12 pass; (nat-β) at E3, Ep3 and EG, the lift cell at E3
   and (unit) at the type of the lift cell at s do not; (nat-β) at Q and the lift cell at EG
   are left out, they did not finish in 400 s each *)
Definition Lmv_run := firstn 8 Lmv ++ firstn 9 (skipn 9 Lmv).
Example move_rows_gen : map (fun p => snd (svG 4 (fst p) (snd p))) Lmv_run =
  [true; true; true; true; true; false; false; false; true; true; true; false; false; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
