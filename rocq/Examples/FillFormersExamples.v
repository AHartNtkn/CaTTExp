(* Examples of Core/FillFormers.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Kernel Core.MultimapStructuresExamples Core.CoreCan Core.FibData Core.EquationCells.
From CaTTExp Require Core.FillRows.
Import ListNotations.
From CaTTExp Require Import Core.FillFormers.
Local Abbreviation K := mhead.
Local Notation v := (@var K).
Local Abbreviation all f := (f m_st m_rule m_mm m_sh (@product Empty_set) (@cone_list Empty_set)).

Example nat_ok : (checks G0 NN star, checks G0 zero (hom Top NN), checks G0 suc (hom NN NN)) = (true,true,true).
Proof. vm_compute. reflexivity. Qed.
Example sph_ok : (checks G0 Sph star, checks G0 pS (hom Sph NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example lifts_ok : checks (Brep.take 6 Elift) (hl s_form 6 6 Elift (ids 6)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example lifts_lift : checks Elift (hl s_lift 6 6 Elift (ids 11)) (hom (v 6) (hl s_form 6 6 Elift (ids 6))) = true.
Proof. vm_compute. reflexivity. Qed.
Example q_ok : (checks G0 QQ star, checks G0 pQ (hom QQ NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example Q_ok : (checks GX (QX (v 0)) star, checks (ctx_of [star; star; ob 0 1]) (Qf (v 0) (v 1) (v 2)) (hom (QX (v 0)) (QX (v 1)))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example core_is : all (@FillRows.Ecore K) = Ecore2.
Proof. vm_compute. reflexivity. Qed.
Example Coref_ok : checks (ctx_of [star; star; ob 0 1]) (Coref (v 0) (v 1) (v 2)) (hom (Core (v 0)) (Core (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
Example Cubef_ok : checks (ctx_of [star; star; ob 0 1]) (Cubef (v 0) (v 1) (v 2)) (hom (Cube (v 0)) (Cube (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
