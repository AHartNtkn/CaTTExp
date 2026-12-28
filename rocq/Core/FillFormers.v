(* The formers of (fill) (spec/kernel-summary.md §8) at the heads of the kernel's table with no
   definitions, checked there: ℕ, the spheres S, Lifts(g), the cubes Q, [Q, X], Cube(X) and Cube(f). The terms are
   those of Core/FillRows.v, which states them for any heads; every head in them is a row of the table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Kernel Core.MultimapStructuresExamples Core.CoreCan Core.FibData Core.EquationCells.
From CaTTExp Require Core.FillRows.
Import ListNotations.
Local Abbreviation K := mhead.
Local Notation v := (@var K).
Definition G0 := empty (K := K).
(* ℕ *)
Definition NN := FillRows.NN m_st.
Definition zero := FillRows.zero m_st.
Definition suc := FillRows.suc m_st.
Example nat_ok : (checks G0 NN star, checks G0 zero (hom Top NN), checks G0 suc (hom NN NN)) = (true,true,true).
Proof. vm_compute. reflexivity. Qed.
(* S over ℕ *)
Definition Sph := FillRows.Sph m_st m_rule.
Definition pS := FillRows.pS m_st m_rule.
Example sph_ok : (checks G0 Sph star, checks G0 pS (hom Sph NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(* S ↓ W, and Lifts(g) over S N p G H g *)
Definition Cx E S p W x := ext_head m_st true E S p W x.
Definition ccd := FillRows.ccd m_st.
Definition Elift := FillRows.Elift m_st.
Example lifts_ok : checks (Brep.take 6 Elift) (hl s_form 6 6 Elift (ids 6)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example lifts_lift : checks Elift (hl s_lift 6 6 Elift (ids 11)) (hom (v 6) (hl s_form 6 6 Elift (ids 6))) = true.
Proof. vm_compute. reflexivity. Qed.
(* Q *)
Definition QQ := FillRows.QQ m_st m_mm m_sh.
Definition pQ := FillRows.pQ m_st m_mm m_sh.
Example q_ok : (checks G0 QQ star, checks G0 pQ (hom QQ NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* [Q, X], Core and Cube: Core is Core(Y) of Core/CoreCan.v *)
Definition QX := FillRows.QX m_st m_mm m_sh.
Definition Qf := FillRows.Qf m_st m_mm m_sh.
Example Q_ok : (checks GX (QX (v 0)) star, checks (ctx_of [star; star; ob 0 1]) (Qf (v 0) (v 1) (v 2)) (hom (QX (v 0)) (QX (v 1)))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Local Abbreviation all f := (f m_st m_rule m_mm m_sh (@product Empty_set) (@cone_list Empty_set)).
Example core_is : all (@FillRows.Ecore K) = Ecore2.
Proof. vm_compute. reflexivity. Qed.
Definition Core := all (@FillRows.Core K).
Definition Coref := all (@FillRows.Coref K).
Example Coref_ok : checks (ctx_of [star; star; ob 0 1]) (Coref (v 0) (v 1) (v 2)) (hom (Core (v 0)) (Core (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Cube := all (@FillRows.Cube K).
Definition Cubef := all (@FillRows.Cubef K).
Example Cubef_ok : checks (ctx_of [star; star; ob 0 1]) (Cubef (v 0) (v 1) (v 2)) (hom (Cube (v 0)) (Cube (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
