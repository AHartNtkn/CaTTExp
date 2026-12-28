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
(* S over ℕ *)
Definition Sph := FillRows.Sph m_st m_rule.
Definition pS := FillRows.pS m_st m_rule.

(* S ↓ W, and Lifts(g) over S N p G H g *)
Definition Cx E S p W x := ext_head m_st true E S p W x.
Definition ccd := FillRows.ccd m_st.
Definition Elift := FillRows.Elift m_st.
(* Q *)
Definition QQ := FillRows.QQ m_st m_mm m_sh.
Definition pQ := FillRows.pQ m_st m_mm m_sh.
(* [Q, X], Core and Cube: Core is Core(Y) of Core/CoreCan.v *)
Definition QX := FillRows.QX m_st m_mm m_sh.
Definition Qf := FillRows.Qf m_st m_mm m_sh.
Local Abbreviation all f := (f m_st m_rule m_mm m_sh (@product Empty_set) (@cone_list Empty_set)).
Definition Core := all (@FillRows.Core K).
Definition Coref := all (@FillRows.Coref K).
Definition Cube := all (@FillRows.Cube K).
Definition Cubef := all (@FillRows.Cubef K).
