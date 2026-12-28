(* The setting of Core/CanOverBase.v from one family E over S = B ⊔_A C.

   E_B is a base change of E along ι_B, U = j*E_B and E_C = ι_C*E is the pullback itself. The map
   U → E_C is the comparison over A. [ika_ok] gives every entry of the context of Core/CanOverBase.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover Core.UsualForms.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt Core.CanOverBase.
(* 0 E, 1 S, 2 p, 3 C, 4 ι_C, 5 A, 6 B, 7 j, 8 k, 9 ι_B, 10 j ; ι_B ≡ k ; ι_C, 11 E_B, 12 e_B, 13 p_B, 14 e_B ; p ≡ p_B ; ι_B, 15 U, 16 up, 17 dn, 18 up ; p_B ≡ dn ; j *)
Definition ibC := Row 0 5. Definition iEC := Uo 5 PS ibC. Definition gC k := gn 5 PS ibC k. Definition ibV := [iEC; v 3; gC 7; v 5; v 8].
Definition iV := Uo 5 PS ibV. Definition gV k := gn 5 PS ibV k.
Definition iup := mpv 15 11 16. Definition idn := mpv 15 5 17. Definition ieB := mpv 11 0 12. Definition ieC := mp iEC (v 0) (gC 6). Definition ipB := mpv 11 6 13. Definition ipC := mp iEC (v 3) (gC 7).
Definition ij := mpv 5 6 7. Definition ik := mpv 5 3 8. Definition imB := mpv 6 1 9. Definition imC := mpv 3 1 4. Definition ip := mpv 0 1 2.
Definition iaB : eq_ (K := name) := eqn (v 11) (v 1) (tm (cmp ieB ip)) (tm (cmp ipB imB)) (v 14). Definition iaC : eq_ (K := name) := eqn iEC (v 1) (tm (cmp ieC ip)) (tm (cmp ipC imC)) (gC 8).
Definition icU : eq_ (K := name) := eqn (v 15) (v 6) (tm (cmp iup ipB)) (tm (cmp idn ij)) (v 18). Definition icS : eq_ (K := name) := eqn (v 5) (v 1) (tm (cmp ij imB)) (tm (cmp ik imC)) (v 10).
Definition ICl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; star; ob 5 6; ob 5 3; ob 6 1; eq_ty icS; star; ob 11 0; ob 11 6; eq_ty iaB; star; ob 15 11; ob 15 5; eq_ty icU]. Definition IC := ctx_of ICl.
Definition iU := v 15.
Definition icE := path (assoc iup ieB ip) [pre_ iup iaB; turn (assoc iup ipB imB); post_ icU imB; assoc idn ij imB; pre_ idn icS; turn (assoc idn ik imC)].
Definition isE := [iU; tm (cmp iup ieB); tm (cmp idn ik); pf icE].
Definition itE := mp iU iEC (lft 5 PS ibC isE). Definition ia1 := UsualForms.lkd ibC isE 6 (v 0). Definition ia1' := UsualForms.lkd ibC isE 7 (v 3).
Definition ish := [iU; tm itE; tm idn; pf (turn ia1')]. Definition ih := mp iU iV (lft 5 PS ibV ish).
Definition iur := mp iV iEC (gV 6). Definition idr := mp iV (v 5) (gV 7). Definition icV : eq_ (K := name) := eqn iV (v 3) (tm (cmp iur ipC)) (tm (cmp idr ik)) (gV 8).
Definition ia2 := UsualForms.lkd ibV ish 6 iEC. Definition ia3 := UsualForms.lkd ibV ish 7 (v 5). Definition ilg := cmp ih iur.
Definition ilo := path (assoc ih iur ipC) [pre_ ih icV; turn (assoc ih idr ik); post_ (turn ia3) ik].
Definition iQ2 : Tm name := calc [(0, true, post_ ia2 ipC); (1, true, assoc ih iur ipC); (2, true, pre_ ih icV); (3, false, assoc ih idr ik); (4, false, post_ ia3 ik)]
  [(4, 5, post_ (turn ia3) ik, (fun g s => turn (g 4)), pstT ia3 ik); (1, 5, ilo, (fun g s => path (g 1) [g 2; turn (g 3); s 0]), rfl2 ilo); (0, 5, turn ia1', (fun g s => path (g 0) [g 1; g 2; turn (g 3); turn (g 4)]), UsualForms.lsd ibV ish)]
  (fun g s => g 0) (fun g s => path (s 2) [turn (s 1)]).
Definition ika := [iU; v 11; iEC; v 0; v 1; v 6; v 3; v 5; v 16; v 12; v 2; v 13; v 9; v 17; v 7; v 8; v 4; tm ieC; tm ipC; tm itE; tm ilg; v 14; gC 8; v 18; v 10; pf ia1; pf ia1'; pf ia2; pf ilo; UsualForms.lsd ibC isE; iQ2].
Definition icc := path ia1 [post_ ia2 ieC]. Definition itt := path (turn (assoc iup ipB imB)) [post_ icU imB; assoc idn ij imB; pre_ idn icS; turn (assoc idn ik imC); post_ (turn ilo) imC; assoc ilg ipC imC].
Definition igp := [iU; v 11; iEC; v 16; tm ilg]. Definition iL := push_ igp. Definition ikE := [v 0; v 12; tm ieC; pf icc]. Definition ikS := [v 1; tm (cmp ipB imB); tm (cmp ipC imC); pf itt].
Definition ican := mp iL (v 0) (recS igp ikE). Definition ipi := mp iL (v 1) (recS igp ikS).
Theorem IC_ok : ok_ctx name T IC. Proof. apply closed_sound. vmc. Qed.
Lemma iQ2_ok : ok_tm name T IC iQ2 (typ KA 30 ika). Proof. apply ctm_sound. vmc. Qed.
Theorem ika_ok : ok_sub name T IC (list_sub ika) KA. Proof. apply (args_known _ _ [30]); [vmc|exact (iQ2_ok, tt)]. Qed.
Print Assumptions ika_ok.
