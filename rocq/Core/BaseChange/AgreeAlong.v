(* Agreement over S of the components of a map into the base change, along a map before it. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
(* f ◃ assoc g h k *)
Definition pnp (f g h k : map_ (K := name)) : Tm name := let L := pre_ f8 (assoc g8 h8_ k8) in let R := path (turn (assoc f8 (cmp g8 h8_) k8)) [turn (post_ (assoc f8 g8 h8_) k8); assoc (cmp f8 g8) h8_ k8; assoc f8 g8 (cmp h8_ k8)] in
  under Q8 (eq_ty L) (pf L) (pf R) (q8a f g h k).
(* A map L : V → P with components FE, FY and cell C, read along g : W → V where its components are those of a.
   0-4 E S p X i; 5 W, 6 V, 7 g, 8 a, 9 FE, 10 FY, 11 C, 12 L, 13 14 the components of L, 15 its cell, 16 17 g ; FE ≡ a ; up and g ; FY ≡ a ; down, 18 the cell C along g *)
Definition dg := mpv 5 6 7. Definition da := mp (v 5) jP (v 8). Definition dFE := mpv 6 0 9. Definition dFY := mpv 6 3 10. Definition dL := mp (v 6) jP (v 12).
Definition dp := mpv 0 1 2. Definition di := mpv 3 1 4.
Definition dC : eq_ (K := name) := eqn (v 6) (v 1) (tm (cmp dFE dp)) (tm (cmp dFY di)) (v 11).
Definition dU : eq_ (K := name) := eqn (v 6) (v 0) (v 9) (tm (cmp dL jup)) (v 13). Definition dD : eq_ (K := name) := eqn (v 6) (v 3) (v 10) (tm (cmp dL jdn)) (v 14).
Definition dlE : eq_ (K := name) := eqn (v 5) (v 0) (tm (cmp dg dFE)) (tm (cmp da jup)) (v 16). Definition dlX : eq_ (K := name) := eqn (v 5) (v 3) (tm (cmp dg dFY)) (tm (cmp da jdn)) (v 17).
Definition dCR := path (post_ dU dp) [assoc dL jup dp; pre_ dL jcl; turn (assoc dL jdn di); turn (post_ dD di)].
Definition dCg := path (turn (assoc dg dFE dp)) [post_ dlE dp; mce da; turn (post_ dlX di); assoc dg dFY di].
Definition dgL := cmp dg dL.
Definition deu := path (assoc dg dL jup) [turn (pre_ dg dU); dlE]. Definition ded := path (assoc dg dL jdn) [turn (pre_ dg dD); dlX].
Definition DAl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; star; ob 5 6; hom (v 5) jP; ob 6 0; ob 6 3; eq_ty dC; hom (v 6) jP; eq_ty dU; eq_ty dD; eqt_ dC dCR; eq_ty dlE; eq_ty dlX; eqt_ (pre_ dg dC) dCg].
Definition DA := ctx_of DAl.
Definition dgoalL := mce dgL. Definition dgoalR := path (post_ deu dp) [assoc da jup dp; pre_ da jcl; turn (assoc da jdn di); turn (post_ ded di)].
(* g ◃ C ≡ … solved for (l ▹ i) *)
Definition solX := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in 
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); ob 0 1; eqv (ob 0 1) (v 9) (v 7); ob 0 1; eqv (ob 0 1) (v 9) (v 11);
     eqv (ob 0 1) (v 3) (v 11); let R := path (turn (e 2 3 4)) [e 2 5 6; e 5 7 8; turn (e 9 7 10); e 9 11 12] in eqv (eqv (ob 0 1) (v 3) (v 11)) (v 13) (pf R)] in
  under D (eqv (ob 0 1) (v 9) (v 7)) (v 10) (pf (path (e 9 11 12) [turn (e 3 11 13); turn (e 2 3 4); e 2 5 6; e 5 7 8])).
Definition dsX := let A := assoc dg dFE dp in let B := assoc dg dFY di in solX [v 5; v 1; lhs A; rhs A; pf A; rhs (post_ dlE dp); pf (post_ dlE dp); rhs (mce da); pf (mce da); lhs B; pf (post_ dlX di); rhs B; pf B; pf (pre_ dg dC); v 18].
Definition agr : Tm name := calc [(0, true, assoc dgL jup dp); (1, true, pre_ dgL jcl); (2, false, assoc dgL jdn di); (0, true, post_ (assoc dg dL jup) dp); (4, false, post_ (pre_ dg dU) dp); (5, true, post_ dlE dp); (6, true, assoc da jup dp); (7, true, pre_ da jcl); (8, false, assoc da jdn di);
   (3, true, post_ (assoc dg dL jdn) di); (10, false, post_ (pre_ dg dD) di); (5, true, assoc dg dFE dp); (11, true, assoc dg dFY di); (4, true, assoc dg (cmp dL jup) dp); (1, true, assoc dg dL (cmp jup dp)); (2, true, assoc dg dL (cmp jdn di)); (10, true, assoc dg (cmp dL jdn) di)]
  [(12, 14, pre_ dg (post_ dU dp), (fun g s => path (turn (g 11)) [g 4; g 13]), prepo dg dU dp);
   (14, 15, pre_ dg (assoc dL jup dp), (fun g s => path (turn (g 13)) [turn (g 3); g 0; g 14]), pnp dg dL jup dp);
   (15, 16, pre_ dg (pre_ dL jcl), (fun g s => path (turn (g 14)) [g 1; g 15]), prpr false dg dL jcl);
   (17, 16, pre_ dg (assoc dL jdn di), (fun g s => path (turn (g 16)) [turn (g 9); g 2; g 15]), pnp dg dL jdn di);
   (13, 17, pre_ dg (post_ dD di), (fun g s => path (turn (g 12)) [g 10; g 16]), prepo dg dD di);
   (16, 17, pre_ dg (turn (assoc dL jdn di)), (fun g s => turn (s 3)), preT dg (assoc dL jdn di));
   (17, 13, pre_ dg (turn (post_ dD di)), (fun g s => turn (s 4)), preT dg (post_ dD di));
   (12, 13, pre_ dg dCR, (fun g s => path (s 0) [s 1; s 2; s 5; s 6]), preN dg [post_ dU dp; assoc dL jup dp; pre_ dL jcl; turn (assoc dL jdn di); turn (post_ dD di)]);
   (12, 13, pre_ dg dC, (fun g s => s 7), pr2 dg dC dCR (v 15));
   (6, 9, mce da, (fun g s => path (g 6) [g 7; turn (g 8)]), refl_ n_cell (eq_ty (mce da)) (pf (mce da)));
   (11, 9, post_ dlX di, (fun g s => path (g 12) [turn (s 8); turn (g 11); g 5; s 9]), dsX);
   (4, 5, post_ (turn (pre_ dg dU)) dp, (fun g s => turn (g 4)), pstT (pre_ dg dU) dp);
   (10, 11, post_ (turn (pre_ dg dD)) di, (fun g s => turn (g 10)), pstT (pre_ dg dD) di);
   (0, 6, post_ deu dp, (fun g s => path (g 3) [s 11; g 5]), postN [assoc dg dL jup; turn (pre_ dg dU); dlE] dp);
   (3, 9, post_ ded di, (fun g s => path (g 9) [s 12; s 10]), postN [assoc dg dL jdn; turn (pre_ dg dD); dlX] di)]
  (fun g s => path (g 0) [g 1; turn (g 2)]) (fun g s => path (s 13) [g 6; g 7; turn (g 8); turn (s 14)]).
Lemma DA_ok : ok_ctx name T DA. Proof. apply closed_sound. vmc. Qed.
Eval vm_compute in (ctm DA dsX (eqt_ (post_ dlX di) (path (assoc dg dFY di) [turn (pre_ dg dC); turn (assoc dg dFE dp); post_ dlE dp; mce da]))).
Lemma agr_ok : ok_tm name T DA agr (eqt_ dgoalL dgoalR). Proof. apply ctm_sound. vmc. Qed.
