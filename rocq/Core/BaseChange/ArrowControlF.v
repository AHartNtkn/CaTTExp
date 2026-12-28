(* Uniqueness with control: the cell between two arrows with the same components can be chosen with a given image in X (ArrowControlU.v). *)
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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ Core.BaseChange.LaterInduction.
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* 0-10 AL, 11 λ, 12 13 its components as ladders, 14 : κ is what they give *)
Definition CAl := ALl ++ [arr (hom (v 5) jP) (v 6) (v 7); lty (Uof (v 11) (v 0)); lty (Dof (v 11) (v 0)); eqv (Tat 10) (ltr AK (Rga (v 11) (v 12) (v 13)) (A0f (v 6)) (A0f (v 7))) (v 10)].
Definition CA := ctx_of CAl.
Lemma CA_ok : ok_ctx name T CA. Proof. apply closed_sound. vmc. Qed.
(* λ ▹ g as it is, from the ladder form *)
Definition Du1 : list (Ty name) := [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3); star; ob 1 5; Bc (v 5) (v 6); eqv (Bc (v 5) (v 6)) (ldg (v 5) (v 6) (v 4)) (v 7)].
Definition strip D g l x u := under Du1 (Bc (v 5) (v 6)) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) [v 5; jP; v 6; v 7; l; D; g; x; u].
Definition Ug u := let G := mp (v 1) (v 5) (v 6) in lde (v 0) (v 5) (ai (wh (aw (v 0) (v 1) (v 2) (v 3) (v 4)) G)) (v 7) (turn (grf (cmp (mp (v 0) (v 1) (v 2)) G))) (turn (grf (cmp (mp (v 0) (v 1) (v 3)) G))) u.
Definition Cg_ u := let G := mp (v 1) (v 5) (v 6) in lce (wh (aw (v 0) (v 1) (v 2) (v 3) (v 4)) G) (aw (v 0) (v 5) (tm (cmp (mp (v 0) (v 1) (v 2)) G)) (tm (cmp (mp (v 0) (v 1) (v 3)) G)) (v 7)) u.
Definition strip2 D g l x u := let G := mp (v 1) (v 5) (v 6) in let s := under Du1 (Bc (v 5) (v 6)) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (Row 0 9) in
  under Du1 (lty (Ug (v 8))) (v 8) (ltr (Ug (v 8)) (Cg_ s) (trf (cmp (mp (v 0) (v 1) (v 2)) G)) (trf (cmp (mp (v 0) (v 1) (v 3)) G))) [v 5; jP; v 6; v 7; l; D; g; x; u].
Definition su := strip (v 0) (tm jup) (v 11) (v 8) (v 12). Definition sd := strip (v 3) (tm jdn) (v 11) (v 9) (v 13).
Definition su2 := strip2 (v 0) (tm jup) (v 11) (v 8) (v 12). Definition sd2 := strip2 (v 3) (tm jdn) (v 11) (v 9) (v 13).
Definition U3 := Uof (v 11) (v 12). Definition D3_ := Dof (v 11) (v 13).
Lemma su_ok : ok_tm name T CA su (TLu (v 11)) * ok_tm name T CA sd (TLd (v 11)) * ok_tm name T CA su2 (lsw U3 (cup (v 11) su) (trf (cmp la_ jup)) (trf (cmp lb_ jup))) * ok_tm name T CA sd2 (lsw D3_ (cdn (v 11) sd) (trf (cmp la_ jdn)) (trf (cmp lb_ jdn))).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition e3_ := trf (cmp la_ jdn).
Definition c1g : trip := r10 D3_ [cdn (v 11) sd] di (trf (cmp la_ jdn), trf (cmp lb_ jdn), sd2).
Definition c2g : trip := r10 U3 [cup (v 11) su] dp (trf (cmp la_ jup), trf (cmp lb_ jup), su2).
Definition oDg := lpo (cdn (v 11) sd) di. Definition oUg := lpo (cup (v 11) su) dp. Definition eDg := lpo D3_ di. Definition eUg := lpo U3 dp.
Lemma c12g_ok : tok CA eDg (lp oDg []) c1g * tok CA eUg (lp oUg []) c2g. Proof. split; repeat split; apply ctm_sound; vmc. Qed.
Definition cvg' (q0_ q1_ : trip) := stp [(0, oDg); (0, l1_); (2, l2_); (3, l3_); (4, oUg)]
  [mk 0 1 eDg (fun g s => lp (g 0) []) q0_; mk 4 5 eUg (fun g s => lp (g 4) []) q1_]
  (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4]) (fun g s => lp (tn (s 0)) [g 1; g 2; g 3; s 1]).
Lemma cvg'_ok q0_ q1_ : tok CA eDg (lp oDg []) q0_ -> tok CA eUg (lp oUg []) q1_ -> tok CA (AR (v 11) su sd) (Rga (v 11) (v 12) (v 13)) (cvg' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold cvg'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition cvg := cvg' c1g c2g.
Lemma cvg_ok : tok CA (AR (v 11) su sd) (Rga (v 11) (v 12) (v 13)) cvg. Proof. exact (cvg'_ok _ _ (fst c12g_ok) (snd c12g_ok)). Qed.
