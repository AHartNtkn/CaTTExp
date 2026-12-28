(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA.
Ltac two := match goal with ha : ?a < 2 |- _ => destruct a as [|[|?]]; [| |exfalso; lia] end.
(* (x · y) ▹ h *)
Definition Drh : list (Ty name) := Dth ++ [star; ob 1 17].
Definition rth (x y : led) (h : map_ (K := name)) := let H := mpv 1 17 18 in lrel Drh [] [] [] (lpo (lthn (gl2 0) (gl2 1)) H) (lthn (lpo (gl2 0) H) (lpo (gl2 1) H)) (st x ++ mid [(0, x)] 0 ++ mid [(0, y)] 0 ++ [cod_ h; tm h]).
Definition Cu a := lpo (cu a) dp. Definition Cw a := lpo (cw a) di. Definition LEp a := lpo (LE a) dp. Definition LXi a := lpo (LX a) di.
Definition zE a := lthn (LE a) (tn (cu a)). Definition zY a := lthn (LX a) (tn (cw a)). Definition zEp a := lpo (zE a) dp. Definition zYi a := lpo (zY a) di.
Definition l1 a := las (ua a) jdn di. Definition l2 a := liv (ua a) (turn jcl). Definition l3 a := tn (las (ua a) jup dp).
Lemma p_nN a (ha : a < 2) : tok U2 (nN a) (nN a) (lrf (nN a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_Cu a (ha : a < 2) : tok U2 (Cu a) (tn (tn (Cu a))) (r11 (Cu a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_zk a (ha : a < 2) : tok U2 (zk a) (tn (tn (zk a))) (r11 (zk a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tCw a (ha : a < 2) : tok U2 (tn (Cw a)) (tn (Cw a)) (lrf (tn (Cw a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tAK a (ha : a < 2) : tok U2 (tn AK) (tn AK) (lrf (tn AK)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_cu a (ha : a < 2) : tok U2 (lpo (tn (cu a)) dp) (tn (Cu a)) (r10t (cu a) dp). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_cw a (ha : a < 2) : tok U2 (lpo (tn (cw a)) di) (tn (Cw a)) (r10t (cw a) di). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_zEp a (ha : a < 2) : tok U2 (zEp a) (lthn (LEp a) (lpo (tn (cu a)) dp)) (rth (LE a) (tn (cu a)) dp). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_zYi a (ha : a < 2) : tok U2 (zYi a) (lthn (LXi a) (lpo (tn (cw a)) di)) (rth (LX a) (tn (cw a)) di). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_LXi a (ha : a < 2) : tok U2 (LXi a) (tn (tn (LXi a))) (r11 (LXi a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tzYi a (ha : a < 2) : tok U2 (tn (zYi a)) (tn (zYi a)) (lrf (tn (zYi a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_LE a (ha : a < 2) : tok U2 (LE a) (tn (tn (LE a))) (r11 (LE a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_LX a (ha : a < 2) : tok U2 (LX a) (tn (tn (LX a))) (r11 (LX a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_zE a (ha : a < 2) : tok U2 (zE a) (zE a) (lrf (zE a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tzE a (ha : a < 2) : tok U2 (tn (zE a)) (tn (zE a)) (lrf (tn (zE a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_zY a (ha : a < 2) : tok U2 (zY a) (zY a) (lrf (zY a)). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tzY a (ha : a < 2) : tok U2 (tn (zY a)) (tn (zY a)) (lrf (tn (zY a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Definition a1' (a : nat) (q0_ q1_ : trip) := stp [(0, tn (Cw a)); (1, l1 a); (2, l2 a); (3, l3 a); (4, Cu a)]
  [mk 1 4 (nN a) (fun g s => lp (g 1) [g 2; g 3]) q0_; mk 0 5 (AK) (fun g s => lp (g 0) [g 1; g 2; g 3; g 4]) q1_]
  (fun g s => s 1) (fun g s => lp (g 0) [s 0; g 4]).
Lemma a1'_ok a (ha : a < 2) q0_ q1_ : tok U2 (nN a) (lp ((l1 a)) [(l2 a); (l3 a)]) q0_ -> tok U2 (AK) (lp ((tn (Cw a))) [(l1 a); (l2 a); (l3 a); (Cu a)]) q1_ -> tok U2 (AK) (lp (tn (Cw a)) [nN a; Cu a]) (a1' a q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold a1'. two; (apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]). Qed.
Definition a1 a := a1' a (lrf (nN a)) (uK a).
Lemma a1_ok a (ha : a < 2) : tok U2 (AK) (lp (tn (Cw a)) [nN a; Cu a]) (a1 a). Proof. exact (a1'_ok a ha _ _ (p_nN a ha) (uK_ok a ha)). Qed.
Definition a2' (a : nat) (q0_ q1_ : trip) := stp [(0, tn (Cw a)); (1, nN a); (2, Cu a)]
  [mk 1 2 (zk a) (fun g s => g 1) q0_; mk 0 3 (AK) (fun g s => lp (g 0) [g 1; g 2]) q1_]
  (fun g s => s 1) (fun g s => lp (g 0) [s 0; g 2]).
Lemma a2'_ok a (ha : a < 2) q0_ q1_ : tok U2 (zk a) ((nN a)) q0_ -> tok U2 (AK) (lp ((tn (Cw a))) [(nN a); (Cu a)]) q1_ -> tok U2 (AK) (lp (tn (Cw a)) [zk a; Cu a]) (a2' a q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold a2'. two; (apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]). Qed.
Definition a2 a := a2' a (kNt a) (a1 a).
Lemma a2_ok a (ha : a < 2) : tok U2 (AK) (lp (tn (Cw a)) [zk a; Cu a]) (a2 a). Proof. exact (a2'_ok a ha _ _ (kNt_ok a ha) (a1_ok a ha)). Qed.
Definition a3' (a : nat) (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, tn (Cu a)); (1, tn (zk a)); (2, Cw a)]
  [mk 1 0 (Cu a) (fun g s => tn (g 0)) q0_; mk 2 1 (zk a) (fun g s => tn (g 1)) q1_; mk 3 2 (tn (Cw a)) (fun g s => tn (g 2)) q2_; mk 3 0 (AK) (fun g s => lp (s 2) [s 1; s 0]) q3_; mk 0 3 (tn AK) (fun g s => tn (s 3)) q4_]
  (fun g s => s 4) (fun g s => lp (g 0) [g 1; g 2]).
Lemma a3'_ok a (ha : a < 2) q0_ q1_ q2_ q3_ q4_ : tok U2 (Cu a) (tn ((tn (Cu a)))) q0_ -> tok U2 (zk a) (tn ((tn (zk a)))) q1_ -> tok U2 (tn (Cw a)) (tn ((Cw a))) q2_ -> tok U2 (AK) (lp ((tn (Cw a))) [(zk a); (Cu a)]) q3_ -> tok U2 (tn AK) (tn ((AK))) q4_ -> tok U2 (tn AK) (lp (tn (Cu a)) [tn (zk a); Cw a]) (a3' a q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_ h4_. unfold a3'. two; (apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, (h4_, tt)))))|vmr|vmr|vmr]). Qed.
Definition a3 a := a3' a (r11 (Cu a)) (r11 (zk a)) (lrf (tn (Cw a))) (a2 a) (lrf (tn AK)).
Lemma a3_ok a (ha : a < 2) : tok U2 (tn AK) (lp (tn (Cu a)) [tn (zk a); Cw a]) (a3 a). Proof. exact (a3'_ok a ha _ _ _ _ _ (p_Cu a ha) (p_zk a ha) (p_tCw a ha) (a2_ok a ha) (p_tAK a ha)). Qed.
Definition b1' (a : nat) (q0_ q1_ : trip) := stp [(0, LEp a); (1, tn (Cu a))]
  [mk 1 2 (lpo (tn (cu a)) dp) (fun g s => g 1) q0_; mk 0 2 (zEp a) (fun g s => lthn (g 0) (s 0)) q1_]
  (fun g s => s 1) (fun g s => lthn (g 0) (g 1)).
Lemma b1'_ok a (ha : a < 2) q0_ q1_ : tok U2 (lpo (tn (cu a)) dp) ((tn (Cu a))) q0_ -> tok U2 (zEp a) (lthn ((LEp a)) ((lpo (tn (cu a)) dp))) q1_ -> tok U2 (zEp a) (lthn (LEp a) (tn (Cu a))) (b1' a q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold b1'. two; (apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]). Qed.
Definition b1 a := b1' a (r10t (cu a) dp) (rth (LE a) (tn (cu a)) dp).
Lemma b1_ok a (ha : a < 2) : tok U2 (zEp a) (lthn (LEp a) (tn (Cu a))) (b1 a). Proof. exact (b1'_ok a ha _ _ (p_cu a ha) (p_zEp a ha)). Qed.
Definition b2' (a : nat) (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, Cw a); (1, tn (LXi a))]
  [mk 2 1 (LXi a) (fun g s => tn (g 1)) q0_; mk 1 0 (tn (Cw a)) (fun g s => tn (g 0)) q1_; mk 1 0 (lpo (tn (cw a)) di) (fun g s => s 1) q2_; mk 2 0 (zYi a) (fun g s => lthn (s 0) (s 2)) q3_; mk 0 2 (tn (zYi a)) (fun g s => tn (s 3)) q4_]
  (fun g s => s 4) (fun g s => lthn (g 0) (g 1)).
Lemma b2'_ok a (ha : a < 2) q0_ q1_ q2_ q3_ q4_ : tok U2 (LXi a) (tn ((tn (LXi a)))) q0_ -> tok U2 (tn (Cw a)) (tn ((Cw a))) q1_ -> tok U2 (lpo (tn (cw a)) di) ((tn (Cw a))) q2_ -> tok U2 (zYi a) (lthn ((LXi a)) ((lpo (tn (cw a)) di))) q3_ -> tok U2 (tn (zYi a)) (tn ((zYi a))) q4_ -> tok U2 (tn (zYi a)) (lthn (Cw a) (tn (LXi a))) (b2' a q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_ h4_. unfold b2'. two; (apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, (h4_, tt)))))|vmr|vmr|vmr]). Qed.
Definition b2 a := b2' a (r11 (LXi a)) (lrf (tn (Cw a))) (r10t (cw a) di) (rth (LX a) (tn (cw a)) di) (lrf (tn (zYi a))).
Lemma b2_ok a (ha : a < 2) : tok U2 (tn (zYi a)) (lthn (Cw a) (tn (LXi a))) (b2 a). Proof. exact (b2'_ok a ha _ _ _ _ _ (p_LXi a ha) (p_tCw a ha) (p_cw a ha) (p_zYi a ha) (p_tzYi a ha)). Qed.
