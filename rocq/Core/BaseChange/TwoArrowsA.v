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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA.
(* Over AL (0-4 E S p X i; 5 W, 6 a, 7 b, 8 α, 9 β, 10 κ), for the object D with two parallel arrows on W: the maps (α, α), (β, β) and (α ▹ p, α ▹ p) out of D, and C2 : (α, α) ; p ≡ (β, β) ; i from κ, κ *)
Definition D5 := cyd ps5. Definition n5 j := mp (v 5) D5 (nt (upd ps5) (S j)). Definition j5 a := nt (upd ps5) (3 + a).
Definition dsE := sgE ++ [v 8]. Definition dsX := sgX ++ [v 9]. Definition dsS := sgS ++ [apc].
Definition dEE := recd ps5 dsE. Definition dXX := recd ps5 dsX. Definition dSS := recd ps5 dsS.
Definition argD1 := ps5 ++ dsE ++ dsS ++ [v 2; pf (us1_ 0); pf (us1_ 1); K1r; K1r].
Definition argD2 := ps5 ++ dsX ++ dsS ++ [v 4; pf (us2_ 0); pf (us2_ 1); v 10; v 10].
Lemma D1a_ok : ok_sub name T AL (list_sub argD1) MD. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma D2a_ok : ok_sub name T AL (list_sub argD2) MD. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition dF1 := sub_ (pf DF) argD1. Definition dF2 := sub_ (pf DF) argD2.
Definition dq1_ f : eq_ (K := name) := eqn D5 (v 1) (comp D5 (v 0) dEE (v 1) (v 2)) dSS f. Definition dq2_ f : eq_ (K := name) := eqn D5 (v 1) (comp D5 (v 3) dXX (v 1) (v 4)) dSS f.
Lemma DFg : ok_tm name T MD (pf DF) (eq_ty DF). Proof. exact cyd_fuse. Qed.
Lemma dF1_ok : ok_tm name T AL dF1 (eq_ty (dq1_ dF1)). Proof. refine (puts _ _ _ _ _ _ MD_ok D1a_ok DFg _). vmr. Qed.
Lemma dF2_ok : ok_tm name T AL dF2 (eq_ty (dq2_ dF2)). Proof. refine (puts _ _ _ _ _ _ MD_ok D2a_ok DFg _). vmr. Qed.
Definition C2_ f1 f2 := path (dq1_ f1) [turn (dq2_ f2)].
Definition jw a := aw (v 5) D5 (tm (n5 0)) (tm (n5 1)) (j5 a).
Definition ldD a s c := lde (v 5) (nt s 0) (ai (wh (jw a) (mp D5 (nt s 0) (recd ps5 s)))) c (ld_ ps5 s 0) (ld_ ps5 s 1) (lcdc a ps5 s).
(* Two arrows λ0, λ1 : a → b into P with the components α, β, κ. 0-10 AL; 11 λ0, 12 : λ0 ▹ up ≡ α, 13 : λ0 ▹ down ≡ β; 14 15 16 the same for λ1; 17 18 19 how they give κ, and 17 18 20 for λ1 with the same cells at the ends *)
Definition U2l := ALl ++ [arr (hom (v 5) jP) (v 6) (v 7); TLu (v 11); TLd (v 11); arr (hom (v 5) jP) (v 6) (v 7); TLu (v 14); TLd (v 14);
  lsa AK (AR (v 11) (v 12) (v 13)); lsb AK (AR (v 11) (v 12) (v 13)); lsw AK (AR (v 11) (v 12) (v 13)) (v 17) (v 18); lsw AK (AR (v 14) (v 15) (v 16)) (v 17) (v 18)].
Definition U2 := ctx_of U2l.
Lemma U2_ok : ok_ctx name T U2. Proof. apply closed_sound. vmc. Qed.
Definition ul a := v (11 + 3 * a). Definition uu a := v (12 + 3 * a). Definition uw a := v (13 + 3 * a).
Definition ua a := AA (ul a). Definition uK a : trip := (v 17, v 18, v (19 + a)).
Lemma uK_ok a : a < 2 -> tok U2 AK (AR (ul a) (uu a) (uw a)) (uK a). Proof. intros h. destruct a as [|[|?]]; [| |exfalso; lia]; repeat split; apply ctm_sound; vmc. Qed.
(* the ladders of its components with α and β, and the agreement of its own components *)
Definition cu a := lce (wh (ua a) jup) Aal (uu a). Definition cw a := lce (wh (ua a) jdn) Abe (uw a).
Definition nN a := lpath (las (ua a) jdn di) [liv (ua a) (turn jcl); ltrn (las (ua a) jup dp)].
Definition zk0 a w := lde (v 5) (v 1) (ai (wh (wh (ua a) jdn) di)) (ai (wh (wh (ua a) jup) dp)) (turn (mce la_)) (turn (mce lb_)) w.
Definition kN a := ltr (zk0 a (v 0)) (nN a) (lea la_) (lea lb_).
Definition zk a := zk0 a (kN a).
Definition kNt a : trip := (lea la_, lea lb_, refl_ n_cell (lty (zk a)) (kN a)).
(* the map K = [a, b, λ0, λ1] out of D, and its composites with up and down *)
Definition dsH := [jP; v 6; v 7; v 11; v 14].
Definition dH := mp D5 jP (recd ps5 dsH).
Definition dgE := ps5 ++ dsH ++ dsE ++ [tm jup; pf (grf (cmp la_ jup)); pf (grf (cmp lb_ jup)); lw (cu 0); lw (cu 1)].
Definition dgX := ps5 ++ dsH ++ dsX ++ [tm jdn; pf (grf (cmp la_ jdn)); pf (grf (cmp lb_ jdn)); lw (cw 0); lw (cw 1)].
Definition dE' f : eq_ (K := name) := eqn D5 (v 0) (tm (cmp dH jup)) dEE f. Definition dX' f : eq_ (K := name) := eqn D5 (v 3) (tm (cmp dH jdn)) dXX f.
Definition gE := sub_ (pf DF) dgE. Definition gX := sub_ (pf DF) dgX.
Definition LH a := ldD a dsH (ul a). Definition LE a := ldD a dsE (v 8). Definition LX a := ldD a dsX (v 9).
Lemma dgE_ok : ok_sub name T U2 (list_sub dgE) MD. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma dgX_ok : ok_sub name T U2 (list_sub dgX) MD. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma gE_ok : ok_tm name T U2 gE (eq_ty (dE' gE)). Proof. refine (puts _ _ _ _ _ _ MD_ok dgE_ok DFg _). vmr. Qed.
Lemma gX_ok : ok_tm name T U2 gX (eq_ty (dX' gX)). Proof. refine (puts _ _ _ _ _ _ MD_ok dgX_ok DFg _). vmr. Qed.
Definition U2A := Row 0 11.
Lemma U2A_ok : ok_sub name T U2 (list_sub U2A) AL. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma kN_ok a : a < 2 -> ok_tm name T U2 (kN a) (lty (zk0 a (kN a))). Proof. intros h. destruct a as [|[|?]]; [| |exfalso; lia]; apply ctm_sound; vmc. Qed.
Lemma kNt_ok a : a < 2 -> tok U2 (zk a) (nN a) (kNt a). Proof. intros h. destruct a as [|[|?]]; [| |exfalso; lia]; repeat split; apply ctm_sound; vmc. Qed.
