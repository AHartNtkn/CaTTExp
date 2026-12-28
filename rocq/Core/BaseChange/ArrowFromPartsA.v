(* An arrow into the base change against the one made from its components. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderUnique Core.BaseChange.CylinderLadder Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps.
(* An arrow λ : a → b into P against the one made from its components. 0-4 E S p X i; 5 W, 6 a, 7 b, 8 λ *)
Definition LMl := firstn 8 ALl ++ [arr (hom (v 5) jP) (v 6) (v 7)]. Definition LM := ctx_of LMl.
Lemma LM_ok : ok_ctx name T LM. Proof. apply closed_sound. vmc. Qed.
Definition la0 := la_. Definition lb0 := lb_. Definition ll := aw (v 5) jP (v 6) (v 7) (v 8).
Definition lu := wh ll jup. Definition ld := wh ll jdn.
(* its components, and how they agree *)
Definition lN := lpath (las ll jdn di) [liv ll (turn jcl); ltrn (las ll jup dp)].
Definition lea (f : map_ (K := name)) : Tm name := calc [(0, true, assoc f jdn di); (1, false, pre_ f jcl); (2, false, assoc f jup dp)] [(1, 2, pre_ f (turn jcl), (fun g s => turn (g 1)), preT f jcl)]
  (fun g s => turn (path (g 2) [g 1; turn (g 0)])) (fun g s => path (g 0) [s 0; turn (g 2)]).
Definition lk0 w := lde (v 5) (v 1) (ai (wh ld di)) (ai (wh lu dp)) (turn (mce la_)) (turn (mce lb_)) w.
Definition lka := ltr (lk0 (v 0)) lN (lea la_) (lea lb_).
Definition lKt : trip := (lea la_, lea lb_, refl_ n_cell (lty (lk0 lka)) lka).
Lemma lka_ok : ok_tm name T LM lka (lty (lk0 lka)). Proof. apply ctm_sound. vmc. Qed.
Lemma lKt_ok : tok LM (lk0 lka) lN lKt. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition aAL := Row 0 8 ++ [ai lu; ai ld; lka].
Lemma aAL_ok : ok_sub name T LM (list_sub aAL) AL. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* the maps out of the cylinder *)
Definition lsH := [jP; v 6; v 7; v 8]. Definition lsE := [v 0; as_ lu; at_ lu; ai lu]. Definition lsX := [v 3; as_ ld; at_ ld; ai ld].
Definition lH := mp Cy5 jP (recy ps5 lsH). Definition lE_ := recy ps5 lsE. Definition lX_ := recy ps5 lsX.
Definition K1x i := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (refl_ n_cell (ob 0 1) (v 2)) (v 3) (refl_ n_cell (ob 0 1) (v 3))) (v 4) [aW i; aV i; as_ i; at_ i; ai i].
Definition lfa i h := ps5 ++ lsH ++ [aV i; as_ i; at_ i; ai i; h; pf (grf (a_s i)); pf (grf (a_t i)); K1x i].
Definition lfaE := lfa lu (tm jup). Definition lfaX := lfa ld (tm jdn).
Lemma lfaE_ok : ok_sub name T LM (list_sub lfaE) MY. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma lfaX_ok : ok_sub name T LM (list_sub lfaX) MY. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition fEe := eqn Cy5 (v 0) (tm (cmp lH jup)) lE_ (sub_ (pf YF) lfaE). Definition fXe := eqn Cy5 (v 3) (tm (cmp lH jdn)) lX_ (sub_ (pf YF) lfaX).
Definition li5 := aw (v 5) Cy5 (tm (m5 0)) (tm (m5 1)) i5.
Definition lyp' s i := ly_ ps5 s i.
Definition lad s j c := lde (v 5) (nt s 0) (ai (wh li5 (mp Cy5 (nt s 0) (recy ps5 s)))) c (ly_ ps5 s 0) (ly_ ps5 s 1) j.
Definition lwH := lad lsH (lcyc ps5 lsH) (v 8). Definition lwE := lad lsE (lcyc ps5 lsE) (ai lu). Definition lwX := lad lsX (lcyc ps5 lsX) (ai ld).
Definition K1l i := lde (aW i) (aV i) (ai i) (ai i) (grf (a_s i)) (grf (a_t i)) (K1x i).
Lemma fEe_ok : ok_tm name T LM (pf fEe) (eq_ty fEe). Proof. refine (puts _ _ _ _ _ _ MY_ok lfaE_ok cyl_fuse _). vmr. Qed.
Lemma fXe_ok : ok_tm name T LM (pf fXe) (eq_ty fXe). Proof. refine (puts _ _ _ _ _ _ MY_ok lfaX_ok cyl_fuse _). vmr. Qed.
