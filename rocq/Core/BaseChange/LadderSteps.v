(* Ladders: cells between arrows along equations at their ends, their composites, and the calculation of equations between them. *)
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
From CaTTExp Require Import Core.BaseChange.AgreeAlong Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders.
(* One step as a lemma: the comparison is typed over variables, and then the cells are put in *)
Definition tok G (L R : led) (q : trip) : Type := let '(a, b, c) := q in ok_tm name T G a (lsa L R) * ok_tm name T G b (lsb L R) * ok_tm name T G c (lsw L R a b).
Definition gen_es (es : list (nat * led)) := map (fun k => (match nth_error es k with Some (i, _) => i | None => 0 end, le es k)) (seq 0 (length es)).
Definition gen_ss (es : list (nat * led)) (ss : list lsol_) := map (fun m => match nth_error ss m with Some x => let n := 5 + 6 * length es + 6 * m in lso (li1 x) (li2 x) (lsv es ss m) (lF x) (v (n + 1)) (v (n + 3)) (v (n + 5)) | None => lso 0 0 dl0 (fun _ _ => dl0) (v 0) (v 0) (v 0) end) (seq 0 (length ss)).
Definition gtr es ss L R := lcalc (gen_es es) (gen_ss es ss) L R.
Definition stp es ss (L R : lcells) : trip := let a := largs es ss in let '(x, y, z) := gtr es ss L R in (sub_ x a, sub_ y a, sub_ z a).
Definition gside es ss (L : lcells) := L (le es) (lsv es ss).
Definition gchk es ss L R := let D := ctx_of (lctx es ss) in let l := gside es ss L in let r := gside es ss R in let '(x, y, z) := gtr es ss L R in
  closed_ok D && ctm D x (lsa l r) && ctm D y (lsb l r) && ctm D z (lsw l r x y).
Definition buts (es : list (nat * led)) (ss : list lsol_) := flat_map (fun m => let n := 5 + 6 * length es + 6 * m in [n + 1; n + 3; n + 5]) (seq 0 (length ss)).
Definition tchk es ss L R l r := let a := list_sub (largs es ss) in let gl := gside es ss L in let gr := gside es ss R in let '(x, y, z) := gtr es ss L R in let '(x', y', _) := stp es ss L R in
  same_ty (subst_ty (lsa gl gr) a) (lsa l r) && same_ty (subst_ty (lsb gl gr) a) (lsb l r) && same_ty (subst_ty (lsw gl gr x y) a) (lsw l r x' y').
Lemma stp_ok G es ss L R l r : gchk es ss L R = true -> args_but G (ctx_of (lctx es ss)) (buts es ss) (largs es ss) = true -> known G (ctx_of (lctx es ss)) (largs es ss) (buts es ss) -> tchk es ss L R l r = true -> tok G l r (stp es ss L R).
Proof.
  unfold gchk, tchk, stp. destruct (gtr es ss L R) as [[x y] z]. intros h ha hk ht. apply andb_prop in h as [h h3]. apply andb_prop in h as [h h2]. apply andb_prop in h as [h h1]. apply andb_prop in ht as [ht t3]. apply andb_prop in ht as [t1 t2].
  pose proof (args_known _ _ _ _ ha hk) as s. pose proof (closed_sound _ h) as w.
  exact (put _ _ _ _ _ _ w s (ctm_sound _ _ _ h1) t1, put _ _ _ _ _ _ w s (ctm_sound _ _ _ h2) t2, put _ _ _ _ _ _ w s (ctm_sound _ _ _ h3) t3).
Qed.
(* the same with the cells that are put in as variables, so that the types are compared by computation and not by a test *)
Lemma ok_eq G t A B : ok_tm name T G t A -> A = B -> ok_tm name T G t B. Proof. intros d <-. exact d. Qed.
Definition gsub es ss (P : Ty name) := subst_ty P (list_sub (largs es ss)).
Definition fst3 (q : trip) := fst (fst q). Definition snd3 (q : trip) := snd (fst q).
Lemma stp_ok' G es ss L R l r : gchk es ss L R = true -> args_but G (ctx_of (lctx es ss)) (buts es ss) (largs es ss) = true -> known G (ctx_of (lctx es ss)) (largs es ss) (buts es ss) ->
  gsub es ss (lsa (gside es ss L) (gside es ss R)) = lsa l r -> gsub es ss (lsb (gside es ss L) (gside es ss R)) = lsb l r ->
  gsub es ss (lsw (gside es ss L) (gside es ss R) (fst3 (gtr es ss L R)) (snd3 (gtr es ss L R))) = lsw l r (fst3 (stp es ss L R)) (snd3 (stp es ss L R)) -> tok G l r (stp es ss L R).
Proof.
  unfold gchk, stp, gsub, fst3, snd3. destruct (gtr es ss L R) as [[x y] z]. cbn [fst snd]. intros h ha hk t1 t2 t3. apply andb_prop in h as [h h3]. apply andb_prop in h as [h h2]. apply andb_prop in h as [h h1].
  pose proof (args_known _ _ _ _ ha hk) as s. pose proof (closed_sound _ h) as w.
  exact (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h1)) t1, ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h2)) t2, ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h3)) t3).
Qed.
Ltac vmr := vm_compute; reflexivity.
Ltac knownv l := match l with (?a, ?r) => let x := fresh in let y := fresh in let z := fresh in destruct a as [[x y] z]; refine (ok_eq _ _ _ _ x _, (ok_eq _ _ _ _ y _, (ok_eq _ _ _ _ z _, _))); [vmr|vmr|vmr|knownv r] | tt => exact tt end.
Definition G0 := lpo (liv oi bU) dp.
Definition G1 := ltrn (lpo (las oi bL jup) dp).
Definition G2 := las omu jup dp.
Definition G3 := liv omu jcl.
Definition G4 := ltrn (las omu jdn di).
Definition G5 := lpo (las oi bL jdn) di.
Definition G6 := ltrn (lpo (liv oi bD) di).
Definition G7 := lpo (lpo oxi jup) dp.
Definition G8 := lpo oUp dp.
Definition G9 := lpo (lpo oxi jdn) di.
Definition G10 := lpo oDn di.
Definition G11 := lpo oxi ozu.
Definition G12 := lpo oxi ozd.
Definition G13 := las oi bhE dp.
Definition G14 := las oi bhY di.
Definition G15 := las oi oLU dp.
Definition G16 := las oi bL ozu.
Definition G17 := las oi bL ozd.
Definition G18 := las oi oLD di.
Definition S0 := (lpo (ltrn (las oi bL jup)) dp).
Definition pS0 : trip := (r10t (las oi bL jup) dp).
Definition S1 := (lpo olE dp).
Definition pS1 : trip := (r10 olE olEl dp (ru tuE)).
Definition S2 := (lpo (liv oi bD) di).
Definition pS2 : trip := (r11 (lpo (liv oi bD) di)).
Definition S3 := (lpo (ltrn (las oi bL jdn)) di).
Definition pS3 : trip := (r10t (las oi bL jdn) di).
Definition S4 := (lpo olY di).
Definition pS4 : trip := (r10 olY olYl di (ru tuY)).
Definition S5 := (liv oi (post_ bU dp)).
Definition pS5 : trip := (r5 oi bU dp).
Definition S6 := (liv oi (assoc bL jup dp)).
Definition pS6 : trip := (r6 oi bL jup dp).
Definition S7 := (liv oi (pre_ bL jcl)).
Definition pS7 : trip := (r7 oi bL jcl).
Definition S8 := (las omu jdn di).
Definition pS8 : trip := (r11 (las omu jdn di)).
Definition S9 := (liv oi (assoc bL jdn di)).
Definition pS9 : trip := (r6 oi bL jdn di).
Definition S10 := (liv oi (turn (assoc bL jdn di))).
Definition pS10 : trip := (r4_ oi (assoc bL jdn di)).
Definition S11 := (liv oi (post_ bD di)).
Definition pS11 : trip := (r5 oi bD di).
Definition S12 := (liv oi (turn (post_ bD di))).
Definition pS12 : trip := (r4_ oi (post_ bD di)).
Definition S13 := (liv oi bCR).
Definition pS13 : trip := (r3 oi cR5).
Definition S14 := (liv oi bC).
Definition pS14 : trip := (r2 oi bC bCR (v 20)).
Definition S15 := oK.
Definition pS15 : trip := (v 36, v 37, v 38).
Definition S16 := (las olam jup dp).
Definition pS16 : trip := (r9 oxi jup dp).
Definition S17 := (las olam jdn di).
Definition pS17 : trip := (r9 oxi jdn di).
Definition S18 := (liv olam jcl).
Definition pS18 : trip := (r8 oxi jcl).
Definition S19 := (liv olam (turn jcl)).
Definition pS19 : trip := (r4_ olam jcl).
Definition lrf (x : led) : trip := lrel (firstn 11 Dth) [] [] [] (gl2 0) (gl2 0) (xa x).
Definition lp := lpath. Definition tn := ltrn.
Definition M12 := lthn (G0) (G1). Definition M1 := lthn M12 (G2). Definition P6 := lthn (G4) (G5). Definition M2 := lthn P6 (G6). Definition M56 := lthn (G5) (G6).
Definition A9 := lthn (G7) (G8). Definition A11 := lthn (G9) (G10).
Definition H1 := lp (S5) [S6; S7]. Definition H2 := lthn (S10) (S12).
Definition r1_ := lp (tn (G15)) [tn (G0); M1; G16].
Definition r2_ := lp (tn (G13)) [M1; G3; G17].
Definition r3_ := lp (tn (G17)) [P6; G18].
Definition r4' := lp (tn (G18)) [G6; G14].
Definition r5_ := lp (tn (G17)) [M2; G14].
Definition r6_ := lp (tn (G13)) [M1; G3; M2; G14].
Definition r7_ := lthn M12 A9.
Definition r8_ := lthn (tn M56) A11.
Definition Nn := lp (S17) [S19; tn (S16)].
Definition ra_ := lp (tn (G9)) [tn (G4); G12].
Definition rb_ := lp (tn (G12)) [tn (G3); G11].
Definition ld_ := lp (tn (G10)) [Nn; G8].
Definition CK := lp (G2) [G3; G4].
Definition r9a := lp (tn (G13)) [M12; G2; G3; G4; M56; G14]. Definition r9c := lp (tn (G13)) [M12; CK; M56; G14].
Definition r9b := lp (tn A11) [tn CK; A9]. Definition rc' := lp (tn (G9)) [tn CK; G7].
Lemma p0 : tok OM (S0) (G1) (pS0). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p1 : tok OM (S1) (lp (G0) [S0; G7; G8]) (pS1). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p2 : tok OM (S2) (tn (G6)) (pS2). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p3 : tok OM (S3) (tn (G5)) (pS3). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p4 : tok OM (S4) (lp (S2) [S3; G9; G10]) (pS4). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p5 : tok OM (S5) (lp (tn (G13)) [G0; G15]) (pS5). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p6 : tok OM (S6) (lp (tn (G15)) [G1; G2; G16]) (pS6). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p7 : tok OM (S7) (lp (tn (G16)) [G3; G17]) (pS7). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p8 : tok OM (S8) (tn (G4)) (pS8). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p9 : tok OM (S9) (lp (tn (G18)) [tn (G5); S8; G17]) (pS9). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p10 : tok OM (S10) (tn (S9)) (pS10). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p11 : tok OM (S11) (lp (tn (G14)) [S2; G18]) (pS11). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p12 : tok OM (S12) (tn (S11)) (pS12). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p13 : tok OM (S13) (lp (S5) [S6; S7; S10; S12]) (pS13). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p14 : tok OM (S14) (S13) (pS14). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p15 : tok OM (S15) (lp (tn (S4)) [G14; tn (S14); tn (G13); S1]) (pS15). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p16 : tok OM (S16) (lp (tn (G7)) [G2; G11]) (pS16). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p17 : tok OM (S17) (lp (tn (G9)) [S8; G12]) (pS17). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p18 : tok OM (S18) (lp (tn (G11)) [G3; G12]) (pS18). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma p19 : tok OM (S19) (tn (S18)) (pS19). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rM1 : tok OM (M1) (M1) (lrf M1). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rP6 : tok OM (P6) (P6) (lrf P6). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rM2 : tok OM (M2) (M2) (lrf M2). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rH1 : tok OM (H1) (H1) (lrf H1). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rH2 : tok OM (H2) (H2) (lrf H2). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rM12 : tok OM (M12) (M12) (lrf M12). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rA9 : tok OM (A9) (A9) (lrf A9). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rM56 : tok OM (M56) (M56) (lrf M56). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rA11 : tok OM (A11) (A11) (lrf A11). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rCK : tok OM (CK) (CK) (lrf CK). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma rNn : tok OM (Nn) (Nn) (lrf Nn). Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition rM1' := rM1.
Ltac known_ l := match l with (?a, ?r) => let x := fresh in let y := fresh in let z := fresh in destruct a as [[x y] z]; refine (ok_as _ _ _ _ x _, (ok_as _ _ _ _ y _, (ok_as _ _ _ _ z _, _))); [vmc|vmc|vmc|known_ r] | tt => exact tt end.
