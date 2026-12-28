(* An arrow of the base change moved along equations at its ends, with its components. *)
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
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
(* Moving an arrow of the base change along cells at its two ends, and what this does to its components.
   0-4 E S p X i, 5 W. At each end (k = 0, 1): 6 e, 7 x; 8 m, 9 a : W → P; 10 M : m ≡ a; 11 e ≡ m ; up, 12 x ≡ m ; down; 13 e ≡ a ; up, 14 x ≡ a ; down; 15 16 M after up and down. 17-27 the same at the other end.
   28 λ : m → m′, 29 λ′ : a → a′, 30 λ′ is λ along M, M′; 31 α, 32 β; 33 34 the components of λ are α, β; 35 36 the same for λ′; 37 38 how these agree *)
Definition qe k := eqn (v 5) (v 0) (v (6 + 11 * k)) (tm (cmp (mp (v 5) jP (v (8 + 11 * k))) jup)) (v (11 + 11 * k)).
Definition qx k := eqn (v 5) (v 3) (v (7 + 11 * k)) (tm (cmp (mp (v 5) jP (v (8 + 11 * k))) jdn)) (v (12 + 11 * k)).
Definition qe' k := eqn (v 5) (v 0) (v (6 + 11 * k)) (tm (cmp (mp (v 5) jP (v (9 + 11 * k))) jup)) (v (13 + 11 * k)).
Definition qx' k := eqn (v 5) (v 3) (v (7 + 11 * k)) (tm (cmp (mp (v 5) jP (v (9 + 11 * k))) jdn)) (v (14 + 11 * k)).
Definition qM k := eqn (v 5) jP (v (8 + 11 * k)) (v (9 + 11 * k)) (v (10 + 11 * k)).
Definition qend k := [hom (v 5) (v 0); hom (v 5) (v 3); hom (v 5) jP; hom (v 5) jP; eq_ty (qM k); eq_ty (qe k); eq_ty (qx k); eq_ty (qe' k); eq_ty (qx' k);
  eqt_ (post_ (qM k) jup) (path (turn (qe k)) [qe' k]); eqt_ (post_ (qM k) jdn) (path (turn (qx k)) [qx' k])].
Definition qi := aw (v 5) jP (v 8) (v 19) (v 28). Definition qi' := aw (v 5) jP (v 9) (v 20) (v 29).
Definition qL := lde (v 5) jP (v 28) (v 29) (qM 0) (qM 1) (v 30).
Definition qU := lde (v 5) (v 0) (ai (wh qi jup)) (v 31) (turn (qe 0)) (turn (qe 1)) (v 33). Definition qD := lde (v 5) (v 3) (ai (wh qi jdn)) (v 32) (turn (qx 0)) (turn (qx 1)) (v 34).
Definition qU' := lde (v 5) (v 0) (ai (wh qi' jup)) (v 31) (turn (qe' 0)) (turn (qe' 1)) (v 35). Definition qD' := lde (v 5) (v 3) (ai (wh qi' jdn)) (v 32) (turn (qx' 0)) (turn (qx' 1)) (v 36).
(* h : e ≡ m, u : e ≡ a, M ≡ h⁻¹ · u give h⁻¹ ≡ M · u⁻¹ *)
Definition hbk (h u M : eq_ (K := name)) w := let X i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in let H := X 2 3 5 in let U0 := X 2 4 6 in let M0 := X 3 4 7 in
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty H; eq_ty U0; eq_ty M0; eqt_ M0 (path (turn H) [U0])] (eq_ty (turn H)) (pf (turn H)) (pf (path M0 [turn U0])) [from h; to h; lhs h; rhs h; rhs u; pf h; pf u; pf M; w].
Definition qhu k := hbk (qe k) (qe' k) (post_ (qM k) jup) (v (15 + 11 * k)). Definition qhd k := hbk (qx k) (qx' k) (post_ (qM k) jdn) (v (16 + 11 * k)).
Definition Lup := lpo qL jup. Definition Ldn := lpo qL jdn.
Definition QXl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star] ++ qend 0 ++ qend 1 ++ [arr (hom (v 5) jP) (v 8) (v 19); arr (hom (v 5) jP) (v 9) (v 20); lty qL; arr (hom (v 5) (v 0)) (v 6) (v 17); arr (hom (v 5) (v 3)) (v 7) (v 18);
  lty qU; lty qD; lty qU'; lty qD'; lsw qU (lp Lup [qU']) (qhu 0) (qhu 1); lsw qD (lp Ldn [qD']) (qhd 0) (qhd 1)].
Definition QX := ctx_of QXl.
Lemma QX_ok : ok_ctx name T QX. Proof. apply closed_sound. vmc. Qed.
(* the components of an arrow, and how they agree over S *)
Definition ARg (l : arw) (U D : led) := lp (tn (lpo D di)) [las l jdn di; liv l (turn jcl); tn (las l jup dp); lpo U dp].
Definition A1m := las qi jdn di. Definition A2m := liv qi (turn jcl). Definition A3m := las qi jup dp.
Definition A1 := las qi' jdn di. Definition A2 := liv qi' (turn jcl). Definition A3 := las qi' jup dp.
Definition X7 := lpo Lup dp. Definition X9 := lpo Ldn di. Definition Zu := lpo qL (cmp jup dp). Definition Zd := lpo qL (cmp jdn di).
Definition Um_ := lpo qU dp. Definition Dm_ := lpo qD di. Definition U_ := lpo qU' dp. Definition D_ := lpo qD' di.
Definition nNx := lp A1 [A2; tn A3].
Definition z1 : trip := r9 qL jdn di.
Lemma z1_ok : tok QX (A1) (lp (tn X9) [A1m; Zd]) z1. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z2 : trip := r8 qL (turn jcl).
Lemma z2_ok : tok QX (A2) (lp (tn Zd) [A2m; Zu]) z2. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z3 : trip := r9 qL jup dp.
Lemma z3_ok : tok QX (A3) (lp (tn X7) [A3m; Zu]) z3. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z4 : trip := r11 A3m.
Lemma z4_ok : tok QX (A3m) (tn (tn A3m)) z4. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z5 : trip := r10 qU [Lup; qU'] dp (qhu 0, qhu 1, v 37).
Lemma z5_ok : tok QX (Um_) (lp X7 [U_]) z5. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z6 : trip := r10 qD [Ldn; qD'] di (qhd 0, qhd 1, v 38).
Lemma z6_ok : tok QX (Dm_) (lp X9 [D_]) z6. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition z7 : trip := lrf nNx.
Lemma z7_ok : tok QX (nNx) (nNx) z7. Proof. repeat split; apply ctm_sound; vmc. Qed.
