(* The lift of the universal cell of the comma of the base change: the object, the arrow, that it lies over the cell, and that it is cocartesian. *)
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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL Core.BaseChange.ArrowControlM.
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll Core.BaseChange.BaseFactorisation Core.BaseChange.EqualLadders.
From CaTTExp Require Import Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle.
From CaTTExp Require Import Core.BaseChange.FactorBase Core.BaseChange.SameFactor Core.BaseChange.BaseFactors Core.BaseChange.FactorProblem Core.BaseChange.SameFactorBase.
From CaTTExp Require Core.BaseChange.CocartFactorisations Core.BaseChange.CocartControlA.
Module CF := CaTTExp.Core.BaseChange.CocartFactorisations.
Module CA_ := CaTTExp.Core.BaseChange.CocartControlA.
Module CU := CaTTExp.Core.BaseChange.CocartUnique.
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation Core.BaseChange.TwoImages Core.BaseChange.TwoImagesA Core.BaseChange.TwoImagesB.
Lemma more_ok G l D t A B : ok_sub name T G (list_sub l) D -> ok_tm name T G t B -> B = subst_ty A (list_sub l) -> ok_sub name T G (list_sub (l ++ [t])) (extend D A). Proof. intros h d ->. rewrite snoc_sub. now constructor. Qed.
From CaTTExp Require Import Core.PointIsLift Core.PointMorphisms Core.BaseChange.LiftArrow Core.BaseChange.CocartesianOver Core.BaseChange.ExactArrow.
(* with the inverse 25 26 of χ(ℓ), the arrow 27 and its components 28 29 *)
Definition Fil := Fgl ++ [cocart1 n_st (v 0) (v 1) (v 2) TE prE aE lE; cocart2 n_st n_cell (v 0) (v 1) (v 2) TE prE aE lE (v 25)].
Definition lU := lde WP (v 0) (whisker WP jP (tm qq) (tm alP) (v 27) (v 0) (tm jup)) alc (turn (grf (cmp qq jup))) (turn (grf (cmp alP jup))) (v 28).
Definition lD := lde WP (v 3) (whisker WP jP (tm qq) (tm alP) (v 27) (v 3) (tm jdn)) bec (turn (grf (cmp qq jdn))) (turn (grf (cmp alP jdn))) (v 29).
Definition Fhl := Fil ++ [arr (hom WP jP) (tm qq) (tm alP); lty lU; lty lD]. Definition Fi := ctx_of Fil. Definition Fh := ctx_of Fhl.
Lemma Fh_ok : ok_ctx name T Fi * ok_ctx name T Fh. Proof. split; apply closed_sound; vmc. Qed.
(* x carried along refl ≡ b gives x ≡ b *)
Definition Dpl : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (cdt (v 0) (v 1) (v 4) (turn (grf (mpv 0 1 2))) (turn (grf (mpv 0 1 3)))) (v 5)].
Definition plain x := under Dpl (cl 0 1 2 3) (v 4) (v 5) [lW x; lS x; lhs (ls x); lhs (lt_ x); lr x; lr' x; lw x].
(* the arrow lies over u *)
Definition Dcp : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 3) (v 5); cl 0 1 2 5; eqv (cl 0 1 2 5) (v 7) (cdt (v 0) (v 1) (v 4) (grf (mpv 0 1 2)) (X_ 0 1 3 5 6))].
Definition cP := under Dcp (cl 0 1 2 3) (comp2 (v 0) (v 1) (v 2) (v 5) (v 7) (v 3) (arrow_of n_cell (ob 0 1) (v 5) (v 3) (pf (turn (X_ 0 1 3 5 6))))) (v 4) [WP; v 3; tm (cmp qq jdn); tm dd; uu_; tm (cmp alP jdn); pf eD; lr lD; plain lD].
Definition cPT := lift_over n_cell jP (v 3) (tm jdn) WP (tm qq) (tm dd) uu_ (tm alP) (pf (turn eD)) (v 27).
(* its image in E is m ◃ ℓ *)
Definition Dsq : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; ob 0 1; eqv (ob 0 1) (v 5) (v 6); cl 0 1 3 5; cl 0 1 2 6; eqv (cl 0 1 2 6) (v 9) (cdt (v 0) (v 1) (v 8) (turn (X_ 0 1 2 3 4)) (X_ 0 1 5 6 7))].
Definition sq18 := under Dsq (cl 0 1 3 5) (cdt (v 0) (v 1) (v 9) (X_ 0 1 2 3 4) (turn (X_ 0 1 5 6 7))) (v 8) [WP; v 0; tm (cmp qq jup); rhs eq4; pf eq4; tm (cmp mm mAl); tm (cmp alP jup); pf eU; ai mell; lr lU; plain lU].
Definition sOv := Row 0 5 ++ [WP; tm qq; tm alP; v 27; TE; prE; aE; lE; v 25; v 26; tm mm; pf eq4; pf (turn eU); sq18].
Lemma cP_ok : ok_tm name T Fh cP cPT. Proof. apply ctm_sound. vmc. Qed.
Lemma sOv_ok : ok_sub name T Fh (list_sub sOv) (ctx_of (firstn 19 EXl)). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition coT1 l := cocart1 n_st jP (v 3) (tm jdn) WP (tm qq) (tm alP) l. Definition coT2 l d := cocart2 n_st n_cell jP (v 3) (tm jdn) WP (tm qq) (tm alP) l d.
Theorem lift_over_parts : {l : Tm name & {c : Tm name & {d : Tm name & {a : Tm name & (ok_tm name T Fi l (arr (hom WP jP) (tm qq) (tm alP)) * ok_tm name T Fi c (lift_over n_cell jP (v 3) (tm jdn) WP (tm qq) (tm dd) uu_ (tm alP) (pf (turn eD)) l) * ok_tm name T Fi d (coT1 l) * ok_tm name T Fi a (coT2 l d))%type}}}}.
Proof.
  destruct exact_arrow as [l [u [d [w [[[h1 h2] h3] _]]]]]. clear w.
  assert (o : ok_sub name T Fi (list_sub sQ) AL) by (apply (args_known _ _ []); [vmc|exact tt]).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h3) as k3. clear h1 h2 h3 o.
  destruct cocartesian_over as [x [y [c1 c2]]]. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (closed_sound _ ltac:(vmc)) sOv_ok c1) as m1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (closed_sound _ ltac:(vmc)) sOv_ok c2) as m2. clear c1 c2.
  assert (n1 : ok_tm name T Fh (subst_tm x (list_sub sOv)) (coT1 (v 27))) by (refine (ok_eq _ _ _ _ m1 _); clear; vmr).
  assert (n2 : ok_tm name T Fh (subst_tm y (list_sub sOv)) (coT2 (v 27) (subst_tm x (list_sub sOv)))) by (refine (ok_eq _ _ _ _ m2 _); clear; vmr).
  clear m1 m2. revert k1 k2 k3 n1 n2. generalize (subst_tm x (list_sub sOv)) (subst_tm y (list_sub sOv)). intros x' y' k1 k2 k3 n1 n2.
  assert (o : ok_sub name T Fi (list_sub (Row 0 27)) Fi) by (apply (args_known _ _ []); [vmc|exact tt]).
  revert k1 k2 k3. generalize (subst_tm u (list_sub sQ)) (subst_tm d (list_sub sQ)). intros u' d' k1 k2 k3.
  assert (j2 : ok_tm name T Fi u' (subst_ty (lty lU) (list_sub (Row 0 27 ++ [subst_tm l (list_sub sQ)])))) by (refine (ok_eq _ _ _ _ k2 _); clear; vmr).
  assert (j3 : ok_tm name T Fi d' (subst_ty (lty lD) (list_sub ((Row 0 27 ++ [subst_tm l (list_sub sQ)]) ++ [u'])))) by (refine (ok_eq _ _ _ _ k3 _); clear; vmr).
  assert (j1 : ok_tm name T Fi (subst_tm l (list_sub sQ)) (arr (hom WP jP) (tm qq) (tm alP))) by (refine (ok_eq _ _ _ _ k1 _); clear; vmr).
  clear k1 k2 k3. revert j1 j2 j3. generalize (subst_tm l (list_sub sQ)). clear -o n1 n2. intros l' j1 j2 j3.
  assert (z : ok_sub name T Fi (list_sub (((Row 0 27 ++ [l']) ++ [u']) ++ [d'])) Fh).
  { change Fh with (extend (extend (extend Fi (arr (hom WP jP) (tm qq) (tm alP))) (lty lU)) (lty lD)). refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ o j1 _) j2 eq_refl) j3 eq_refl). clear. vmr. }
  exists l', (subst_tm cP (list_sub (((Row 0 27 ++ [l']) ++ [u']) ++ [d']))), (subst_tm x' (list_sub (((Row 0 27 ++ [l']) ++ [u']) ++ [d']))), (subst_tm y' (list_sub (((Row 0 27 ++ [l']) ++ [u']) ++ [d']))).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (snd Fh_ok) z cP_ok) as a1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (snd Fh_ok) z n1) as a2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (snd Fh_ok) z n2) as a3. clear -j1 a1 a2 a3.
  split; [split; [split|]|]; [exact j1|refine (ok_eq _ _ _ _ a1 _)|refine (ok_eq _ _ _ _ a2 _)|refine (ok_eq _ _ _ _ a3 _)]; clear; vmr.
Qed.
