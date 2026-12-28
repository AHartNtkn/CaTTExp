(* The inclusion of one piece, from the last datum of (universal).

   If m : ι*E → ι*L, the lift of in : ι*E → L, has an inverse, then can's restriction ι*L → ι*E is that
   inverse, so can_B ; in ≡ up, which is the hypothesis of Core/PieceEquations.v. Its composite with can is
   computed in [inclusion_value]. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover.
From CaTTExp Require Import Core.PullUnit Core.PieceEquations.
(* The restriction to one piece: 0-9 of UF, 10 ci : in ; can ≡ up, 11 l, 12 r : Q → P, inverse to m = [in, down, ..] *)
Local Notation esb := LoopOverCover.esb.
Definition oci : eq_ (K := name) := eqn aP (v 1) (tm (cmp ain acn)) (tm aup) (v 10).
Definition oms := Row 0 10 ++ [v 0; aP; tm aup; tm adn; pf acl; tm ain; pf (turn oci)].
Definition om := mp aP aQ (sub_ (tm ayh) oms).
Definition ol := mp aQ aP (v 11). Definition or_ := mp aQ aP (v 12).
Definition olm : eq_ (K := name) := eqn aQ aQ (tm (cmp ol om)) (unit_ star aQ) (v 13).
Definition omr : eq_ (K := name) := eqn aP aP (tm (cmp om or_)) (unit_ star aP) (v 14).
Definition OS : list (Ty name) := firstn 10 UF ++ [eq_ty oci; hom aQ aP; hom aQ aP; eq_ty olm; eq_ty omr].
Definition ok1 := esb aPF oms. Definition o6 := esb al6 oms. Definition oue := esb aue oms.
Definition oj := mp aP aP (sub_ (tm jj) aPs). Definition oeps := aPs ++ [v 15; v 16]. Definition oep := esb jeps oeps. Definition ob6 := esb jb6 aPs. Definition o1 := mp aP aP (unit_ star aP).
Definition oM := path (turn (assoc om acB ain)) [post_ ok1 ain; post_ oep ain; one_l ain; o6].
Definition ofa := [aP; aQ; tm om; v 11; v 12; v 13; v 14; v 5; tm (cmp acB ain); tm bup'; pf oM].
Definition on1 : eq_ (K := name) := eqn aQ (v 5) (tm (cmp acB ain)) (tm bup') (v 17).
Definition ofat := v 18.
Definition oMj := path (esb jpsi aPs) [turn (one_r oj)].
Definition OSe : list (Ty name) := OS ++ [eqv (hom aP aP) (tm oj) (unit_ star aP); eqv (eq_ty oMj) (pf (pre_ oj oep)) (pf oMj); eq_ty on1; eqv (eq_ty oM) (pf (pre_ om on1)) (pf oM)].
Definition onR := path (assoc acB ain acn) [pre_ acB oci; turn ali].
Definition chO t (e e' : eq_ (K := name)) := ctm (ctx_of OSe) t (eqv (eq_ty e) (pf e) (pf e')).
Definition oaT := sub_ aat oms. Definition oeT := sub_ jet oeps.
Definition onp (i c : map_ (K := name)) : Tm name := let I_ := mpv 0 1 3 in let C_ := mpv 1 2 4 in let I1 := mp (v 0) (v 0) (unit_ star (v 0)) in let L := post_ (one_l I_) C_ in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty L) (pf L) (pf (path (assoc I1 I_ C_) [one_l (cmp I_ C_)])) [dom i; cod_ i; cod_ c; tm i; tm c].
Definition onC : Tm name := let m := om in let P e := post_ e acn in let ic := cmp ain acn in
  calc [(0, false, assoc m (cmp acB ain) acn); (0, true, pre_ m (assoc acB ain acn)); (2, false, assoc m acB ic); (3, false, assoc (cmp m acB) ain acn); (3, true, pre_ (cmp m acB) oci); (5, true, assoc m acB aup);
     (6, false, pre_ m ali); (7, false, assoc m bup' acn); (8, false, P o6); (9, true, oci); (10, true, ob6); (11, false, pre_ oj oci); (12, false, assoc oj ain acn); (10, false, one_l aup); (9, false, one_l ic); (15, false, assoc o1 ain acn)]
   [(10, 7, oue, (fun g s => path (turn (g 9)) [g 8; g 7]), rfl2 oue);
    (6, 7, pre_ m (turn ali), (fun g s => turn (g 6)), preT m ali);
    (5, 11, post_ ok1 aup, (fun g s => path (path (g 5) [s 1]) [turn (s 0); g 10]), oaT);
    (11, 14, post_ oep aup, (fun g s => path (turn (g 10)) [turn (g 13)]), oeT);
    (4, 13, P (post_ ok1 ain), (fun g s => path (g 3) [g 4; s 2; turn (g 11); turn (g 12)]), l7_ ok1 ain acn aup oci);
    (15, 14, pre_ o1 oci, (fun g s => path (g 14) [g 9; turn (g 13)]), LoopOverCover.un1 oci);
    (13, 16, P (post_ oep ain), (fun g s => path (g 12) [g 11; s 3; turn (s 5); turn (g 15)]), l7_ oep ain acn aup oci);
    (16, 9, P (one_l ain), (fun g s => path (g 15) [g 14]), onp ain acn);
    (4, 1, P (assoc m acB ain), (fun g s => path (g 3) [g 2; turn (g 1); turn (g 0)]), pn false m acB ain acn);
    (1, 4, P (turn (assoc m acB ain)), (fun g s => turn (s 8)), pstT (assoc m acB ain) acn);
    (1, 8, P oM, (fun g s => path (s 9) [s 4; s 6; s 7; g 8]), postN [turn (assoc m acB ain); post_ ok1 ain; post_ oep ain; one_l ain; o6] acn);
    (1, 8, P (pre_ m on1), (fun g s => s 10), po2 (pre_ m on1) oM ofat acn);
    (0, 7, pre_ m (P on1), (fun g s => path (turn (g 0)) [s 11; g 7]), prepo m on1 acn);
    (2, 6, pre_ m (pre_ acB oci), (fun g s => path (turn (g 2)) [g 4; g 5]), prpr false m acB oci);
    (0, 7, pre_ m onR, (fun g s => path (g 1) [s 13; s 1]), preN m [assoc acB ain acn; pre_ acB oci; turn ali])]
  (fun g s => s 12) (fun g s => s 14).
Definition onci := LoopOverCover.faith ol om olm (post_ on1 acn) onR onC.
Theorem OSe_ok : ok_ctx name T (ctx_of OSe). Proof. apply closed_sound. vmc. Qed.
Theorem inclusion_value : ok_tm name T (ctx_of OSe) onci (eqt_ (post_ on1 acn) onR). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions inclusion_value.
