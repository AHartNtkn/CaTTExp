(* An arrow of the base change is cocartesian when its image in E is a cocartesian arrow after a map T → T₀ (`cocartesian_over`). *)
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
Definition G0c := ctx_of (firstn 19 EXl).
Definition gRb := firstn 7 pP. Definition gLb := [v 5; jP; v 7].
Definition Lb := Lo n_st (v 5) jP (v 7). Definition Rb := at_head n_st s_form false 7 7 (sig_ix cocart_sig) (list_sub gRb).
Lemma EX_is : EX = instantiate G0c 7 (list_sub gRb) cocart_sig. Proof. vmr. Qed.
Definition nC x y : Ty name := eqv (hom (v 19) Lb) (comp (v 19) (v 25) (v 31) Lb x) y.
Definition nIx x y : Data name := d_ctx cocart_sig [] (d_ctx G0c [] (d_sub (list_sub gRb) (d_ty (nC x y) d_nil))).
Definition NX : Ctx name := instantiate G0c 7 (list_sub gRb) (ncx n_st n_cell Kernel.bare_same Kernel.multimap 7 cocart_sig 13).
Definition nL := place cocart_sig G0c (list_sub gRb) (one_sub n_st n_cell Kernel.bare_same Kernel.multimap 7 cocart_sig 13).
Lemma n_row x y : term_rows name T (n_st (mk_st s_nat true 7 0)) (nIx x y) = Some (mk_row [is_ctx cocart_sig; is_sub G0c (list_sub gRb) (Brep.take 7 cocart_sig)] (extend NX (subst_ty (nC x y) nL)) (nC x y)).
Proof. vmr. Qed.
Definition NXl : list (Ty name) := let fix go c := match c with empty => [] | extend a A => go a ++ [A] end in go NX.
Lemma NX_is : NX = ctx_of NXl. Proof. vmr. Qed.
Lemma NX_ok : ok_ctx name T NX. Proof. rewrite NX_is. apply closed_sound. vmc. Qed.
Definition NY := extend (extend NX (hom (v 25) Lb)) (hom (v 19) Lb).
Lemma nC_ok : ok_ctx name T NY * ok_ty name T NY (nC (v 37) (v 38)).
Proof.
  assert (w : ok_ctx name T (extend NY (nC (v 37) (v 38)))) by (change (extend NY (nC (v 37) (v 38))) with (ctx_of (NXl ++ [hom (v 25) Lb; hom (v 19) Lb; nC (v 37) (v 38)])); apply closed_sound; vmc).
  inversion w; now split.
Qed.
Definition Tl := Row 0 19 ++ Row 25 6. Definition One := map (fun i => sub_lookup nL i) (seq 0 37).
Lemma nL_is : nL = list_sub One. Proof. vmr. Qed.
Lemma One_ok : ok_sub name T EX (list_sub One) NX. Proof. rewrite NX_is. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma Tl_ok : ok_sub name T NX (list_sub Tl) EX * ok_sub name T NX (list_sub (Row 0 25)) EX. Proof. split; unfold EX; apply (args_known _ _ []); [vmc|exact tt|vmc|exact tt]. Qed.
Lemma prem_ok : ok_all name T [is_ctx cocart_sig; is_sub G0c (list_sub gRb) (Brep.take 7 cocart_sig)].
Proof.
  assert (a : ok_ctx name T cocart_sig) by (apply closed_sound; vmc). assert (b : ok_ctx name T G0c) by (apply closed_sound; vmc).
  assert (c : ok_sub name T G0c (list_sub gRb) (Brep.take 7 cocart_sig)) by (change (Brep.take 7 cocart_sig) with (ctx_of (map (fun i => match lookup cocart_sig i with Some A => A | None => @star name end) (seq 0 7))); apply (args_known _ _ []); [vmc|exact tt]).
  apply ok_and; [now constructor|]. apply ok_and; [now constructor|constructor].
Qed.
(* the lift of a factorisation, W → L, over the problem *)
Definition Z4l := firstn 19 EXl ++ map (fun i => subst_ty (match lookup out_sig i with Some A => A | None => @star name end) (list_sub (gLb ++ Row 19 4))) (seq 3 4).
Definition lftb := last_lift n_st 3 out_sig gLb (Row 19 4).
Lemma Z4_ok : ok_ctx name T (ctx_of Z4l) * ok_tm name T (ctx_of Z4l) lftb (hom (v 19) Lb). Proof. split; [apply closed_sound; vmc|apply ctm_sound; vmc]. Qed.
Lemma Z4_w : nth 22 Z4l star = fW. Proof. vmr. Qed.
Definition ph w := subst_tm lftb (list_sub (Row 0 22 ++ [w])).
Lemma ph_ok w : ok_tm name T EX w fW -> ok_tm name T EX (ph w) (hom (v 19) Lb).
Proof.
  intros h. assert (o : ok_sub name T EX (list_sub (Row 0 22)) (ctx_of (firstn 22 Z4l))) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
  refine (puts _ (ctx_of Z4l) _ _ _ _ (fst Z4_ok) _ (snd Z4_ok) eq_refl). change (ctx_of Z4l) with (extend (ctx_of (firstn 22 Z4l)) (nth 22 Z4l star)). refine (more_ok _ _ _ _ _ _ o h _). vmr.
Qed.
Lemma tm_list (A : Tm name) (l : list (Tm name)) (s : Sub name) : tm_in (length l) A = true -> subst_tm (subst_tm A (list_sub l)) s = subst_tm A (list_sub (map (fun t => subst_tm t s) l)).
Proof. intros h. rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len; exact h). now rewrite compose_list. Qed.
Lemma row_id n (t : Tm name) : list_sub (Row 0 n) = ids n -> subst_tm t (list_sub (Row 0 n)) = t. Proof. intros ->. exact (proj1 (proj2 (subst_ids n)) t). Qed.
(* (nat) at C := (h ; F(τ) ≡ F(σ)), for any map F of the entries of the problem into L *)
Theorem natural_any F : ok_tm name T EX F (hom (v 19) Lb) -> forall D s, ok_sub name T D s NX -> {t : Tm name & ok_tm name T D t (subst_ty (nC (subst_tm F (list_sub Tl)) F) s)}.
Proof.
  intros dF D s os. pose proof (tm_scope name T _ _ _ dF) as sF0. change (tm_in 25 F = true) in sF0. set (Ft := subst_tm F (list_sub Tl)).
  assert (fr : subst_tm F (list_sub (Row 0 25)) = F) by exact (row_id 25 F eq_refl).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok (fst Tl_ok) dF) as a. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok (snd Tl_ok) dF) as b. rewrite fr in b.
  assert (o : ok_sub name T NX (list_sub (Row 0 37)) NX) by (clear; rewrite NX_is; apply (args_known _ _ []); [vmc|exact tt]).
  change (ok_tm name T NX Ft (hom (v 25) Lb)) in a. change (ok_tm name T NX F (hom (v 19) Lb)) in b.
  pose proof (more_ok _ _ _ _ (hom (v 19) Lb) _ (more_ok _ _ _ _ (hom (v 25) Lb) _ o a eq_refl) b eq_refl) as o2.
  pose proof (ty_subst name T _ _ _ o2 (ctx_scope name T _ (fst nC_ok)) _ (snd nC_ok)) as t.
  assert (e : subst_ty (nC (v 37) (v 38)) (list_sub ((Row 0 37 ++ [Ft]) ++ [F])) = nC Ft F) by (clear; generalize Ft; intros; vmr). rewrite e in t.
  assert (e1 : subst_ty (nC Ft F) nL = eqv (hom (v 19) Lb) (comp (v 19) (v 19) (unit_ star (v 19)) Lb F) F).
  { transitivity (eqv (hom (v 19) Lb) (comp (v 19) (v 19) (unit_ star (v 19)) Lb (subst_tm Ft nL)) (subst_tm F nL)); [clear; generalize Ft; intros; vmr|].
    assert (x : subst_tm Ft nL = F) by (unfold Ft; rewrite tm_list by exact sF0; transitivity (subst_tm F (list_sub (Row 0 25))); [clear; f_equal; vmr|exact fr]).
    assert (y : subst_tm F nL = F) by (rewrite <- fr at 1; rewrite tm_list by exact sF0; transitivity (subst_tm F (list_sub (Row 0 25))); [clear; f_equal; vmr|exact fr]).
    now rewrite x, y. }
  assert (u : ok_tm name T NX (unit_l n_cell (v 19) Lb F) (subst_ty (nC Ft F) nL)).
  { rewrite e1. assert (o0 : ok_sub name T NX (list_sub [v 19; Lb]) (ctx_of [star; star])) by (clear; rewrite NX_is; apply (args_known _ _ []); [vmc|exact tt]).
    pose proof (more_ok _ _ _ _ (ob 0 1) _ o0 b eq_refl) as o1.
    assert (g : ok_ctx name T (ctx_of [star; star; ob 0 1]) * ok_tm name T (ctx_of [star; star; ob 0 1]) (unit_l n_cell (v 0) (v 1) (v 2)) (eqv (ob 0 1) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) (v 2))) by (clear; split; [apply closed_sound; vmc|apply ctm_sound; vmc]).
    refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ (fst g) o1 (snd g)) _). clear. vmr. }
  pose proof (typed_type name T _ _ _ NX_ok u) as t1.
  pose proof (n_row Ft F) as row. eexists. eapply (CellsTyped.by_row T); [exact row|..]; cbn [arity result premises].
  - exact (wk_ty T _ _ _ NX_ok t).
  - exact (ok_extend name T _ _ NX_ok t1).
  - exact prem_ok.
  - refine (ok_snoc name T _ _ _ _ _ os _); exact (Kernel.kernel_subst _ _ _ _ _ _ _ NX_ok os u).
  - apply (proj1 unused). pose proof (ty_scope name T _ _ t) as q. rewrite <- (sub_length T _ _ _ os) in q. exact q.
Qed.
