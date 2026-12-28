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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow.
(* With any such calculation Ph, the condition of the point can be chosen so that the calculation gives any wanted cell *)
Section Third.
Context (Ph : Tm name) (hPh : ok_tm name T (ctx_of PIe) Ph (eqt_ hc hsl)).
Definition Phi_ c Kb := subst_tm Ph (list_sub (jm c (csp' cSt c Kb))).
Definition dlt_ := Phi_ cSt rfc0.
Lemma jm1_ok : ok_sub name T Pj2 (list_sub (jm (v 14) (csp' cSt (v 14) (v 15)))) (ctx_of PIe). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma jm0_ok : ok_sub name T Pj (list_sub (jm cSt (csp' cSt cSt rfc0))) (ctx_of PIe). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma Phi1_ok : ok_tm name T Pj2 (Phi_ (v 14) (v 15)) (eqv cTy (v 14) cSt). Proof. refine (puts _ _ _ _ _ _ PIe_ok jm1_ok hPh _). vmr. Qed.
Lemma dlt__ok : ok_tm name T Pj dlt_ (eqv cTy cSt cSt). Proof. refine (puts _ _ _ _ _ _ PIe_ok jm0_ok hPh _). vmr. Qed.
Definition ct_ d := ct5 (v 14) cSt cSt (csp' cSt (v 14) (v 15)) d.
Definition Mot_ := eqv (eqv cTy (v 14) cSt) (Phi_ (v 14) (v 15)) (ct_ dlt_).
Lemma dl2 : ok_tm name T Pj2 dlt_ (eqv cTy cSt cSt).
Proof. pose proof (ctx_tail _ _ Pj2_ok) as w. exact (weak1 (extend Pj cTy) _ _ _ w (weak1 Pj cTy _ _ Pj_ok dlt__ok)). Qed.
Definition Pj3 := extend Pj2 (eqv cTy cSt cSt).
Lemma Pj3_ok : ok_ctx name T Pj3. Proof. apply closed_sound. vmc. Qed.
Lemma ct3_ok : ok_tm name T Pj3 (ct_ (v 16)) (eqv cTy (v 14) cSt). Proof. apply ctm_sound. vmc. Qed.
Definition MM p d := eqv (eqv cTy (v 14) cSt) p (ct_ d).
Lemma MM_ok p d : ok_tm name T Pj2 p (eqv cTy (v 14) cSt) -> ok_tm name T Pj2 d (eqv cTy cSt cSt) -> ok_ty name T Pj2 (MM p d).
Proof.
  intros dp dd. unfold MM. apply ok_eqv; [exact (typed_type name T _ _ _ Pj2_ok dp)|exact dp|]. pose proof (put_last Pj2 _ d (ct_ (v 16)) _ (eqv cTy (v 14) cSt) Pj2_ok dd Pj3_ok ct3_ok ltac:(vm_compute; reflexivity)) as h.
  assert (e : at_last Pj2 (ct_ (v 16)) d = ct_ d) by (clear; vm_compute; reflexivity). now rewrite e in h.
Qed.
Lemma P_at s r : sub_len s = 16 -> subst_tm (subst_tm Ph s) r = subst_tm Ph (compose s r).
Proof. intros e. rewrite (proj1 (proj2 Syntax.assoc)); [reflexivity|]. rewrite e. exact (tm_scope name T (ctx_of PIe) _ _ hPh). Qed.
Definition Sr := sub_extend (sub_extend (ids 14) cSt) rfc0.
Lemma MM_refl p d : subst_ty (MM p d) Sr = eqv (eqv cTy cSt cSt) (subst_tm p Sr) (ct5 cSt cSt cSt (csp' cSt cSt rfc0) (subst_tm d Sr)). Proof. vm_compute. reflexivity. Qed.
Lemma at_r : at_refl n_cell Pj cTy cSt (MM (Phi_ (v 14) (v 15)) dlt_) = eqv (eqv cTy cSt cSt) dlt_ (ct5 cSt cSt cSt (csp' cSt cSt rfc0) dlt_).
Proof.
  change (at_refl n_cell Pj cTy cSt (MM (Phi_ (v 14) (v 15)) dlt_)) with (subst_ty (MM (Phi_ (v 14) (v 15)) dlt_) Sr). rewrite MM_refl. unfold dlt_, Phi_. rewrite !P_at by (vm_compute; reflexivity).
  assert (e1 : compose (list_sub (jm (v 14) (csp' cSt (v 14) (v 15)))) Sr = list_sub (jm cSt (csp' cSt cSt rfc0))) by (vm_compute; reflexivity).
  assert (e2 : compose (list_sub (jm cSt (csp' cSt cSt rfc0))) Sr = list_sub (jm cSt (csp' cSt cSt rfc0))) by (vm_compute; reflexivity). now rewrite e1, e2.
Qed.
Definition bse_ := sub_ bse0 (abse dlt_).
Lemma bse_at d : subst_ty (eqv (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 6) tbse) (list_sub (abse d)) = eqv (eqv cTy cSt cSt) d (ct5 cSt cSt cSt (csp' cSt cSt rfc0) d). Proof. vm_compute. reflexivity. Qed.
Lemma bse__ok : ok_tm name T Pj bse_ (at_refl n_cell Pj cTy cSt (MM (Phi_ (v 14) (v 15)) dlt_)).
Proof. rewrite at_r. exact (puts _ _ _ _ _ _ Dbse_ok (abse_ok dlt_ dlt__ok) bse0_ok (bse_at dlt_)). Qed.
Definition PhJ_ := InductionEvery.J n_cell Pj cTy cSt (MM (Phi_ (v 14) (v 15)) dlt_) (list_sub (Row 0 14)) bse_ (v 14) (v 15).
Lemma PhJ__ok : ok_tm name T Pj2 PhJ_ (MM (Phi_ (v 14) (v 15)) dlt_).
Proof.
  assert (e : list_sub (Row 0 14) = ids (len Pj)) by (vm_compute; reflexivity).
  refine (ok_eq _ _ _ _ (ind_rule Pj cTy cSt (MM (Phi_ (v 14) (v 15)) dlt_) Pj_ok _ cSt_ok eq_refl (MM_ok _ _ Phi1_ok dl2) eq_refl eq_refl Pj2 (list_sub (Row 0 14)) bse_ (v 14) (v 15) _ _ _ _) _).
  - pose proof Pj2_ok as w. inversion w as [|? ? w1 ?]; subst. now inversion w1.
  - apply (args_known _ _ []); [vmc|exact tt].
  - rewrite e, (proj1 (subst_ids (len Pj))). exact (weak1 (extend Pj cTy) (eqv cTy cSt (v 14)) _ _ (ctx_tail _ _ Pj2_ok) (weak1 Pj cTy _ _ Pj_ok bse__ok)).
  - apply ctm_sound. vmc.
  - apply ctm_sound. vmc.
  - rewrite e. exact (proj1 (subst_ids 16) _).
Qed.
Lemma dltk_ : ok_tm name T Pk dlt_ (eqv cTy cSt cSt). Proof. exact (up2 _ _ dlt__ok). Qed.
Definition K1b_ := at_last (extend (extend Pj cTy) (eqv cTy (v 14) cSt)) (K1_ (v 16)) dlt_.
Lemma K1b__ok : ok_tm name T Pk K1b_ (eqv cTy cSt (v 14)). Proof. exact (put_last Pk _ dlt_ (K1_ (v 16)) _ _ Pk_ok dltk_ Pkd_ok K1d_ok ltac:(vm_compute; reflexivity)). Qed.
Lemma sPk_ k : ok_tm name T Pk k (eqv cTy cSt (v 14)) -> ok_sub name T Pk (list_sub (Row 0 15 ++ [k])) Pj2. Proof. intros d. apply (args_known _ _ [15]); [vmc|]. split; [refine (ok_eq _ _ _ _ d _); vmr|exact tt]. Qed.
Lemma MM_k p d k : subst_ty (MM p d) (list_sub (Row 0 15 ++ [k])) = eqv (eqv cTy (v 14) cSt) (subst_tm p (list_sub (Row 0 15 ++ [k]))) (ct5 (v 14) cSt cSt (csp' cSt (v 14) k) (subst_tm d (list_sub (Row 0 15 ++ [k])))). Proof. vm_compute. reflexivity. Qed.
Lemma MM_K k : subst_ty (MM (Phi_ (v 14) (v 15)) dlt_) (list_sub (Row 0 15 ++ [k])) = eqv (eqv cTy (v 14) cSt) (Phi_ (v 14) k) (ct5 (v 14) cSt cSt (csp' cSt (v 14) k) dlt_).
Proof.
  rewrite MM_k. unfold dlt_, Phi_. rewrite !P_at by (vm_compute; reflexivity).
  assert (e1 : compose (list_sub (jm (v 14) (csp' cSt (v 14) (v 15)))) (list_sub (Row 0 15 ++ [k])) = list_sub (jm (v 14) (csp' cSt (v 14) k))) by (vm_compute; reflexivity).
  assert (e2 : compose (list_sub (jm cSt (csp' cSt cSt rfc0))) (list_sub (Row 0 15 ++ [k])) = list_sub (jm cSt (csp' cSt cSt rfc0))) by (vm_compute; reflexivity). now rewrite e1, e2.
Qed.
Definition PhK_ := sub_ PhJ_ (Row 0 15 ++ [K1b_]).
Lemma PhK__ok : ok_tm name T Pk PhK_ (eqv (eqv cTy (v 14) cSt) (Phi_ (v 14) K1b_) (ct5 (v 14) cSt cSt (csp' cSt (v 14) K1b_) dlt_)).
Proof. exact (puts _ _ _ _ _ _ Pj2_ok (sPk_ _ K1b__ok) PhJ__ok (MM_K _)). Qed.
Definition kK_ := sub_ k3_ (ak3 dlt_).
Lemma kK_at d : subst_ty (eqv (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 7) (v 5)) tk3 (v 8)) (list_sub (ak3 d)) = eqv (eqv cTy (v 14) cSt) (ct5 (v 14) cSt cSt (csp' cSt (v 14) (at_last (extend (extend Pj cTy) (eqv cTy (v 14) cSt)) (K1_ (v 16)) d)) d) (v 15). Proof. vm_compute. reflexivity. Qed.
Lemma kK__ok : ok_tm name T Pk kK_ (eqv (eqv cTy (v 14) cSt) (ct5 (v 14) cSt cSt (csp' cSt (v 14) K1b_) dlt_) (v 15)). Proof. exact (puts _ _ _ _ _ _ Dk3_ok (ak3_ok dlt_ dltk_) k3_ok (kK_at dlt_)). Qed.
Lemma t4_at a b c d e : let A := eqv (eqv cTy (v 14) cSt) in ok_tm name T Pk a (eqv cTy (v 14) cSt) -> ok_tm name T Pk b (eqv cTy (v 14) cSt) -> ok_tm name T Pk c (eqv cTy (v 14) cSt) -> ok_tm name T Pk d (A a b) -> ok_tm name T Pk e (A b c) ->
  ok_tm name T Pk (sub_ t4_ [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); v 14; cSt; a; b; c; d; e]) (A a c).
Proof. intros A ha hb hc_ hd he. refine (puts _ _ _ _ _ _ Dt4_ok _ t4_ok _); [|vmr]. apply (args_known _ _ [6; 7; 8; 9; 10]); [vmc|].
  refine (ok_eq _ _ _ _ ha _, (ok_eq _ _ _ _ hb _, (ok_eq _ _ _ _ hc_ _, (ok_eq _ _ _ _ hd _, (ok_eq _ _ _ _ he _, tt))))); vmr. Qed.
Definition third_ := sub_ t4_ [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); v 14; cSt; Phi_ (v 14) K1b_; ct5 (v 14) cSt cSt (csp' cSt (v 14) K1b_) dlt_; v 15; PhK_; kK_].
Theorem third__ok : ok_tm name T Pk third_ (eqv (eqv cTy (v 14) cSt) (Phi_ (v 14) K1b_) (v 15)).
Proof. destruct (eqv_ends _ _ _ _ _ Pk_ok PhK__ok) as [dp dc]. apply t4_at; [exact dp|exact dc|apply ctm_sound; vmc|exact PhK__ok|exact kK__ok]. Qed.
End Third.
