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
From CaTTExp Require Import Core.BaseChange.ThirdValue Core.CircleLoops Core.CellsByPoints Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit.
From CaTTExp Require Import Core.PointIsLift.
Definition Pj2v := sub_extend (sub_extend (list_sub (Row 0 14)) (v 14)) (v 15).
Lemma PhJ_ok : ok_tm name T Pj2 (PhJ (v 14) (v 15)) Mot.
Proof.
  refine (ok_as _ _ _ _ (ind_rule Pj cTy cSt Mot Pj_ok _ cSt_ok eq_refl Mot_ok eq_refl eq_refl Pj2 _ _ _ _ _ _ _ _) _).
  - pose proof Pj2_ok as w. inversion w as [|? ? w1 ?]; subst. now inversion w1.
  - apply (args_known _ _ []); [vmc|exact tt].
  - assert (e : list_sub (Row 0 14) = ids (len Pj)) by (vm_compute; reflexivity). rewrite e, (proj1 (subst_ids (len Pj))).
    exact (weak1 (extend Pj cTy) (eqv cTy cSt (v 14)) _ _ (ctx_tail _ _ Pj2_ok) (weak1 Pj cTy _ _ Pj_ok bse_ok)).
  - apply ctm_sound. vmc.
  - apply ctm_sound. vmc.
  - assert (e : list_sub (Row 0 14) = ids (len Pj)) by (vm_compute; reflexivity). unfold same_ty. rewrite e.
    assert (g : subst_ty Mot (sub_extend (sub_extend (ids (len Pj)) (v 14)) (v 15)) = Mot) by exact (proj1 (subst_ids 16) Mot). rewrite g. vmc.
Qed.
Lemma eqv_ends G t A x y : ok_ctx name T G -> ok_tm name T G t (eqv A x y) -> ok_tm name T G x A * ok_tm name T G y A.
Proof. intros w d. pose proof (typed_type name T _ _ _ w d) as t0. inversion t0; subst. split; assumption. Qed.
(* the corrected cell: 14 c, 15 K : c ≡ the composite given by f *)
Definition Pk := extend (extend Pj cTy) (eqv cTy (v 14) cSt).
Lemma Pk_ok : ok_ctx name T Pk. Proof. apply closed_sound. vmc. Qed.
Definition K1_ d := ct5 cSt cSt (v 14) d (csp (v 8) (v 1) (lhs (hcs cSt)) (rhs (hcs cSt)) (v 14) cSt (v 15)).
Definition K1b := at_last (extend (extend Pj cTy) (eqv cTy (v 14) cSt)) (K1_ (v 16)) dlt.
(* x ≡ x′ by d and c ≡ x by k: (d · k⁻¹)⁻¹ · d ≡ k. 0 1 objects, 2 3 maps, 4 x, 5 x′, 6 d, 7 c, 8 k : c ≡ x′ *)
Definition Dk3 : list (Ty name) := let H := eqv (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; H; H; eqv H (v 4) (v 5); H; eqv H (v 7) (v 5)].
Definition tk3 := let t x y z p q := ct3' (v 0) (v 1) (v 2) (v 3) x y z p q in t (v 7) (v 4) (v 5) (csp (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (t (v 4) (v 5) (v 7) (v 6) (csp (v 0) (v 1) (v 2) (v 3) (v 7) (v 5) (v 8)))) (v 6).
Definition k3_ := let H := eqv (ob 0 1) (v 2) (v 3) in under Dk3 (eqv H (v 7) (v 5)) tk3 (v 8) (Row 0 9).
Lemma Dk3_ok : ok_ctx name T (ctx_of Dk3). Proof. apply closed_sound. vmc. Qed.
Lemma k3_ok : ok_tm name T (ctx_of Dk3) k3_ (eqv (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 7) (v 5)) tk3 (v 8)). Proof. apply ctm_sound. vmc. Qed.
Definition ak3 d := [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); cSt; cSt; d; v 14; v 15].
Lemma up2 t A : ok_tm name T Pj t A -> ok_tm name T Pk t A.
Proof. intros d. pose proof (ctx_tail _ _ Pk_ok) as w. exact (weak1 (extend Pj cTy) _ _ _ w (weak1 Pj cTy _ _ Pj_ok d)). Qed.
Lemma dltk : ok_tm name T Pk dlt (eqv cTy cSt cSt). Proof. exact (up2 _ _ dlt_ok). Qed.
Lemma ak3_ok d : ok_tm name T Pk d (eqv cTy cSt cSt) -> ok_sub name T Pk (list_sub (ak3 d)) (ctx_of Dk3).
Proof. intros dd. apply (args_known _ _ [6]); [vmc|]. split; [exact dd|exact tt]. Qed.
(* over a generic loop d *)
Definition Pkd := extend Pk (eqv cTy cSt cSt).
Lemma Pkd_ok : ok_ctx name T Pkd. Proof. apply closed_sound. vmc. Qed.
Lemma K1d_ok : ok_tm name T Pkd (K1_ (v 16)) (eqv cTy cSt (v 14)). Proof. apply ctm_sound. vmc. Qed.
Lemma K1_ok : ok_tm name T Pk K1b (eqv cTy cSt (v 14)).
Proof. exact (put_last Pk _ dlt (K1_ (v 16)) _ _ Pk_ok dltk Pkd_ok K1d_ok ltac:(vm_compute; reflexivity)). Qed.
(* the third value of the corrected cell is the given condition *)
Definition sPk := Row 0 15 ++ [K1b].
Lemma sPk_ok : ok_sub name T Pk (list_sub sPk) Pj2. Proof. apply (args_known _ _ [15]); [vmc|]. split; [exact K1_ok|exact tt]. Qed.
Definition PhK := sub_ (PhJ (v 14) (v 15)) sPk.
Definition Tk1 := eqv (eqv cTy (v 14) cSt) (Phi (v 14) K1b) (ct5 (v 14) cSt cSt (csp' cSt (v 14) K1b) dlt).
Lemma PhK_ok : ok_tm name T Pk PhK Tk1.
Proof. refine (put _ _ _ _ _ _ Pj2_ok sPk_ok PhJ_ok _). vmc. Qed.
Definition kK := sub_ k3_ (ak3 dlt).
Definition Tk2 := eqv (eqv cTy (v 14) cSt) (ct5 (v 14) cSt cSt (csp' cSt (v 14) K1b) dlt) (v 15).
Lemma kK_ok : ok_tm name T Pk kK Tk2. Proof. refine (put _ _ _ _ _ _ Dk3_ok (ak3_ok dlt dltk) k3_ok _). vmc. Qed.
Definition Dt4 : list (Ty name) := let H := eqv (ob 0 1) (v 2) (v 3) in let Q := eqv H (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; H; H; Q; Q; Q; eqv Q (v 6) (v 7); eqv Q (v 7) (v 8)].
Definition t4_ := let H := eqv (ob 0 1) (v 2) (v 3) in under Dt4 (eqv H (v 4) (v 5)) (v 6) (v 8) (Row 0 11).
Lemma Dt4_ok : ok_ctx name T (ctx_of Dt4). Proof. apply closed_sound. vmc. Qed.
Lemma t4_ok : ok_tm name T (ctx_of Dt4) t4_ (eqv (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 6) (v 8)). Proof. apply ctm_sound. vmc. Qed.
Definition K1 := csp' cSt (v 14) K1b.
Definition third := sub_ t4_ [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); v 14; cSt; Phi (v 14) K1b; ct5 (v 14) cSt cSt K1 dlt; v 15; PhK; kK].
Theorem third_ok : ok_tm name T Pk third (eqv (eqv cTy (v 14) cSt) (Phi (v 14) K1b) (v 15)).
Proof.
  refine (put _ _ _ _ _ _ Dt4_ok _ t4_ok _); [|vmc].
  destruct (eqv_ends _ _ _ _ _ Pk_ok PhK_ok) as [dp dc].
  apply (args_known _ _ [6; 7; 9; 10]); [vmc|]. split; [exact dp|split; [exact dc|split; [exact PhK_ok|split; [exact kK_ok|exact tt]]]].
Qed.
