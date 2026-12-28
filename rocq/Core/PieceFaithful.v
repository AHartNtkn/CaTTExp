(* Cells into L out of one piece are determined by their composite with can.

   [respects]          φ of Core/PieceEquations.v respects cells α ≡ α′ (by induction)
   [unique_in_piece]   two cells [e, k, c] ; in ≡ y with the same composite with can are equal *)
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
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceUnique.
(* 2. φ respects cells α ≡ α' *)
Lemma UM2x_ok : ok_ctx name T (extend (motive_ctx UP2 (eq_ty aal) (v 16)) UM2). Proof. apply closed_sound. vmc. Qed.
Lemma UM2_ok : ok_ty name T (motive_ctx UP2 (eq_ty aal) (v 16)) UM2. Proof. pose proof UM2x_ok as x. inversion x. assumption. Qed.
Lemma UP2_ok : ok_ctx name T UP2. Proof. apply closed_sound. vmc. Qed.
Lemma a16_ok : ok_tm name T UP2 (v 16) (eq_ty aal). Proof. apply ctm_sound. vmc. Qed.
Lemma o16_ok : ok_ty name T UP2 (eq_ty aal). Proof. assert (x : ok_ctx name T (extend UP2 (eq_ty aal))) by (apply closed_sound; vmc). inversion x. assumption. Qed.
Definition ur2 := refl_ n_cell (eqv (ob 11 5) ax (v 15)) (sub_ (pf aphi) (Row 0 17)).
Lemma ur2_ok : ok_tm name T UP2 ur2 (at_refl n_cell UP2 (eq_ty aal) (v 16) UM2). Proof. apply ctm_sound. vmc. Qed.
Theorem respects : forall G s a q, ok_sub name T G s UP2 -> ok_tm name T G a (subst_ty (eq_ty aal) s) -> ok_tm name T G q (eqv (subst_ty (eq_ty aal) s) (subst_tm (v 16) s) a) ->
  ok_tm name T G (InductionEvery.J n_cell UP2 (eq_ty aal) (v 16) UM2 s (subst_tm ur2 s) a q) (subst_ty UM2 (sub_extend (sub_extend s a) q)).
Proof.
  intros G s y g hs hy hg. refine (ind_rule UP2 (eq_ty aal) (v 16) UM2 UP2_ok o16_ok a16_ok eq_refl UM2_ok eq_refl eq_refl G s _ y g hs _ hy hg).
  exact (Kernel.kernel_subst _ _ UP2 G _ _ _ UP2_ok hs ur2_ok).
Qed.
(* 3. two cells ax ≡ y with the same composite with can. 0-15 of UP, 16 y, 17 18 the cells, 19 *)
Definition Xe (k : nat) := eqn (v 0) (v 1) (v 2) (v 4) (v k).
Definition D13 : list (Ty name) := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 2) (v 4); eqv (eqv (ob 0 1) (v 2) (v 4)) (v 6) (v 7);
    eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4);
    eqv (eqv (ob 0 1) (v 3) (v 4)) (pf (path (turn (e 2 3 5)) [e 2 4 6])) (v 9);
    eqv (eqv (ob 0 1) (v 3) (v 4)) (pf (path (turn (e 2 3 5)) [e 2 4 7])) (v 10)].
Definition c13 := under D13 (eqv (ob 0 1) (v 3) (v 4)) (v 9) (v 10) (Row 0 13).
Lemma c13_ok : ok_ctx name T (ctx_of D13) * ok_tm name T (ctx_of D13) c13 (eqv (eqv (ob 0 1) (v 3) (v 4)) (v 9) (v 10)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition uG k := uback (uq (v 16) (v k)).
Definition UNl := UPl ++ [ob 11 5; eqv (ob 11 5) ax (v 16); eqv (ob 11 5) ax (v 16); eqv (eq_ty (uG 17)) (pf (uG 17)) (pf (uG 18))]. Definition UN := ctx_of UNl.
Lemma UN_ok : ok_ctx name T UN. Proof. apply closed_sound. vmc. Qed.
Definition s15 := list_sub (Row 0 16).
Definition eta k := InductionEvery.J n_cell UP (ob 11 5) ax UM s15 (subst_tm ud s15) (v 16) (v k).
Definition s2_ := list_sub (Row 0 15 ++ [v 16; pf (uG 17)]).
Definition rsp := InductionEvery.J n_cell UP2 (eq_ty aal) (v 16) UM2 s2_ (subst_tm ur2 s2_) (pf (uG 18)) (v 19).
Definition pe_ := uphi ax (pf (uback urf)). Definition pk k := uphi (v 16) (pf (uG k)).
Definition a13 := [v 11; v 5; lhs pe_; ax; v 16; pf pe_; pf (pk 17); pf (pk 18); rsp; v 17; v 18; eta 17; eta 18].
Lemma s15_ok : ok_sub name T UN s15 UP. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma eta17 : ok_tm name T UN (eta 17) (typ (ctx_of D13) 11 a13).
Proof. refine (ok_as _ _ _ _ (unique_eta UN s15 (v 16) (v 17) s15_ok _ _) _); [apply ctm_sound; vmc|apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
Lemma eta18 : ok_tm name T UN (eta 18) (typ (ctx_of D13) 12 a13).
Proof. refine (ok_as _ _ _ _ (unique_eta UN s15 (v 16) (v 18) s15_ok _ _) _); [apply ctm_sound; vmc|apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
Lemma s2_ok : ok_sub name T UN s2_ UP2. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma rsp_ok : ok_tm name T UN rsp (typ (ctx_of D13) 8 a13).
Proof. refine (ok_as _ _ _ _ (respects UN s2_ (pf (uG 18)) (v 19) s2_ok _ _) _); [apply ctm_sound; vmc|apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
(* φ at y and α *)
Lemma phi_at y a : ok_sub name T UN (list_sub (Row 0 15 ++ [y; a])) (ctx_of UF) -> ok_tm name T UN (pf (uphi y a)) (subst_ty (eqv (ob 11 5) (tm (cmp ax0 ain)) (v 15)) (list_sub (Row 0 15 ++ [y; a]))).
Proof. intro h. exact (Kernel.kernel_subst _ _ _ UN _ _ _ UF_ok h same_in_piece). Qed.
Lemma pe_ok : ok_tm name T UN (pf pe_) (typ (ctx_of D13) 5 a13).
Proof. refine (ok_as _ _ _ _ (phi_at _ _ _) _); [apply (args_known _ _ []); [vmc|exact tt]|vm_compute; reflexivity]. Qed.
Lemma pk17 : ok_tm name T UN (pf (pk 17)) (typ (ctx_of D13) 6 a13).
Proof. refine (ok_as _ _ _ _ (phi_at _ _ _) _); [apply (args_known _ _ []); [vmc|exact tt]|vm_compute; reflexivity]. Qed.
Lemma pk18 : ok_tm name T UN (pf (pk 18)) (typ (ctx_of D13) 7 a13).
Proof. refine (ok_as _ _ _ _ (phi_at _ _ _) _); [apply (args_known _ _ []); [vmc|exact tt]|vm_compute; reflexivity]. Qed.
Lemma a13_ok : ok_sub name T UN (list_sub a13) (ctx_of D13).
Proof. apply (args_known _ _ [5; 6; 7; 8; 11; 12]); [vmc|exact (pe_ok, (pk17, (pk18, (rsp_ok, (eta17, (eta18, tt))))))]. Qed.
Theorem unique_in_piece : ok_tm name T UN (sub_ c13 a13) (eqv (eqv (ob 11 5) ax (v 16)) (v 17) (v 18)).
Proof. refine (put _ _ _ _ _ _ (fst c13_ok) a13_ok (snd c13_ok) _). vm_compute. reflexivity. Qed.
Print Assumptions unique_in_piece.
