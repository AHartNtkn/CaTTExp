(* Maps out of a family over a glued base, from maps on its pieces.

   Let S = B ⊔_A C, let p : E → S have the data of Fib(S), and let m : F → E. Over the pieces let there
   be f_B : E_{ι_B} → F and f_C : E_{ι_C} → F with f ; m ≡ up, and f_A over A with
   f_A ≡ b_j ; f_B and f_A ≡ b_k ; f_C that agree with the three cells to E (the context Kf of
   Core/GluedPoints.v).
     [glued_section]   there is sect : E → F with sect ; m ≡ 1_E

   Proof. The three maps are points of the structure Π of Core/PointLifts.v, with lifts β over ι_B,
   γ over ι_C and j ; β ≡ k ; γ over the cell of S. So Φ : S → Π has Φ ; x ≡ 1 ([push_section]), and
   [section_of] at y = p ; Φ gives sect. Notes: universality-from-last-structures.md §5. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.OverIdentity Core.Retraction Core.PointMorphisms Core.PullLifts Core.PointTransport Core.PointLifts Core.PushMaps Core.FamilySections Core.GluedPoints.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. The map S → Π and the section, over Kg: with the squares along j and k as entries *)
Definition kapt := sub_ (pf kap) rKK. Definition KKt := sub_ kkS rKK.
Definition aGs := [kA; kB; kC; v 3; v 4; PiS; beta_; gam_; gQ 8; pf (lkk sgB); pf (lkk sgC); kapt; KKt].
Definition Phit := sub_ Phi aGs. Definition sigt := sub_ (pf sig_) aGs.
Definition mxP := mp PiS Sp (gQ 8). Definition mpS := mp (v 5) Sp (v 6).
Definition over_1 (f : Tm name) := eqv (hom Sp Sp) (comp Sp PiS f Sp (gQ 8)) (unit_ star Sp).
Lemma aGs_ok : ok_sub name T Kg (list_sub aGs) Gs.
Proof.
  destruct lifts_ok as [[_ [b b']] [c c']].
  assert (k : ok_tm name T (ctx_of kkD) (pf kap) (eq_ty kap)) by (apply ctm_sound; vmc).
  assert (s : ok_tm name T (ctx_of kkD) kkS (eqv (eq_ty kkN) (pf kkN) (v 12))) by (apply ctm_sound; vmc).
  apply (args_known _ _ [6; 7; 9; 10; 11; 12]); [vmc|]. refine (_, (_, (_, (_, (_, (_, tt)))))).
  - refine (ok_as _ _ _ _ b _). vmc.
  - refine (ok_as _ _ _ _ c _). vmc.
  - refine (ok_as _ _ _ _ b' _). vmc.
  - refine (ok_as _ _ _ _ c' _). vmc.
  - refine (put _ _ _ _ _ _ kkD_ok rKK_ok k _). vmc.
  - refine (put _ _ _ _ _ _ kkD_ok rKK_ok s _). vmc.
Qed.
Lemma Phit_ok : (ok_tm name T Kg Phit (hom Sp PiS) * ok_tm name T Kg sigt (over_1 Phit))%type.
Proof.
  destruct push_section as [[w f] s]. split; [refine (put _ _ _ _ _ _ w aGs_ok f _); vmc|refine (put _ _ _ _ _ _ w aGs_ok s _); vmc].
Qed.
(* 2. The squares, from Core/PointTransport.v: Φ over Kf *)
Definition sq4 := Row 0 25 ++ [sub_ SQt l_B; sub_ SUt l_B; sub_ SQt l_C; sub_ SUt l_C].
Definition Phi_ := sub_ Phit sq4. Definition sig_1 := sub_ sigt sq4.
Lemma l_B_ok : ok_sub name T Kf (list_sub l_B) M2. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma l_C_ok : ok_sub name T Kf (list_sub l_C) M2. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma ids_Kf : ok_sub name T Kf (list_sub (Row 0 25)) Kf. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma sq4_ok : ok_sub name T Kf (list_sub sq4) Kg.
Proof.
  destruct square as [a b].
  pose proof (Kernel.kernel_subst _ _ M2 Kf _ _ _ M2_ok l_B_ok a) as aB. pose proof (Kernel.kernel_subst _ _ M2 Kf _ _ _ M2_ok l_B_ok b) as bB.
  pose proof (Kernel.kernel_subst _ _ M2 Kf _ _ _ M2_ok l_C_ok a) as aC. pose proof (Kernel.kernel_subst _ _ M2 Kf _ _ _ M2_ok l_C_ok b) as bC.
  unfold sq4, sub_. revert aB bB aC bC. generalize SUt. generalize SQt. intros q s aB bB aC bC.
  assert (e : forall x y z w : Tm name, list_sub (Row 0 25 ++ [x; y; z; w]) = sub_extend (sub_extend (sub_extend (sub_extend (list_sub (Row 0 25)) x) y) z) w) by reflexivity.
  rewrite e. unfold Kg. cbn [fold_left].
  assert (t1 : forall x : Tm name, subst_ty (typ M3 13 l_B) (list_sub (Row 0 25)) = subst_ty SQ_ty (list_sub l_B)) by (intros; vm_compute; reflexivity).
  assert (t2 : subst_ty (typ M3 14 (l_B ++ [v 25])) (sub_extend (list_sub (Row 0 25)) (subst_tm q (list_sub l_B))) = subst_ty (SU_ty q) (list_sub l_B)) by (vm_compute; reflexivity).
  assert (t3 : subst_ty (typ M3 13 l_C) (sub_extend (sub_extend (list_sub (Row 0 25)) (subst_tm q (list_sub l_B))) (subst_tm s (list_sub l_B))) = subst_ty SQ_ty (list_sub l_C)) by (vm_compute; reflexivity).
  assert (t4 : subst_ty (typ M3 14 (l_C ++ [v 27])) (sub_extend (sub_extend (sub_extend (list_sub (Row 0 25)) (subst_tm q (list_sub l_B))) (subst_tm s (list_sub l_B))) (subst_tm q (list_sub l_C))) = subst_ty (SU_ty q) (list_sub l_C)) by (vm_compute; reflexivity).
  constructor; [constructor; [constructor; [constructor; [exact ids_Kf|]|]|]|]; [rewrite (t1 q)|rewrite t2|rewrite t3|rewrite t4]; assumption.
Qed.
Lemma Phi_ok : (ok_tm name T Kf Phi_ (hom Sp PiS) * ok_tm name T Kf sig_1 (over_1 Phi_))%type.
Proof.
  destruct Phit_ok as [f s]. pose proof (Kernel.kernel_subst _ _ Kg Kf _ _ _ Kg_ok sq4_ok f) as f'. pose proof (Kernel.kernel_subst _ _ Kg Kf _ _ _ Kg_ok sq4_ok s) as s'.
  assert (c : forall x y z w t : Tm name, let l := list_sub (Row 0 25 ++ [x; y; z; w]) in (subst_ty (hom Sp PiS) l = hom Sp PiS) /\ (subst_ty (over_1 t) l = over_1 (subst_tm t l))) by (intros; split; vm_compute; reflexivity).
  destruct (c (sub_ SQt l_B) (sub_ SUt l_B) (sub_ SQt l_C) (sub_ SUt l_C) Phit) as [c1 c2]. split.
  - rewrite <- c1. exact f'.
  - unfold Phi_, sub_, sq4. rewrite <- c2. exact s'.
Qed.
(* 3. The section, for any Φ with Φ ; x ≡ 1 *)
Definition Kz := extend (extend Kf (hom Sp PiS)) (over_1 (v 25)).
Definition mPhi := mp Sp PiS (v 25).
Definition phit := path (turn (one_r mpS)) [pre_ mpS (turn (eqn Sp Sp (tm (cmp mPhi mxP)) (unit_ star Sp) (v 26))); turn (assoc mpS mPhi mxP)].
Definition aGF := [Sp; v 5; v 6; v 9; v 10; v 21; v 22; v 23; v 24; PiS; gQ 8; tm (cmp mpS mPhi); pf phit; v 7; v 8; gQ 9; gQ 10].
Definition sect0 := sub_ (tm secG) aGF. Definition cell0 := subst_tm secm_t (list_sub aGF).
Definition retracts (s : Tm name) := eqv (hom (v 5) (v 5)) (comp (v 5) (v 7) s (v 5) (v 8)) (unit_ star (v 5)).
Lemma Kz_ok : ok_ctx name T Kz. Proof. apply closed_sound. vmc. Qed.
Lemma aGF_ok : ok_sub name T Kz (list_sub aGF) GF. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma sect0_ok : (ok_tm name T Kz sect0 (hom (v 5) (v 7)) * ok_tm name T Kz cell0 (retracts sect0))%type.
Proof. destruct section_of as [[w s] c]. split; [refine (put _ _ _ _ _ _ w aGF_ok s _)|refine (put _ _ _ _ _ _ w aGF_ok c _)]; vmc. Qed.
Definition sect := subst_tm sect0 (list_sub (Row 0 25 ++ [Phi_; sig_1])).
Definition sect_cell := subst_tm cell0 (list_sub (Row 0 25 ++ [Phi_; sig_1])).
Theorem glued_section : (ok_ctx name T Kf * ok_tm name T Kf sect (hom (v 5) (v 7)) * ok_tm name T Kf sect_cell (retracts sect))%type.
Proof.
  destruct Phi_ok as [f s]. destruct sect0_ok as [a b].
  assert (o : ok_sub name T Kf (list_sub (Row 0 25 ++ [Phi_; sig_1])) Kz).
  { revert f s. generalize sig_1. generalize Phi_. intros f s df ds.
    change (ok_sub name T Kf (sub_extend (sub_extend (list_sub (Row 0 25)) f) s) Kz).
    constructor; [constructor; [exact ids_Kf|]|].
    - assert (e : subst_ty (hom Sp PiS) (list_sub (Row 0 25)) = hom Sp PiS) by (vm_compute; reflexivity). rewrite e. exact df.
    - assert (e : subst_ty (over_1 (v 25)) (sub_extend (list_sub (Row 0 25)) f) = over_1 f) by (vm_compute; reflexivity). rewrite e. exact ds. }
  pose proof (Kernel.kernel_subst _ _ Kz Kf _ _ _ Kz_ok o a) as a'. pose proof (Kernel.kernel_subst _ _ Kz Kf _ _ _ Kz_ok o b) as b'.
  assert (c : forall x y t : Tm name, let l := list_sub (Row 0 25 ++ [x; y]) in (subst_ty (hom (v 5) (v 7)) l = hom (v 5) (v 7)) /\ (subst_ty (retracts t) l = retracts (subst_tm t l))) by (intros; split; vm_compute; reflexivity).
  destruct (c Phi_ sig_1 sect0) as [c1 c2]. split; [split; [exact Kf_ok|]|].
  - rewrite <- c1. exact a'.
  - unfold sect. rewrite <- c2. exact b'.
Qed.

Print Assumptions glued_section.
