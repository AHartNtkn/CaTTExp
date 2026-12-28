(* (universal) at ≡: every fibration over a glued base is glued from its restrictions.

   Let p : E → S with S = B ⊔_A C have the data of Fib(S), and let ι_B*E → B and ι_C*E → C have any data of a fibration.
   The map can : L → E from the object glued from the restrictions, `can_from` and `can` of Core/Desc.v, has an inverse
   ([universal]). Nothing else is assumed: the comparison over A is invertible (Core/ComparisonInverse.v), a section of can
   comes from the last structures (Core/SectionOfCan2.v), and it is an inverse by (effective) (Core/SectionInverse.v). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover Core.UsualForms Core.CircleLoops.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.RestrictedCan.
From CaTTExp Require Import Core.PointIsLift.
From CaTTExp Require Import Core.DoublePull.
From CaTTExp Require Import Core.PushMaps Core.PointTransport Core.GluedPoints Core.PullLifts.
From CaTTExp Require Import Core.ComparisonInverse.
From CaTTExp Require Import Core.PieceEntries Core.LegsAgree Core.LegsOfFamily.
From CaTTExp Require Import Core.SectionOfCan1 Core.SectionOfCan2.
From CaTTExp Require Import Core.PieceEndo Core.PieceCells Core.GluedEndo Core.GluedFamily.
From CaTTExp Require Import Core.RestrictionsGlued Core.SectionInverse.
(* 6. Such d and e exist, since h has an inverse *)
Definition uzU := unit_ star zU. Definition uzV := unit_ star zV. Definition ruU := comp zU zV zh zU zh'. Definition ruV := comp zV zU zh' zV zh.
Lemma U_ok : ok_tm name T VS zU star * ok_tm name T VS zV star * ok_tm name T VS zh (hom zU zV) * ok_tm name T VS zh' (hom zV zU).
Proof.
  assert (a : ok_tm name T CI cU_ star) by (apply ctm_sound; vmc). assert (b : ok_tm name T CI cV_ star) by (apply ctm_sound; vmc).
  repeat split; [refine (put VS CI vci cU_ star star CI_ok vci_ok a _)|refine (put VS CI vci cV_ star star CI_ok vci_ok b _)|refine (put VS CI vci ch (hom cU_ cV_) (hom zU zV) CI_ok vci_ok ch_ok _)|refine (put VS CI vci ch' (hom cV_ cU_) (hom zV zU) CI_ok vci_ok ch'_ok _)]; vm_compute; reflexivity.
Qed.
Lemma round_ok : ok_tm name T VS (sub_ ch_ vci) (eqv (hom zU zU) (unit_ star zU) (comp zU zV zh zU zh')) * ok_tm name T VS (sub_ ch_' vci) (eqv (hom zV zV) (unit_ star zV) (comp zV zU zh' zV zh)).
Proof. split; [refine (put VS CI vci ch_ _ _ CI_ok vci_ok comparison_round _)|refine (put VS CI vci ch_' _ _ CI_ok vci_ok comparison_back _)]; vm_compute; reflexivity. Qed.
(* the inverse of a cell of type ≡, for a cell with a known type *)
Definition tnc x y f g q := under (EquationCells.cells (K := name)) (ob 0 1) (v 3) (v 2) [x; y; f; g; q].
Lemma tnc_ok G x y f g q : ok_tm name T G x star -> ok_tm name T G y star -> ok_tm name T G f (hom x y) -> ok_tm name T G g (hom x y) -> ok_tm name T G q (eqv (hom x y) f g) -> ok_tm name T G (tnc x y f g q) (eqv (hom x y) g f).
Proof.
  intros a b l r p.
  assert (d : ok_ctx name T (ctx_of (EquationCells.cells (K := name))) * ok_tm name T (ctx_of (EquationCells.cells (K := name))) (tnc (v 0) (v 1) (v 2) (v 3) (v 4)) (eqv (ob 0 1) (v 3) (v 2))) by (split; [apply closed_sound; vmc|apply ctm_sound; vmc]).
  refine (puts G _ [x; y; f; g; q] _ _ _ (fst d) _ (snd d) eq_refl).
  unfold ctx_of, EquationCells.cells, list_sub. cbn [fold_left]. repeat (apply ok_snoc; [|assumption]). constructor.
Qed.
Definition cuU := tnc zU zU uzU ruU (sub_ ch_ vci). Definition cuV := tnc zV zV uzV ruV (sub_ ch_' vci).
Definition hd := inverse_of n_cell zU zV zh zh' cuV cuU. Definition he := inverse_arrow n_cell zU zV zh zh' cuV cuU.
Lemma inv_ok : ok_tm name T VF hd (eqv star zU zV) * ok_tm name T VF he (eqv (hom zU zV) (arrow_of n_cell star zU zV hd) zh).
Proof.
  destruct U_ok as [[[a b] c] d]. destruct round_ok as [r l].
  assert (o1 : ok_tm name T VS uzU (hom zU zU)) by (apply ctm_sound; vmc). assert (o2 : ok_tm name T VS uzV (hom zV zV)) by (apply ctm_sound; vmc).
  assert (o3 : ok_tm name T VS ruU (hom zU zU)) by (apply ctm_sound; vmc). assert (o4 : ok_tm name T VS ruV (hom zV zV)) by (apply ctm_sound; vmc).
  destruct (inverse_ok VS zU zV zh zh' cuV cuU a b c d (tnc_ok VS _ _ _ _ _ b b o2 o4 l) (tnc_ok VS _ _ _ _ _ a a o1 o3 r)) as [x y].
  exact (to_VF _ _ x, to_VF _ _ y).
Qed.
Lemma at_d d : subst_ty (eqv (hom zU zV) (arrow_of n_cell star zU zV (v 25)) zh) (sub_extend (list_sub (Row 0 25)) d) = eqv (hom zU zV) (arrow_of n_cell star zU zV d) zh /\ subst_ty (eqv star zU zV) (list_sub (Row 0 25)) = eqv star zU zV.
Proof. split; vm_compute; reflexivity. Qed.
Definition fin := (Row 0 25 ++ [hd]) ++ [he].
Lemma ids_ok : ok_sub name T VF (list_sub (Row 0 25)) VF. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma fin_ok : ok_sub name T VF (list_sub fin) WF.
Proof.
  assert (e : WF = extend (extend VF (eqv star zU zV)) (eqv (hom zU zV) (arrow_of n_cell star zU zV (v 25)) zh)).
  { unfold WF, WFl. change [eqv star zU zV; eqv (hom zU zV) (arrow_of n_cell star zU zV (v 25)) zh] with ([eqv star zU zV] ++ [eqv (hom zU zV) (arrow_of n_cell star zU zV (v 25)) zh]). rewrite app_assoc, !ctx_snoc. reflexivity. }
  rewrite e. unfold fin. rewrite !snoc_sub. destruct (at_d hd) as [e1 e2]. apply ok_snoc; [apply ok_snoc; [exact ids_ok|]|]; [rewrite e2; exact (fst inv_ok)|rewrite e1; exact (snd inv_ok)].
Qed.
(* 7. (universal), over p : E → S with S = B ⊔_A C, the data of Fib(S), and any data of a fibration for the two restrictions:
   the map from the object glued from the restrictions of E to E, both as Core/Desc.v writes them, is invertible *)
Definition glued_ := @Desc.can_from name n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6).
Definition can0 := @Desc.can name n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6).
Lemma same_glued : same_tm Lg glued_ = true /\ same_tm can_ can0 = true. Proof. vm_compute. split; reflexivity. Qed.
Definition round_ s q := sub_ (sub_ (sub_ ures uba) (ful s q)) fin.
Lemma can0_ok : ok_tm name T VF can0 (hom glued_ (v 5)). Proof. apply ctm_sound. vmc. Qed.
Lemma scope_swap L c s : ty_in 13 (wts L c s) = true -> ty_in 13 (eqv (hom L L) (comp L (v 5) c L s) (unit_ star L)) = true.
Proof. unfold wts. cbn. rewrite ?andb_true_iff. intuition. Qed.
Lemma fin_stays A : ty_in 13 A = true -> subst_ty A (list_sub fin) = A.
Proof.
  intros h. unfold fin. rewrite !snoc_sub, !(proj1 unused), row_ids; [apply (subst_ids 25)| |].
  - rewrite len_list_sub. exact (proj1 (in_more 13 25 ltac:(lia)) A h).
  - rewrite <- snoc_sub, len_list_sub, length_app. exact (proj1 (in_more 13 26 ltac:(lia)) A h).
Qed.
Theorem universal : ok_tm name T VF can0 (hom glued_ (v 5)) *
  {s : Tm name & {q : Tm name & {r : Tm name &
    (ok_tm name T VF s (hom (v 5) glued_) * ok_tm name T VF q (eqv (hom (v 5) (v 5)) (comp (v 5) glued_ s (v 5) can0) (unit_ star (v 5))) *
     ok_tm name T VF r (eqv (hom glued_ glued_) (comp glued_ (v 5) can0 glued_ s) (unit_ star glued_)))%type}}}.
Proof.
  destruct same_glued as [e1 e2]. apply same_tm_eq in e1. apply same_tm_eq in e2. split; [exact can0_ok|]. destruct section_of_can as [a b].
  exists back_, back_cell, (sub_ (sub_ (sub_ ures uba) (ful back_ back_cell)) fin). rewrite <- e1, <- e2. repeat split; [exact (to_VF _ _ a)|exact (to_VF _ _ b)|].
  refine (puts _ _ _ _ _ _ WF_ok fin_ok (inverse_here _ _ (to_WF _ _ a, to_WF _ _ b)) _). apply fin_stays, scope_swap. exact (ty_scope name T VS _ (typed_type name T VS _ _ VS_ok b)).
Qed.
Print Assumptions universal.
