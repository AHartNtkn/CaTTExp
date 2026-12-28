(* Any section of can is an inverse of it, for the glued object of the rule.

   Over the context of Core/RestrictionsGlued.v: the inverses that (effective) gives fill the rest of the context of
   Core/GluedFamily.v ([lo_ok]), so for s : E → L with s ; can ≡ 1 also can ; s ≡ 1 ([inverse_here]). *)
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
From CaTTExp Require Import Core.RestrictionsGlued.
Lemma typ_same (Dl Dl' : list (Ty name)) i l : lookup (ctx_of Dl) i = lookup (ctx_of Dl') i -> typ (ctx_of Dl) i l = typ (ctx_of Dl') i l.
Proof. unfold typ. now intros ->. Qed.
Lemma lo_split : lo = lk_ ++ (four 0 ++ four 1). Proof. unfold lo, lk_. now rewrite <- !app_assoc. Qed.
(* the inverses: the types only use the first 23 entries and the maps back *)
Lemma lo_inv0 : ok_tm name T WF (sub_ xl_ (lxa 0)) (typ Ul 23 lo) * ok_tm name T WF (sub_ xl_ (lxa 0)) (typ Ul 24 lo) * ok_tm name T WF (sub_ (pf xlm) (lxa 0)) (typ Ul 25 lo) * ok_tm name T WF (sub_ (pf xml) (lxa 0)) (typ Ul 26 lo).
Proof.
  destruct xl_ok as [[a c] d]. destruct lxa_ok as [l r].
  repeat split; [refine (put _ _ _ _ _ _ Lx_ok l a _)|refine (put _ _ _ _ _ _ Lx_ok l a _)|refine (put _ _ _ _ _ _ Lx_ok l c _)|refine (put _ _ _ _ _ _ Lx_ok l d _)]; vm_compute; reflexivity.
Qed.
Lemma lo_inv1 : ok_tm name T WF (sub_ xl_ (lxa 1)) (typ Ul 27 lo) * ok_tm name T WF (sub_ xl_ (lxa 1)) (typ Ul 28 lo) * ok_tm name T WF (sub_ (pf xlm) (lxa 1)) (typ Ul 29 lo) * ok_tm name T WF (sub_ (pf xml) (lxa 1)) (typ Ul 30 lo).
Proof.
  destruct xl_ok as [[a c] d]. destruct lxa_ok as [l r].
  repeat split; [refine (put _ _ _ _ _ _ Lx_ok r a _)|refine (put _ _ _ _ _ _ Lx_ok r a _)|refine (put _ _ _ _ _ _ Lx_ok r c _)|refine (put _ _ _ _ _ _ Lx_ok r d _)]; vm_compute; reflexivity.
Qed.
Lemma nth31 i : i < 31 -> nth_error (firstn 31 UBl) i = nth_error UBl i.
Proof. intros b. rewrite nth_error_firstn. now replace (Nat.ltb i 31) with true by (symmetry; apply Nat.ltb_lt; lia). Qed.
Theorem lo_ok : ok_sub name T WF (list_sub lo) Ul.
Proof.
  apply (args_from WF (firstn 31 UBl) lo 23); [reflexivity|cbn; lia| |].
  - exact lk_ok.
  - intros i a b. change (length (firstn 31 UBl)) with 31 in b. destruct lo_inv0 as [[[a0 a1] a2] a3]. destruct lo_inv1 as [[[b0 b1] b2] b3].
    destruct (Nat.eq_dec i 23) as [->|]; [exact a0|]. destruct (Nat.eq_dec i 24) as [->|]; [exact a1|]. destruct (Nat.eq_dec i 25) as [->|]; [exact a2|]. destruct (Nat.eq_dec i 26) as [->|]; [exact a3|].
    destruct (Nat.eq_dec i 27) as [->|]; [exact b0|]. destruct (Nat.eq_dec i 28) as [->|]; [exact b1|]. destruct (Nat.eq_dec i 29) as [->|]; [exact b2|]. assert (i = 30) as -> by lia. exact b3.
Qed.
(* 5. Any section of can is an inverse of it *)
Lemma uL_in : tm_in 31 uL && (tm_in 31 (tm ucan_)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma same_uL : same_tm (sub_ uL lo) Lg = true /\ same_tm (sub_ (tm ucan_) lo) can_ = true. Proof. vm_compute. split; reflexivity. Qed.
Lemma in_lo t s : tm_in 31 t = true -> sub_ t (lo ++ [s]) = sub_ t lo.
Proof. intros h. unfold sub_. rewrite snoc_sub. apply (proj1 (proj2 unused)). rewrite len_list_sub. exact h. Qed.
Lemma in_lo2 t s q : tm_in 31 t = true -> sub_ t ((lo ++ [s]) ++ [q]) = sub_ t lo.
Proof.
  intros h. rewrite <- (in_lo t s h). unfold sub_. rewrite (snoc_sub (lo ++ [s]) q). apply (proj1 (proj2 unused)). rewrite len_list_sub, length_app. cbn [length]. change (length lo) with 31.
  exact (proj1 (proj2 (in_more 31 32 ltac:(lia))) t h).
Qed.
Lemma LC : sub_ uL lo = Lg /\ sub_ (tm ucan_) lo = can_. Proof. destruct same_uL as [a b]. split; [exact (same_tm_eq _ _ a)|exact (same_tm_eq _ _ b)]. Qed.
Section Inverse.
Variables s q : Tm name.
Hypothesis dsq : is_back WF Lg can_ s q.
Definition ful := (lo ++ [s]) ++ [q].
Lemma ful_ok : ok_sub name T WF (list_sub ful) UB.
Proof.
  destruct LC as [eL ec]. destruct (andb_prop _ _ uL_in) as [iL ic]. destruct dsq as [ds dq].
  assert (e : UB = extend (extend Ul (hom (v 0) uL)) (eqv (hom (v 0) (v 0)) (tm (cmp (mp (v 0) uL (v 31)) ucan_)) (unit_ star (v 0)))).
  { unfold UB, UBl, Ul. change [hom (v 0) uL; eqv (hom (v 0) (v 0)) (tm (cmp (mp (v 0) uL (v 31)) ucan_)) (unit_ star (v 0))] with ([hom (v 0) uL] ++ [eqv (hom (v 0) (v 0)) (tm (cmp (mp (v 0) uL (v 31)) ucan_)) (unit_ star (v 0))]).
    rewrite app_assoc, !ctx_snoc. do 2 f_equal. }
  rewrite e. unfold ful. rewrite (snoc_sub (lo ++ [s]) q), (snoc_sub lo s). apply ok_snoc; [apply ok_snoc; [exact lo_ok|]|].
  - change (ok_tm name T WF s (hom (v 5) (sub_ uL lo))). now rewrite eL.
  - rewrite <- (snoc_sub lo s). change (ok_tm name T WF q (wts (sub_ uL (lo ++ [s])) (sub_ (tm ucan_) (lo ++ [s])) (sub_ (v 31) (lo ++ [s])))). now rewrite !in_lo, eL, ec by assumption.
Qed.
Lemma inverse_here : ok_tm name T WF (sub_ (sub_ ures uba) ful) (eqv (hom Lg Lg) (comp Lg (v 5) can_ Lg s) (unit_ star Lg)).
Proof.
  destruct LC as [eL ec]. destruct (andb_prop _ _ uL_in) as [iL ic].
  refine (puts _ _ _ _ _ _ UB_ok ful_ok section_is_inverse _).
  change (eqv (hom (sub_ uL ful) (sub_ uL ful)) (comp (sub_ uL ful) (sub_ (v 0) ful) (sub_ (tm ucan_) ful) (sub_ uL ful) (sub_ (v 31) ful)) (unit_ star (sub_ uL ful)) = eqv (hom Lg Lg) (comp Lg (v 5) can_ Lg s) (unit_ star Lg)).
  unfold ful. rewrite !in_lo2, eL, ec by assumption. reflexivity.
Qed.
End Inverse.
