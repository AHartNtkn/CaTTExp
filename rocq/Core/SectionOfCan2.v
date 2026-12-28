(* The map can : L → E from the object glued from the restrictions of E has a section, second part.

   The variables of Core/LegsOfFamily.v are filled one group at a time: the three lifts, then L and can with their
   cells, then the cells of the comparison over A. The result is over the data of a fibration only:
     [section_of_can]   back_ : E → L with back_ ; can ≡ 1 *)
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
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.RestrictedCan.
From CaTTExp Require Import Core.PointIsLift.
From CaTTExp Require Import Core.DoublePull.
From CaTTExp Require Import Core.PushMaps Core.PointTransport Core.GluedPoints Core.PullLifts.
From CaTTExp Require Import Core.ComparisonInverse.
From CaTTExp Require Import Core.PieceEntries Core.LegsAgree Core.LegsOfFamily.
From CaTTExp Require Import Core.SectionOfCan1.
Lemma ctx_snoc (Dl : list (Ty name)) A : ctx_of (Dl ++ [A]) = extend (ctx_of Dl) A. Proof. unfold ctx_of. now rewrite fold_left_app. Qed.
Lemma ctx_len (Dl : list (Ty name)) : len (ctx_of Dl) = length Dl.
Proof. induction Dl as [|A Dl IH] using rev_ind; [reflexivity|]. rewrite ctx_snoc, length_app. cbn. rewrite IH. lia. Qed.
Lemma firstn_S_nth {X} (l : list X) n d : n < length l -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof. revert n. induction l as [|x l IH]; intros n b; [cbn in b; lia|]. destruct n; [reflexivity|]. cbn in b. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Lemma ctx_at (Dl : list (Ty name)) i A : nth_error Dl i = Some A -> lookup (ctx_of Dl) i = Some A.
Proof.
  induction Dl as [|B Dl IH] using rev_ind; intros e; [now destruct i|]. rewrite ctx_snoc. cbn [lookup]. rewrite ctx_len.
  destruct (Nat.eqb_spec i (length Dl)) as [->|n].
  - rewrite nth_error_app2, Nat.sub_diag in e by lia. exact e.
  - apply IH. rewrite <- e. symmetry. apply nth_error_app1. assert (i < length (Dl ++ [B])) by (apply nth_error_Some; now rewrite e). rewrite length_app in H. cbn in H. lia.
Qed.
(* the arguments from k on, one at a time *)
Lemma args_from G (Dl : list (Ty name)) l k : length l = length Dl -> k <= length Dl -> ok_sub name T G (list_sub (firstn k l)) (ctx_of (firstn k Dl)) ->
  (forall i, k <= i -> i < length Dl -> ok_tm name T G (nt l i) (typ (ctx_of Dl) i l)) -> ok_sub name T G (list_sub l) (ctx_of Dl).
Proof.
  intros e b o h. assert (all : forall j, k + j <= length Dl -> ok_sub name T G (list_sub (firstn (k + j) l)) (ctx_of (firstn (k + j) Dl))).
  - induction j as [|j IH]; intros b'; [now rewrite Nat.add_0_r|]. rewrite Nat.add_succ_r in *.
    destruct (nth_error Dl (k + j)) as [A|] eqn:ea; [|apply nth_error_None in ea; lia].
    assert (el : firstn (S (k + j)) l = firstn (k + j) l ++ [nt l (k + j)]).
    { destruct (nth_error l (k + j)) as [t|] eqn:et; [|apply nth_error_None in et; lia]. rewrite (firstn_S_nth _ _ (v 0)) by lia. reflexivity. }
    rewrite el, (firstn_S_nth _ _ star) by lia. rewrite ctx_snoc, snoc_sub, (nth_error_nth _ _ _ ea). apply ok_snoc; [apply IH; lia|].
    specialize (h (k + j) ltac:(lia) ltac:(lia)). unfold typ in h. now rewrite (ctx_at _ _ _ ea) in h.
  - specialize (all (length Dl - k) ltac:(lia)). replace (k + (length Dl - k)) with (length Dl) in all by lia. rewrite firstn_all in all. rewrite <- e, firstn_all in all. exact all.
Qed.
(* 3. The three lifts, over VQ: the first 22 entries of VG, 22 the glued cell over S, 23 the glued cell after can *)
Definition vpU := [vEB; v 1; nt vka 11; v 0; v 3]. Definition vrs := [vX; tm vbB; vdA; pf (turn vb7)].
Definition vr := lft 5 PS vpU vrs. Definition vr6 := lk 5 PS vpU vrs 6 vEB. Definition vr7 := lk 5 PS vpU vrs 7 (v 0).
Definition vq := Row 0 22 ++ [vr; pf vr6; pf vr7; ls_ (ob_ vlB psx) (ob_ vlB (ba g13)); ls_ (ob_ vlC psx) (ob_ vlC (ba g13)); ls_ vpU vrs; v 22; v 23].
Definition VQl : list (Ty name) := firstn 22 VTl ++ [typ VG 28 vq; typ VG 29 vq]. Definition VQ := ctx_of VQl.
Definition lsa_ ps sg := ps ++ sg ++ [nt ps 4; refl_ n_cell (hom (nt ps 3) (nt ps 1)) (nt ps 4)].
Lemma ls_ok ps sg B : args_but VQ (ctx_of LY) [] (lsa_ ps sg) = true -> same_ty (subst_ty (eqt Fc lsR) (list_sub (lsa_ ps sg))) B = true -> ok_tm name T VQ (ls_ ps sg) B.
Proof. intros a e. exact (put VQ (ctx_of LY) (lsa_ ps sg) lsol _ _ (fst lift_solved) (args_known _ _ [] _ a tt) (snd lift_solved) e). Qed.
Lemma VQ_ok : ok_ctx name T VQ. Proof. apply closed_sound. vmc. Qed.
Lemma f22 : ok_tm name T VQ vr (typ VG 22 vq). Proof. apply ctm_sound. vmc. Qed.
(* the cells of a lift, from the generic ones *)
Definition P9 := ctx_of [star; star; hom (v 0) (v 1); star; hom (v 3) (v 1); star; hom (v 5) (v 0); hom (v 5) (v 3); eqv (hom (v 5) (v 1)) (comp (v 5) (v 0) (v 6) (v 1) (v 2)) (comp (v 5) (v 3) (v 7) (v 1) (v 4))].
Definition lkg i F := lk 5 PS (Row 0 5) (Row 5 4) i F.
Lemma P9_ok : ok_ctx name T P9. Proof. apply closed_sound. vmc. Qed.
Lemma lkg_ok : ok_tm name T P9 (pf (lkg 6 (v 0))) (eq_ty (lkg 6 (v 0))) * ok_tm name T P9 (pf (lkg 7 (v 3))) (eq_ty (lkg 7 (v 3))). Proof. split; apply ctm_sound; vmc. Qed.
Lemma pU_ok : ok_sub name T VQ (list_sub (vpU ++ vrs)) P9. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma f23 : ok_tm name T VQ (pf vr6) (typ VG 23 vq). Proof. change (pf vr6) with (sub_ (pf (lkg 6 (v 0))) (vpU ++ vrs)). refine (put VQ P9 _ _ _ _ P9_ok pU_ok (fst lkg_ok) _). vm_compute. reflexivity. Qed.
Lemma f24 : ok_tm name T VQ (pf vr7) (typ VG 24 vq). Proof. change (pf vr7) with (sub_ (pf (lkg 7 (v 3))) (vpU ++ vrs)). refine (put VQ P9 _ _ _ _ P9_ok pU_ok (snd lkg_ok) _). vm_compute. reflexivity. Qed.
Lemma f27 : ok_tm name T VQ (ls_ vpU vrs) (typ VG 27 vq). Proof. apply ls_ok; vm_compute; reflexivity. Qed.
Lemma f25 : ok_tm name T VQ (nt vq 25) (typ VG 25 vq). Proof. change (nt vq 25) with (ls_ (ob_ vlB psx) (ob_ vlB (ba g13))). apply ls_ok; vm_compute; reflexivity. Qed.
Lemma f26 : ok_tm name T VQ (nt vq 26) (typ VG 26 vq). Proof. change (nt vq 26) with (ls_ (ob_ vlC psx) (ob_ vlC (ba g13))). apply ls_ok; vm_compute; reflexivity. Qed.
Lemma q22_ok : ok_sub name T VQ (list_sub (Row 0 22)) (ctx_of (firstn 22 VGl)). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma A28_in : ty_in 22 (nth 28 VGl star) = true /\ ty_in 22 (nth 29 VGl star) = true. Proof. vm_compute. split; reflexivity. Qed.
Lemma f28 : ok_tm name T VQ (v 22) (typ VG 28 (Row 0 28)) * ok_tm name T VQ (v 23) (typ VG 29 (Row 0 29)). Proof. split; apply ctm_sound; vmc. Qed.
Lemma low_typ (Dl : list (Ty name)) i n l l' : i < length Dl -> ty_in n (nth i Dl star) = true -> n <= length l -> firstn n l = firstn n l' -> n <= length l' -> n <= i ->
  typ (ctx_of Dl) i l = typ (ctx_of Dl) i l'.
Proof.
  intros b h ln e ln' ni. unfold typ. destruct (nth_error Dl i) as [A|] eqn:ea; [|apply nth_error_None in ea; lia]. rewrite (ctx_at _ _ _ ea).
  rewrite (nth_error_nth _ _ _ ea) in h.
  assert (cut : forall m : list (Tm name), n <= length m -> subst_ty A (list_sub m) = subst_ty A (list_sub (firstn n m))).
  { intros m. induction m as [|t m IH] using rev_ind; intros lm; [now rewrite firstn_nil|]. rewrite length_app in lm. cbn in lm. destruct (Nat.eq_dec n (S (length m))) as [->|d].
    - rewrite firstn_all2 by (rewrite length_app; cbn; lia). reflexivity.
    - rewrite snoc_sub, (proj1 unused), IH by (try lia; rewrite len_list_sub; apply (proj1 (in_more n (length m) ltac:(lia))); exact h). rewrite firstn_app. replace (n - length m) with 0 by lia. now rewrite app_nil_r. }
  assert (f : forall m : list (Tm name), firstn n (firstn i m) = firstn n m) by (intros m; rewrite firstn_firstn; f_equal; lia).
  rewrite (cut (firstn i l)), (cut (firstn i l')) by (rewrite length_firstn; lia). now rewrite !f, e.
Qed.
Lemma vq_ok : ok_sub name T VQ (list_sub vq) VG.
Proof.
  apply (args_from VQ VGl vq 22); [reflexivity|cbn; lia|exact q22_ok|]. intros i a b. change (length VGl) with 30 in b.
  destruct (Nat.eq_dec i 22) as [->|]; [exact f22|]. destruct (Nat.eq_dec i 23) as [->|]; [exact f23|]. destruct (Nat.eq_dec i 24) as [->|]; [exact f24|].
  destruct (Nat.eq_dec i 25) as [->|]; [exact f25|]. destruct (Nat.eq_dec i 26) as [->|]; [exact f26|]. destruct (Nat.eq_dec i 27) as [->|]; [exact f27|].
  destruct (Nat.eq_dec i 28) as [->|]; [|assert (i = 29) as -> by lia].
  - unfold VG. rewrite (low_typ VGl 28 22 vq (Row 0 28)); [exact (fst f28)|cbn; lia|exact (proj1 A28_in)|cbn; lia|reflexivity|cbn; lia|lia].
  - unfold VG. rewrite (low_typ VGl 29 22 vq (Row 0 29)); [exact (snd f28)|cbn; lia|exact (proj2 A28_in)|cbn; lia|reflexivity|cbn; lia|lia].
Qed.
(* 4. L and can, over VS and 13 the cell of the comparison over A, 14 the cell of can, 15 the glued cell over S *)
Definition vgp := ob_ vka ygp. Definition vkE := [v 5; nt vka 9; nt vka 17; v 14].
Definition vL := push_ vgp. Definition vcan := recS vgp vkE.
Definition vgv := [nt vka 0; vEB; vEC; v 5; nt vka 8; vlg; nt vka 9; nt vka 17; v 14].
Definition vfa := Row 0 13 ++ [vL; vcan; tm (lgS vgp 0); tm (lgS vgp 1); nt (upsS vgp) 3; pf (lkS vgp vkE 0); pf (lkS vgp vkE 1); v 13; v 14; v 15; sub_ gvt vgv].
Definition VRl := VSl ++ map (fun i => typ VQ i vfa) [20; 21; 22]. Definition VR := ctx_of VRl.
Lemma VR_ok : ok_ctx name T VR. Proof. apply closed_sound. vmc. Qed.
Lemma vgv_ok : ok_sub name T VR (list_sub vgv) GV. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma h18 : ok_tm name T VR (nt vfa 18) (typ VQ 18 vfa). Proof. change (nt vfa 18) with (sub_ (pf (gvq 0)) vgv). refine (put VR GV vgv (pf (gvq 0)) _ _ GV_ok vgv_ok (fst gvq_ok) _). vm_compute. reflexivity. Qed.
Lemma h19 : ok_tm name T VR (nt vfa 19) (typ VQ 19 vfa). Proof. change (nt vfa 19) with (sub_ (pf (gvq 1)) vgv). refine (put VR GV vgv (pf (gvq 1)) _ _ GV_ok vgv_ok (snd gvq_ok) _). vm_compute. reflexivity. Qed.
Lemma h23 : ok_tm name T VR (sub_ gvt vgv) (typ VQ 23 vfa). Proof. refine (put VR GV vgv _ _ _ GV_ok vgv_ok gvt_ok _). vm_compute. reflexivity. Qed.
Lemma vfa_ok : ok_sub name T VR (list_sub vfa) VQ. Proof. apply (args_known _ _ [18; 19; 23]); [vmc|exact (h18, (h19, (h23, tt)))]. Qed.
Lemma move_section G D l L c s q : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> sub_ (v 5) l = v 5 -> is_back D L c s q -> is_back G (sub_ L l) (sub_ c l) (sub_ s l) (sub_ q l).
Proof.
  intros w o e5 [ds dq]. split.
  - refine (puts G D l s _ _ w o ds _). change (arr star (sub_ (v 5) l) (sub_ L l) = hom (v 5) (sub_ L l)). now rewrite e5.
  - refine (puts G D l q _ _ w o dq _). exact (wts_subst _ _ _ _ e5).
Qed.
Definition Qback := sub_ Gback vq. Definition Qcell := sub_ Gcell vq.
Lemma section_Q : is_back VQ (v 13) (v 14) Qback Qcell.
Proof. apply (move_back VQ VG vq 13 14); [exact VG_ok|exact vq_ok|reflexivity..|exact section_G]. Qed.
Definition Rback := sub_ Qback vfa. Definition Rcell := sub_ Qcell vfa.
Theorem section_R : is_back VR vL vcan Rback Rcell.
Proof. apply (move_back VR VQ vfa 13 14); [exact VQ_ok|exact vfa_ok|reflexivity..|exact section_Q]. Qed.
(* 5. The last three variables, over VS *)
Lemma VS_ok : ok_ctx name T VS. Proof. apply closed_sound. vmc. Qed.
Lemma vci_ok : ok_sub name T VS (list_sub vci) CI. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition ch3 t := sub_ (sub_ (sub_ t ika) ica) vci.
Lemma ch3_ok t A B : ok_tm name T KA t A -> same_ty (subst_ty (subst_ty (subst_ty A (list_sub ika)) (list_sub ica)) (list_sub vci)) B = true -> ok_tm name T VS (ch3 t) B.
Proof. intros d e. exact (put VS CI vci _ _ _ CI_ok vci_ok (Kernel.kernel_subst _ _ IC CI _ _ _ IC_ok ica_ok (Kernel.kernel_subst _ _ KA IC _ _ _ KA_ok ika_ok d)) e). Qed.
Definition vsa := Row 0 13 ++ [ch3 (v 28); ch3 (pf CanOverBase.xcc); ch3 (csy CanOverBase.xni_ CanOverBase.xtt kat)].
Lemma g13_ok : ok_tm name T VS (ch3 (v 28)) (typ VR 13 vsa). Proof. apply (ch3_ok _ (eq_ty CanOverBase.xlo)); [apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
Lemma g14_ok : ok_tm name T VS (ch3 (pf CanOverBase.xcc)) (typ VR 14 vsa). Proof. apply (ch3_ok _ (eq_ty CanOverBase.xcc)); [apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
Lemma g15_ok : ok_tm name T VS (ch3 (csy CanOverBase.xni_ CanOverBase.xtt kat)) (typ VR 15 vsa). Proof. apply (ch3_ok _ (eqt_ CanOverBase.xtt CanOverBase.xni_)); [apply ctm_sound; vmc|vm_compute; reflexivity]. Qed.
Lemma vsa_ok : ok_sub name T VS (list_sub vsa) VR. Proof. apply (args_known _ _ [13; 14; 15]); [vmc|exact (g13_ok, (g14_ok, (g15_ok, tt)))]. Qed.
(* over a map p : E → S with the data of Fib(S): the glued object, can, and a section of it *)
Definition Lg := sub_ vL vsa. Definition can_ := sub_ vcan vsa. Definition back_ := sub_ Rback vsa. Definition back_cell := sub_ Rcell vsa.
Theorem section_of_can : is_back VS Lg can_ back_ back_cell.
Proof. exact (move_section VS VR vsa vL vcan Rback Rcell VR_ok vsa_ok eq_refl section_R). Qed.
Print Assumptions section_of_can.
