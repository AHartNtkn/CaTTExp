(* The four entries that Core/PieceInclusion.v adds to its context, as terms over the context before them
   ([o15] to [o18]): the unit cell of the pullback with its value, and the cell with its value that the inverse
   of m gives. [through] moves an argument to another context without writing out its type. *)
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
From CaTTExp Require Import Core.PieceEquations Core.PieceUnique Core.PieceFaithful Core.PieceInclusion Core.PieceMaps Core.PieceEndo Core.PieceCells.
(* The entries of OSe from those of OS *)
Definition oar1 := Row 0 15 ++ [sub_ (pf jeps0) aPs; sub_ jful aPs].
Definition oar := oar1 ++ [sub_ (sub_ (pf FullyFaithful.ur_) ofa) oar1; sub_ (sub_ FullyFaithful.urt ofa) oar1].
Definition OS_ := ctx_of OS. Definition OSm := ctx_of (firstn 17 OSe).
Lemma OS_ok : ok_ctx name T OS_. Proof. apply closed_sound. vmc. Qed.
Lemma OSm_ok : ok_ctx name T OSm. Proof. apply closed_sound. vmc. Qed.
Lemma aPs_ok : ok_sub name T OS_ (list_sub aPs) P5. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma o15 : ok_tm name T OS_ (sub_ (pf jeps0) aPs) (typ OSm 15 oar1). Proof. refine (put _ _ _ _ _ _ P5_ok aPs_ok jeps0_ok _). vm_compute. reflexivity. Qed.
Lemma o16 : ok_tm name T OS_ (sub_ jful aPs) (typ OSm 16 oar1). Proof. refine (put _ _ _ _ _ _ P5_ok aPs_ok jful_ok _). vm_compute. reflexivity. Qed.
Lemma oar1_ok : ok_sub name T OS_ (list_sub oar1) OSm. Proof. apply (args_known _ _ [15; 16]); [vmc|exact (o15, (o16, tt))]. Qed.
Lemma ofa_ok : ok_sub name T OSm (list_sub ofa) (ctx_of FullyFaithful.UD). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma o17m : ok_tm name T OSm (sub_ (pf FullyFaithful.ur_) ofa) (match lookup (ctx_of OSe) 17 with Some A => A | None => star end). Proof. refine (put _ _ _ _ _ _ FullyFaithful.full_ok ofa_ok FullyFaithful.full _). vm_compute. reflexivity. Qed.
Lemma o17 : ok_tm name T OS_ (nt oar 17) (typ (ctx_of OSe) 17 oar).
Proof. change (nt oar 17) with (sub_ (sub_ (pf FullyFaithful.ur_) ofa) oar1). change (typ (ctx_of OSe) 17 oar) with (subst_ty (match lookup (ctx_of OSe) 17 with Some A => A | None => star end) (list_sub oar1)). exact (Kernel.kernel_subst _ _ OSm OS_ _ _ _ OSm_ok oar1_ok o17m). Qed.
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
Lemma list_sub_map (l : list (Tm name)) (s : Sub name) : compose (list_sub l) s = list_sub (map (fun t => subst_tm t s) l).
Proof. unfold list_sub. rewrite <- (rev_involutive l). induction (rev l) as [|a r IH]; [reflexivity|]. cbn [rev]. rewrite map_app, !fold_left_app. cbn [map fold_left]. cbn [compose]. now rewrite IH. Qed.
Lemma len_list_sub (l : list (Tm name)) : sub_len (list_sub l) = length l.
Proof. unfold list_sub. rewrite <- (rev_involutive l). induction (rev l) as [|a r IH]; [reflexivity|]. cbn [rev]. rewrite fold_left_app, length_app. cbn [fold_left sub_len length]. rewrite IH. lia. Qed.
(* an argument of type (entry i of E at l) over D gives one over G, without writing the type out *)
Lemma through G D E i A l l' m t : ok_ctx name T D -> ok_sub name T G (list_sub m) D -> lookup E i = Some A -> ty_in (length (firstn i l)) A = true -> map (fun u => sub_ u m) (firstn i l) = firstn i l' ->
  ok_tm name T D t (typ E i l) -> ok_tm name T G (sub_ t m) (typ E i l').
Proof.
  intros w s found inside e d. unfold typ in *. rewrite found in *. apply (puts G D m t _ _ w s d). rewrite <- e. change (map (fun u => sub_ u m) (firstn i l)) with (map (fun u => subst_tm u (list_sub m)) (firstn i l)).
  rewrite <- list_sub_map. apply (proj1 Syntax.assoc). now rewrite len_list_sub.
Qed.
Definition Row17 := Row 0 17 ++ [sub_ (pf FullyFaithful.ur_) ofa].
Lemma o18m : ok_tm name T OSm (sub_ FullyFaithful.urt ofa) (typ (ctx_of OSe) 18 Row17). Proof. refine (put _ _ _ _ _ _ FullyFaithful.full_ok ofa_ok FullyFaithful.full_at _). vm_compute. reflexivity. Qed.
Lemma o18 : ok_tm name T OS_ (nt oar 18) (typ (ctx_of OSe) 18 oar).
Proof. change (nt oar 18) with (sub_ (sub_ FullyFaithful.urt ofa) oar1). refine (through OS_ OSm (ctx_of OSe) 18 _ Row17 oar oar1 _ OSm_ok oar1_ok eq_refl _ _ o18m); [vm_compute; reflexivity|reflexivity]. Qed.
Print Assumptions o18.
