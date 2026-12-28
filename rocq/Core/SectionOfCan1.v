(* The map can : L → E from the object glued from the restrictions of E has a section, first part.

   For p : E → S over S = B ⊔_A C with the data of Fib(S), Core/GluedSections.v gives a map E → F over E, for any F with
   maps from the pieces. Here it is used at F := L, over the context of Core/LegsOfFamily.v ([section_G]).
   The terms of Core/GluedSections.v are never computed: a statement is moved along a substitution by its type
   ([move_back], [at_term]). *)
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
(* 1. The section, for any terms s, c of the types of the two theorems of Core/GluedSections.v *)
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
(* back : E → L, and back ; can ≡ 1. The terms are not computed when the statement is moved *)
Definition wts L c b := eqv (hom (v 5) (v 5)) (comp (v 5) L b (v 5) c) (unit_ star (v 5)).
Definition is_back G L c s q := (ok_tm name T G s (hom (v 5) L) * ok_tm name T G q (wts L c s))%type.
Lemma wts_subst L c b (r : Sub name) : sub_lookup r 5 = v 5 -> subst_ty (wts L c b) r = wts (subst_tm L r) (subst_tm c r) (subst_tm b r).
Proof. intros e. unfold wts. cbn. now rewrite !e. Qed.
Lemma move_back G D l i j L c s q : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> sub_ (v 5) l = v 5 -> sub_ (v i) l = L -> sub_ (v j) l = c ->
  is_back D (v i) (v j) s q -> is_back G L c (sub_ s l) (sub_ q l).
Proof.
  intros w o e5 eL ec [ds dq]. split.
  - refine (puts G D l s _ _ w o ds _). cbn. change (arr star (sub_ (v 5) l) (sub_ (v i) l) = hom (v 5) L). now rewrite e5, eL.
  - refine (puts G D l q _ _ w o dq _). rewrite (wts_subst _ _ _ _ e5). change (wts (sub_ (v i) l) (sub_ (v j) l) (sub_ s l) = wts L c (sub_ s l)). now rewrite eL, ec.
Qed.
Lemma sect_W s c : ok_tm name T Kf s (hom (v 5) (v 7)) -> ok_tm name T Kf c (retracts s) -> is_back VW (v 13) (v 14) (sub_ s vkf) (sub_ c vkf).
Proof. intros ds dc. apply (move_back VW Kf vkf 7 8); [exact Kf_ok|exact vkf_ok|vm_compute; reflexivity..|split; [exact ds|exact dc]]. Qed.
(* 2. The variables 29 and 30. VT with the last variable of VW at 29 *)
Definition VGl := VTl ++ [vtb 55]. Definition VG := ctx_of VGl.
Lemma VG_ok : ok_ctx name T VG. Proof. apply closed_sound. vmc. Qed.
Lemma vlaG_ok : ok_sub name T VG (list_sub vla) (ctx_of LAl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma zdu_ok : ok_tm name T (ctx_of LAl) (pf zdu) (eq_ty zdu) * ok_tm name T (ctx_of LAl) (pf zdd) (eq_ty zdd). Proof. split; apply ctm_sound; vmc. Qed.
Lemma s8 : ok_tm name T VG (sub_ (pf zdu) vla) (typ S0 8 vsc). Proof. refine (put VG (ctx_of LAl) vla _ _ _ LA_ok vlaG_ok (fst zdu_ok) _). vm_compute. reflexivity. Qed.
Lemma s9 : ok_tm name T VG (sub_ (pf zdd) vla) (typ S0 9 vsc). Proof. refine (put VG (ctx_of LAl) vla _ _ _ LA_ok vlaG_ok (snd zdu_ok) _). vm_compute. reflexivity. Qed.
Lemma s10 : ok_tm name T VG (sub_ zpf vla) (typ S0 10 vsc). Proof. refine (put VG (ctx_of LAl) vla _ _ _ LA_ok vlaG_ok zpf_ok _). vm_compute. reflexivity. Qed.
Lemma vsc_ok : ok_sub name T VG (list_sub vsc) S0. Proof. apply (args_known _ _ [8; 9; 10]); [vmc|exact (s8, (s9, (s10, tt)))]. Qed.
(* the terms c and q of the types of [same_components], moved to VG *)
Definition Qc := eqv (hom (v 5) jP) (v 6) (v 7).
Definition Qq := eqt_ (post_ (eqn (v 5) jP (v 6) (v 7) (v 11)) jup) mdu.
Definition A29 := match lookup VW 29 with Some A => A | _ => star end. Definition A30 := match lookup VW 30 with Some A => A | _ => star end.
Lemma A29_is : eqb_ty name Kernel.bare_same (subst_ty Qc (list_sub vsc)) (subst_ty A29 (list_sub (Row 0 29))) = true. Proof. vm_compute. reflexivity. Qed.
Lemma A30_is : eqb_ty name Kernel.bare_same (subst_ty Qq (list_sub (vsc ++ [v 29]))) A30 = true. Proof. vm_compute. reflexivity. Qed.
Lemma vsc_in : forallb (tm_in 29) vsc = true. Proof. vm_compute. reflexivity. Qed.
Lemma eq_same A B : eqb_ty name Kernel.bare_same A B = true -> A = B. Proof. apply (proj1 (eqb_sound name Kernel.bare_same (same_name_sound name T))). Qed.
Lemma snoc_sub (l : list (Tm name)) t : list_sub (l ++ [t]) = sub_extend (list_sub l) t. Proof. unfold list_sub. now rewrite fold_left_app. Qed.
Lemma row_ids n : list_sub (Row 0 n) = ids n.
Proof. induction n as [|n IH]; [reflexivity|]. unfold Row in *. rewrite seq_S, map_app. cbn [map]. now rewrite snoc_sub, IH. Qed.
(* what is said over a variable, at a term *)
Lemma at_term n (l : list (Tm name)) x A : forallb (tm_in n) l = true -> ty_in (S (length l)) A = true ->
  subst_ty (subst_ty A (list_sub (l ++ [v n]))) (list_sub (Row 0 n ++ [x])) = subst_ty A (list_sub (l ++ [x])).
Proof.
  intros h i. rewrite (proj1 Syntax.assoc) by (rewrite len_list_sub, length_app; cbn; rewrite Nat.add_1_r; exact i). f_equal.
  rewrite list_sub_map, map_app. cbn [map]. rewrite !snoc_sub. f_equal.
  - f_equal. rewrite forallb_forall in h. rewrite <- (map_id l) at 2. apply map_ext_in. intros t e. rewrite row_ids, (proj1 (proj2 unused)) by (rewrite ids_len; exact (h t e)). apply (subst_ids n).
  - rewrite row_ids. cbn [subst_tm sub_lookup]. now rewrite ids_len, Nat.eqb_refl.
Qed.
Definition Ai i := match lookup VW i with Some A => A | None => star end.
Lemma typ_is i l : typ VW i l = subst_ty (Ai i) (list_sub (firstn i l)).
Proof. unfold typ, Ai. now destruct (lookup VW i). Qed.
Lemma Qq_in : ty_in 12 Qq = true. Proof. vm_compute. reflexivity. Qed.
Lemma VW_is : VW = extend (extend (extend VT (Ai 29)) (Ai 30)) (Ai 31). Proof. reflexivity. Qed.
Lemma rowT_ok : ok_sub name T VG (list_sub (Row 0 29)) VT. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma A31_in : ty_in 29 (Ai 31) = true. Proof. vm_compute. reflexivity. Qed.
Lemma last_ok : ok_tm name T VG (v 29) (subst_ty (Ai 31) (list_sub (Row 0 29))). Proof. apply ctm_sound. vmc. Qed.
Section Fill_W.
Variables c q : Tm name.
Hypotheses (dc : ok_tm name T S0 c Qc) (dq : ok_tm name T S0 q (subst_ty Qq (list_sub (Row 0 11 ++ [c])))).
Definition vwa := Row 0 29 ++ [sub_ c vsc; sub_ q vsc; v 29].
Lemma w29 : ok_tm name T VG (sub_ c vsc) (typ VW 29 vwa).
Proof. rewrite typ_is. change (firstn 29 vwa) with (Row 0 29). refine (puts VG S0 vsc c _ _ S0_ok vsc_ok dc _). exact (eq_same _ _ A29_is). Qed.
Lemma w30 : ok_tm name T VG (sub_ q vsc) (typ VW 30 vwa).
Proof.
  rewrite typ_is. change (firstn 30 vwa) with (Row 0 29 ++ [sub_ c vsc]). refine (puts VG S0 vsc q _ _ S0_ok vsc_ok dq _).
  change (Ai 30) with A30. rewrite <- (eq_same _ _ A30_is), (at_term 29 vsc (sub_ c vsc) Qq vsc_in Qq_in).
  rewrite (proj1 Syntax.assoc) by (rewrite len_list_sub; exact Qq_in). reflexivity.
Qed.
Lemma vwa_ok : ok_sub name T VG (list_sub vwa) VW.
Proof.
  rewrite VW_is. unfold vwa. change (Row 0 29 ++ [sub_ c vsc; sub_ q vsc; v 29]) with (((Row 0 29 ++ [sub_ c vsc]) ++ [sub_ q vsc]) ++ [v 29]). rewrite !snoc_sub.
  pose proof w29 as a. pose proof w30 as b. rewrite typ_is in a, b. change (firstn 29 vwa) with (Row 0 29) in a. change (firstn 30 vwa) with (Row 0 29 ++ [sub_ c vsc]) in b. rewrite snoc_sub in b.
  apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [exact rowT_ok|exact a]|exact b]|].
  rewrite !(proj1 unused) by (cbn [sub_len]; rewrite ?len_list_sub; exact A31_in). exact last_ok.
Qed.
Lemma sect_G s c' : is_back VW (v 13) (v 14) s c' -> is_back VG (v 13) (v 14) (sub_ s vwa) (sub_ c' vwa).
Proof. apply (move_back VG VW vwa 13 14); [exact VW_ok|exact vwa_ok|reflexivity..]. Qed.
End Fill_W.
Definition Gback := sub_ (sub_ sect vkf) (vwa (pf mth0) mup0). Definition Gcell := sub_ (sub_ sect_cell vkf) (vwa (pf mth0) mup0).
Lemma dq0 : ok_tm name T S0 mup0 (subst_ty Qq (list_sub (Row 0 11 ++ [pf mth0]))). Proof. refine (ok_as _ _ _ _ (snd (fst same_components)) _). vm_compute. reflexivity. Qed.
Theorem section_G : is_back VG (v 13) (v 14) Gback Gcell.
Proof. exact (sect_G (pf mth0) mup0 (fst (fst same_components)) dq0 _ _ (sect_W _ _ (snd (fst glued_section)) (snd glued_section))). Qed.
Print Assumptions section_G.
