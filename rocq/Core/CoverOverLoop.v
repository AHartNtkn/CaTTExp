(* The universal cover of S¹ as an instance of the context ON of Core/LoopOverCover.v.

     [at_glue]     the parts of the gluing rule at the arguments of the cover
     [cover_args]  all the arguments, in the empty context
   The terms are large, so no type is compared at the circle: the types are compared over the arity of the
   rule, and carried to the circle by the composition of substitutions ([sel_is]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.CircleMap Core.PullLiftLoops Core.PointValues Core.LoopOverCover Core.GluedCellOver.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
Local Notation psig := (pull_sig (K := name)). Local Notation csig := (ext_sig (K := name) true).
Definition dfa t := subst_tm t glue_args.
Definition rcd i := r_cd oA i.
(* over D: 0 C, 1 U, 2 Z, 3 r, 4 dn, 5 p, 6 dB, 7 A, 8 io *)
Definition fif (t : Tm name) := match t with coh _ _ (sub_extend _ x) => x | _ => t end.
Definition Dio i := fif (rhs (rcd i)). Definition Ddn := dfa (tm odn). Definition DdB := dfa (v 6).
Definition Drho i : eq_ (K := name) := let c := cd_ csig (aP i) in let d := cmp (cPr i) (mp A_ top_ DdB) in path (rcd i) [post_ (eqn (C (aP i)) top_ (tm c) (tm d) (top_cc (C (aP i)) (tm c) (tm d))) (mp top_ two (Dio i))].
Definition Rty : Ty name := eqv (ob 0 7) (tm (cmp (mpv 0 1 3) (mpv 1 7 4))) (tm (cmp (cmp (mpv 0 2 5) (mp (v 2) top_ (v 6))) (mp top_ (v 7) (v 8)))).
Definition Rl i := [C (aP i); UA; A_; tm (cR i); Ddn; tm (cPr i); DdB; two; Dio i].
Lemma Dio_ok i : i < 2 -> ok_tm name T D (Dio i) (hom top_ two).
Proof. intros l. destruct i as [|[|i]]; [| |lia]; apply ctm_sound; vmc. Qed.
Lemma Drho_ok i : i < 2 -> ok_tm name T D (pf (Drho i)) (subst_ty Rty (list_sub (Rl i))).
Proof.
  intros lt. pose proof oA_ok as go. destruct (FamilyOver.r_ok D wD oA go i lt) as [[r rp] rc]. pose proof (pt_ok D oA go i lt) as ga. destruct (Ob_ok D csig (aP i) (right eq_refl) ga) as [q1 q2].
  assert (gb : goodm D (mp A_ top_ DdB)) by (repeat split; apply ctm_sound; vmc).
  assert (gi : goodm D (mp top_ two (Dio i))) by (repeat split; [apply ctm_sound; vmc|apply ctm_sound; vmc|exact (Dio_ok i lt)]).
  assert (gd : goodm D (cmp (cPr i) (mp A_ top_ DdB))) by gx.
  assert (gt : good D (let c := cd_ csig (aP i) in let d := cmp (cPr i) (mp A_ top_ DdB) in eqn (C (aP i)) top_ (tm c) (tm d) (top_cc (C (aP i)) (tm c) (tm d)))).
  { assert (P2 : ctm (ctx_of [star; hom (v 0) top_; hom (v 0) top_]) (top_cc (v 0) (v 1) (v 2)) (eqv (hom (v 0) top_) (v 1) (v 2)) = true) by (vm_compute; reflexivity).
    refine (moved D [star; hom (v 0) top_; hom (v 0) top_] [_; _; _] _ _ _ _ _ P2 _ _ _); [apply closed_sound; vm_compute; reflexivity| |reflexivity|reflexivity].
    unfold list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact (fst (fst q1))|exact (snd q2)|exact (snd gd)]]). constructor. }
  cbv zeta in gt. assert (g : good D (Drho i)) by (unfold Drho; cbv zeta; gx).
  refine (ok_as _ _ _ _ g _). destruct i as [|[|i]]; [| |lia]; vmc.
Qed.
Definition ntt (l : list (Tm name)) i := nth i l (v 0).
(* the 26 entries of Bty's context, from the first 26 arguments l and the 21 others y *)
Definition Sel (l y : list (Tm name)) := [ntt l 0; ntt l 0; top_; top_; ntt l 2; ntt l 3; ntt l 4; ntt l 15; ntt l 16; ntt l 17; ntt l 18; ntt y 0; ntt y 1; ntt y 2; ntt y 2; ntt y 5; ntt y 6; ntt y 7; ntt y 8; ntt y 9; ntt y 10; ntt y 13; ntt y 14; ntt y 15; ntt y 16; ntt y 17].
Definition Selr l y i := [ntt l (5 + i); ntt l 2; ntt l 0; ntt l (7 + i); ntt y 5; ntt l (9 + i); ntt y 6; ntt y 0; ntt y (3 + i)].
Definition bat k l y := subst_ty (nth k Bty star) (list_sub (Sel l y)).
Definition Tys (l y : list (Tm name)) : list (Ty name) := [star; star; hom (ntt y 0) top_; hom top_ (ntt y 0); hom top_ (ntt y 0); bat 5 l y; bat 6 l y; bat 7 l y; bat 8 l y; bat 9 l y; bat 10 l y;
  subst_ty Rty (list_sub (Selr l y 0)); subst_ty Rty (list_sub (Selr l y 1)); bat 11 l y; bat 12 l y; bat 13 l y; bat 14 l y; bat 15 l y; bat 16 l y; hom (ntt l 15) top_;
  eqv (hom (ntt l 15) (ntt y 1)) (comp (ntt l 15) top_ (ntt y 19) (ntt y 1) (ntt y 8)) (ntt y 10)].
Fixpoint alls (y : list (Tm name)) (A : list (Ty name)) : Type := match y, A with t :: y, B :: A => (ok_tm name T empty t B * alls y A)%type | [], [] => unit | _, _ => False end.
Lemma ON_from l y : length l = 26 -> length y = 21 -> ok_sub name T empty (list_sub l) Qlc -> alls y (Tys l y) -> ok_sub name T empty (list_sub (l ++ y)) ON.
Proof.
  intros e1 e2 w h. do 27 (destruct l as [|? l]; try discriminate e1). do 22 (destruct y as [|? y]; try discriminate e2). clear e1 e2. unfold Tys in h. cbn [alls] in h.
  repeat match goal with h : (_ * _)%type |- _ => destruct h end.
  unfold ON, ctx_of, list_sub in *. unfold OMl. cbn [app fold_left] in *.
  rewrite <- app_assoc. rewrite !fold_left_app. cbn [fold_left].
  repeat (apply ok_snoc; [|match goal with d : ok_tm _ _ _ ?y ?A |- ok_tm _ _ _ ?y ?B => let q := fresh in assert (q : A = B) by (vm_compute; reflexivity); exact (eq_rect _ (fun X => ok_tm name T empty y X) d _ q) end]).
  exact w.
Qed.
Lemma Gc_ok : ok_ctx name T Gc. Proof. exact (fst (fst (fst (gluing_ok t_eqv)))). Qed.
Lemma zfa_comp : compose (compose (list_sub QGl) glue_args) Z_auto = list_sub (map zfa QGl). Proof. reflexivity. Qed.
Lemma at_glue t k : k < 17 -> ctm Gc t (subst_ty (nth k Bty star) (list_sub QGl)) = true -> ok_tm name T empty (zfa t) (subst_ty (nth k Bty star) (list_sub (map zfa QGl))).
Proof.
  intros l c. pose proof (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Kernel.kernel_subst _ _ _ D _ _ _ Gc_ok glue_data (ctm_sound _ _ _ c))) as d.
  rewrite <- zfa_comp. change (zfa t) with (subst_tm (subst_tm t glue_args) Z_auto). rewrite <- !(proj1 Syntax.assoc); [exact d|..].
  all: do 17 (destruct k as [|k]; [vm_compute; reflexivity|]); lia.
Qed.
Definition yy := [zfa (v 0); zfa oS; zfa (v 3); az (Dio 0); az (Dio 1); zfa (tm odn); zfa (v 6); zfa (v 14); zfa (tm oiB); zfa (tm oiC); zfa (g_map gg); az (pf (Drho 0)); az (pf (Drho 1)); zfa (pf oth0); zfa (pf oth1); zfa (pf ochi); zfa btG; zfa (pf olCc); zfa ov2; wT; kap_].
Lemma by_D a b : same_t (dfa a) b = true -> zfa a = az b. Proof. intros e. unfold zfa. apply (f_equal (fun x => subst_tm x Z_auto)). exact (same_t_eq _ _ e). Qed.
Lemma sel_is : Sel Qa yy = map zfa QGl.
Proof.
  assert (h0 : zfa (v 5) = Z_) by (vm_compute; reflexivity). assert (h1 : zfa (v 13) = Z_) by (vm_compute; reflexivity). assert (h2 : zfa (v 1) = top_) by (vm_compute; reflexivity). assert (h3 : zfa (v 2) = top_) by (vm_compute; reflexivity).
  assert (h4 : zfa oU = az UA) by (apply by_D; vmc). assert (h5 : zfa (tm oup) = az (tm cUp)) by (apply by_D; vmc). assert (h6 : zfa (tm oleg) = az (tm cLg)) by (apply by_D; vmc).
  assert (h7 : zfa oE = az (nt coE 0)) by (apply by_D; vmc). assert (h8 : zfa (nt (upsS ops) 1) = az (nt coE 1)) by (apply by_D; vmc). assert (h9 : zfa (nt (upsS ops) 2) = az (nt coE 2)) by (apply by_D; vmc). assert (h10 : zfa (pf ogl) = az (nt coE 3)) by (apply by_D; vmc).
  assert (h14 : zfa (v 4) = zfa (v 3)) by (vm_compute; reflexivity).
  unfold QGl. cbn [map]. rewrite h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h14. reflexivity.
Qed.
Lemma bat_is k : bat k Qa yy = subst_ty (nth k Bty star) (list_sub (map zfa QGl)). Proof. unfold bat. now rewrite sel_is. Qed.
Ltac glued := rewrite bat_is; apply at_glue; [lia|vmc].
Lemma rho_z i : i < 2 -> ok_tm name T empty (az (pf (Drho i))) (subst_ty Rty (list_sub (Selr Qa yy i))).
Proof.
  intros l. pose proof (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Drho_ok i l)) as d. rewrite (proj1 Syntax.assoc) in d by (vm_compute; reflexivity).
  assert (e : compose (list_sub (Rl i)) Z_auto = list_sub (Selr Qa yy i)).
  { assert (h : zfa (v 0) = az two) by (vm_compute; reflexivity). unfold Selr. change (ntt yy 0) with (zfa (v 0)). rewrite h. destruct i as [|[|i]]; [| |lia]; reflexivity. }
  rewrite e in d. exact d.
Qed.
Lemma hS : zfa oS = Sc. Proof. vm_compute; reflexivity. Qed.
Lemma hb : zfa (tm oiB) = base_. Proof. vm_compute; reflexivity. Qed.
Lemma hp : zfa (g_map gg) = piE. Proof. reflexivity. Qed.
Lemma h2 : zfa (v 0) = az two. Proof. vm_compute; reflexivity. Qed.
Lemma q_5 : ok_tm name T empty (zfa (tm odn)) (bat 5 Qa yy). Proof. glued. Qed.
Lemma q_6 : ok_tm name T empty (zfa (v 6)) (bat 6 Qa yy). Proof. glued. Qed.
Lemma q_7 : ok_tm name T empty (zfa (v 14)) (bat 7 Qa yy). Proof. glued. Qed.
Lemma q_8 : ok_tm name T empty (zfa (tm oiB)) (bat 8 Qa yy). Proof. glued. Qed.
Lemma q_9 : ok_tm name T empty (zfa (tm oiC)) (bat 9 Qa yy). Proof. glued. Qed.
Lemma q_10 : ok_tm name T empty (zfa (g_map gg)) (bat 10 Qa yy). Proof. glued. Qed.
Lemma q_11 : ok_tm name T empty (zfa (pf oth0)) (bat 11 Qa yy). Proof. glued. Qed.
Lemma q_12 : ok_tm name T empty (zfa (pf oth1)) (bat 12 Qa yy). Proof. glued. Qed.
Lemma q_13 : ok_tm name T empty (zfa (pf ochi)) (bat 13 Qa yy). Proof. glued. Qed.
Lemma q_14 : ok_tm name T empty (zfa (btG)) (bat 14 Qa yy). Proof. glued. Qed.
Lemma q_15 : ok_tm name T empty (zfa (pf olCc)) (bat 15 Qa yy). Proof. glued. Qed.
Lemma q_16 : ok_tm name T empty (zfa (ov2)) (bat 16 Qa yy). Proof. glued. Qed.
Lemma io_z i : i < 2 -> ok_tm name T empty (az (Dio i)) (hom top_ (ntt yy 0)).
Proof. intros l. pose proof (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Dio_ok i l)) as d. change (ntt yy 0) with (zfa (v 0)). rewrite h2. exact d. Qed.
Lemma kap_z : ok_tm name T empty kap_ (eqv (hom zE_ (ntt yy 1)) (comp zE_ top_ wT (ntt yy 1) (ntt yy 8)) (ntt yy 10)).
Proof. change (ntt yy 1) with (zfa oS). change (ntt yy 8) with (zfa (tm oiB)). change (ntt yy 10) with (zfa (g_map gg)). rewrite hS, hb, hp. exact kap_ok. Qed.
Lemma q_0 : (ok_tm name T empty (zfa (v 0)) star * ok_tm name T empty (zfa oS) star * ok_tm name T empty (zfa (v 3)) (hom (ntt yy 0) top_))%type.
Proof. change (ntt yy 0) with (zfa (v 0)). repeat split; apply ctm_sound; vmc. Qed.
Lemma yy_ok : alls yy (Tys Qa yy).
Proof.
  exact (fst (fst q_0), (snd (fst q_0), (snd q_0, (io_z 0 l02, (io_z 1 l12, (q_5, (q_6, (q_7, (q_8, (q_9, (q_10, (rho_z 0 l02, (rho_z 1 l12, (q_11, (q_12, (q_13, (q_14, (q_15, (q_16, (wT_ok, (kap_z, tt))))))))))))))))))))).
Qed.
Definition ONz := Qa ++ yy.
Theorem cover_args : ok_sub name T empty (list_sub ONz) ON. Proof. exact (ON_from Qa yy eq_refl eq_refl Qa_ok yy_ok). Qed.
Print Assumptions cover_args.
