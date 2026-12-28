(* The two usual forms of the cells of a morphism, and of a lift, are the same.

   Core/Desc.v writes the cells σ_k ≡ [σ] ; υ_k of a lift into a pullback with `usual_lift_cell_at` of
   Core/Structures.v, which takes them from (nat) at the operation. Core/PointMorphisms.v and Core/PushMaps.v use another
   derivation ([lk], [lkS]), through (nat) at a constant target. Over any morphism h : σ → τ the two agree. This is
   (nat) again, and at h = 1 both are a unit cell of CaTT.
     [same_cell_up], [same_cell_down]   for the projections of a pullback
     [same_cell_l], [same_cell_r]       for the legs of a pushout
     [lift_condition]                   the condition of a lift into a pullback, in the cells of Core/Desc.v *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
From CaTTExp Require Import Core.PullUnit.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell).
(* the usual form of the kernel at the entry k, for σ, τ, h as lists *)
Definition ucl q (E : Ctx name) k (ps sg ta hs : list (Tm name)) : Tm name := match lookup E k with
  | Some A => usual_cell n_st n_cell (fun _ _ => false) (fun _ => n_st (mk_st s_form true 0 0)) q E k A (list_sub (ps ++ sg)) (list_sub (ps ++ ta)) (fun i => nt hs (i - q)) (fun i => nt hs (i - q)) | None => v 0 end.
Definition subl (t : Tm name) : list (Tm name) := match t with former _ _ s | coh _ _ s => (fix go s := match s with sub_empty => [] | sub_extend s x => go s ++ [x] end) s | _ => [] end.
Definition hdix (t : Tm name) : Data name := match t with former _ ix _ => ix | _ => d_nil end.
(* 1. The two forms at the component k of a morphism h : σ → τ of points of a pullback, F the target; and at h = 1 *)
Section Last.
Variables (k : nat) (F : Tm name).
Let ps := Row 0 5. Let sg := Row 5 4. Let ta := Row 9 4. Let hs := Row 13 4.
Definition uO := usual_op 5 PS k ps sg ta hs F.
Definition uK := ucl 5 PS k ps sg ta hs.
Definition uC_ := eqv (eq_ty uO) (pf uO) uK.
Let on := ones 5 PS 9.
Definition uK1 := ucl 5 PS k ps sg sg on.
Definition uDl : list (Ty name) := let X := mp (v 0) (v 1) (v 2) in let x1 := comp (v 0) (v 0) (one_ (v 0)) (v 1) (v 2) in
  [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) x1; eqv (eqv (ob 0 1) (v 3) (v 2)) (v 4) (trans_eq n_cell (v 0) (v 1) (v 3) x1 (v 2) (v 5) (unit_swap n_cell true false (v 0) (v 1) (v 2)));
   eqv (ob 0 1) (v 2) x1; eqv (eqv (ob 0 1) (v 2) x1) (v 7) (pf (turn (one_l X)))].
Definition uB_ := let W := v 5 in let x := nt sg (k - 5) in let l := subl uK1 in let F1 := nt l 5 in
  under uDl (eqv (ob 0 1) (v 2) (comp (v 0) (v 0) (one_ (v 0)) (v 1) (v 2))) (v 7) (back_eq n_cell (v 0) (v 1) (v 2) (v 3) (comp (v 0) (v 0) (one_ (v 0)) (v 1) (v 2)) (v 4) (v 5))
    [W; F; x; nt l 3; F1; nt l 6; kn_beta 5 (hdix F1) (firstn (S k) (subl F1) ++ [last (subl F1) (v 0)]); pf (usual_op 5 PS k ps sg sg on F); usual_one 5 PS k ps sg F].
Definition uN := former (n_st (mk_st s_nat true 5 0)) (d_ctx PS [] (d_ty uC_ d_nil)) (list_sub (Row 0 17 ++ [uB_])).
End Last.
(* at the lift of a point: the cell σ_k ≡ [σ] ; υ_k that Core/Desc.v writes is the one of Core/PointMorphisms.v *)
Definition kl k := usual_lift_cell_at n_st n_cell (fun _ _ => false) (fun _ => n_st (mk_st s_form true 0 0)) false 5 k (sig_ix (pull_sig (K := name))) (list_sub (Row 0 9)).
Definition lkl k F := lk 5 PS (Row 0 5) (Row 5 4) k F.
Definition ulk k F := sub_ (uN k F) (Row 0 9 ++ last_all n_st 5 PS (Row 0 5) ++ last_lifts n_st 5 PS (Row 0 5) (Row 5 4)).
Theorem same_cell_up : ok_tm name T PS (ulk 6 (v 0)) (eqv (eq_ty (lkl 6 (v 0))) (pf (lkl 6 (v 0))) (kl 6)). Proof. apply ctm_sound. vmc. Qed.
Theorem same_cell_down : ok_tm name T PS (ulk 7 (v 3)) (eqv (eq_ty (lkl 7 (v 3))) (pf (lkl 7 (v 3))) (kl 7)). Proof. apply ctm_sound. vmc. Qed.
(* 2. The same for a map out of a pushout, k = 6 or 7 *)
Section First.
Variable k : nat.
Let ps := Row 0 5. Let sg := Row 5 4. Let ta := Row 9 4. Let hs := Row 13 4.
Definition wO := uf_ k ps sg ta hs.
Definition wC_ := eqv (eq_ty wO) (pf wO) (ucl 5 SH k ps sg ta hs).
Definition wx1 := comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1)).
Definition wDl : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) wx1; eqv (ob 0 1) (v 3) (v 2); eqv (eqv (ob 0 1) (v 3) wx1) (v 4) (trans_eq n_cell (v 0) (v 1) (v 3) (v 2) wx1 (v 5) (unit_swap n_cell false true (v 0) (v 1) (v 2)));
   eqv (ob 0 1) wx1 (v 2); eqv (eqv (ob 0 1) wx1 (v 2)) (v 7) (pf (one_r (mp (v 0) (v 1) (v 2))))].
Definition wB_ := let x := nt sg (k - 5) in let l := subl (ucl 5 SH k ps sg sg onS) in let F1 := nt l 5 in
  under wDl (eqv (ob 0 1) wx1 (v 2)) (v 7) (back_eq n_cell (v 0) (v 1) wx1 (v 3) (v 2) (v 4) (v 5))
    [srcF k; v 5; x; nt l 3; F1; nt l 6; kn_beta 5 (hdix F1) (firstn (S k) (subl F1) ++ [last (subl F1) (v 0)]); pf (uf_ k ps sg sg onS); uf1 k].
Definition wN := former (n_st (mk_st s_nat true 5 0)) (d_ctx SH [] (d_ty wC_ d_nil)) (list_sub (Row 0 17 ++ [wB_])).
(* at the lift *)
Definition wkl := usual_lift_cell_at n_st n_cell (fun _ _ => false) (fun _ => n_st (mk_st s_form true 0 0)) true 5 k (sig_ix (push_sig (K := name))) (list_sub (Row 0 9)).
Definition wlk := lkS ps sg (k - 6).
Definition wulk := sub_ wN (ps ++ upsS ps ++ sg ++ lcS ps sg).
Definition wulk_ty := eqv (eq_ty wlk) (pf wlk) wkl.
End First.
Definition wD_ok : ok_ctx name T (ctx_of wDl). Proof. apply closed_sound. vmc. Qed.
Theorem same_cell_l : ok_tm name T SH (wulk 6) (wulk_ty 6). Proof. apply ctm_sound. vmc. Qed.
Theorem same_cell_r : ok_tm name T SH (wulk 7) (wulk_ty 7). Proof. apply ctm_sound. vmc. Qed.
(* 3. The condition of a lift, σ_c ≡ the two usual cells and υ_c, for the usual cells of Core/Desc.v. Over PS: 0 E, 1 S, 2 p, 3 A, 4 i, 5 W, 6 e, 7 x, 8 c *)
Definition uEv := Uo 5 PS (Row 0 5). Definition uh := mp (v 5) uEv (lft 5 PS (Row 0 5) (Row 5 4)). Definition uu := mp uEv (v 0) (gn 5 PS (Row 0 5) 6). Definition ud := mp uEv (v 3) (gn 5 PS (Row 0 5) 7).
Definition upp := mpv 0 1 2. Definition uii := mpv 3 1 4. Definition ucl8 : eq_ (K := name) := eqn uEv (v 1) (tm (cmp uu upp)) (tm (cmp ud uii)) (gn 5 PS (Row 0 5) 8).
Definition kd k F : eq_ := let e := lkl k F in eqn (from e) (to e) (lhs e) (rhs e) (kl k).
Definition ucd (a b : eq_ (K := name)) := path (post_ a upp) [assoc uh uu upp; pre_ uh ucl8; turn (assoc uh ud uii); turn (post_ b uii)].
(* f₀ ≡ … ≡ f₅ with the first cell and the last replaced by equal ones; the last is written backwards *)
Definition wpost (a b : eq_ (K := name)) (al : Tm name) (h : map_ (K := name)) : Tm name :=
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); star; ob 1 7]
    (eq_ty (post_ (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) (mpv 1 7 8))) (pf (post_ (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) (mpv 1 7 8))) (pf (post_ (eqn (v 0) (v 1) (v 2) (v 3) (v 5)) (mpv 1 7 8)))
    [from a; to a; lhs a; rhs a; pf a; pf b; al; cod_ h; tm h].
Definition ends5 (a a' : eq_ (K := name)) (al : Tm name) (m1 m2 m3 b b' : eq_ (K := name)) (be : Tm name) : Tm name := let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); ob 0 1; eqv (ob 0 1) (v 7) (v 9); ob 0 1; eqv (ob 0 1) (v 11) (v 9);
     ob 0 1; eqv (ob 0 1) (v 13) (v 11); eqv (ob 0 1) (v 13) (v 11); eqv (eqv (ob 0 1) (v 13) (v 11)) (v 14) (v 15)] in
  let S a b := path (e 2 3 a) [e 3 7 8; e 7 9 10; turn (e 11 9 12); turn (e 13 11 b)] in
  under D (eq_ty (S 4 14)) (pf (S 4 14)) (pf (S 5 15))
    [from a; to a; lhs a; rhs a; pf a; pf a'; al; rhs m1; pf m1; rhs m2; pf m2; lhs m3; pf m3; lhs b; pf b; pf b'; be].
Definition lsd0 : Tm name := let a := lkl 6 (v 0) in let b := lkl 7 (v 3) in let a' := kd 6 (v 0) in let b' := kd 7 (v 3) in
  ctr (ls_ (Row 0 5) (Row 5 4)) (ends5 (post_ a upp) (post_ a' upp) (wpost a a' (ulk 6 (v 0)) upp) (assoc uh uu upp) (pre_ uh ucl8) (assoc uh ud uii) (post_ b uii) (post_ b' uii) (wpost b b' (ulk 7 (v 3)) uii))
   (eqn (v 5) (v 1) (tm (cmp (mpv 5 0 6) upp)) (tm (cmp (mpv 5 3 7) uii)) (v 8)) (ucd a b) (ucd a' b').
Theorem lift_condition : ok_tm name T PS lsd0 (eqt_ (eqn (v 5) (v 1) (tm (cmp (mpv 5 0 6) upp)) (tm (cmp (mpv 5 3 7) uii)) (v 8)) (ucd (kd 6 (v 0)) (kd 7 (v 3)))). Proof. apply ctm_sound. vmc. Qed.
(* at a lift σ into the pullback ps *)
Definition lkd ps sg k F : eq_ := let e := lk 5 PS ps sg k F in eqn (from e) (to e) (lhs e) (rhs e) (sub_ (kl k) (ps ++ sg)).
Definition lsd ps sg := sub_ lsd0 (ps ++ sg).
Definition lkSd ps sg i : eq_ (K := name) := let e := lkS ps sg i in eqn (from e) (to e) (lhs e) (rhs e) (sub_ (wkl (6 + i)) (ps ++ sg)).
Definition lkS_same ps sg i := sub_ (wulk (6 + i)) (ps ++ sg).
Print Assumptions lift_condition. Print Assumptions same_cell_l. Print Assumptions same_cell_r.
