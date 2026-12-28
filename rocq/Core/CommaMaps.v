(* Maps into the comma object, and the cells between them.

   The comma object of p : E → X is the last structure ([comma_sig] of Core/FibData.v) with y : W → E, x : W → X
   and a cell r : y ; p → x. Let σ and τ be such points, h : W → W′, and y ≡ h ; y′, x ≡ h ; x′ two cells along
   which r is carried to h ◃ r′ ([agree_d]). Then h ; [τ] ≡ [σ] ([comma_fuse], CF),
   and [cod_at] says what this cell is after the universal map to X. Core/PullLifts.v has this for the
   base change, where the last cell is ≡; here it is →. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. The kernel's component of a morphism at r is r carried along the two others *)
Definition CS := comma_sig (K := name).
Definition s6 := Row 3 3. Definition t6 := Row 6 3. Definition h6 := Row 9 3.
Definition s7 := Row 3 4. Definition t7 := Row 7 3. Definition h7 := Row 10 3.
(* m : f → g moved along a : f ≡ f′ and b : g ≡ g′ *)
Definition cvd (W X f g m f' a g' b : Tm name) := carry W X f' g' f g (sym_ n_cell W X f f' a) (sym_ n_cell W X g g' b) m.
Definition Uy ps sg ta hs := usual_op 3 CS 4 ps sg ta hs (nt ps 0). Definition Uxx ps sg ta hs := usual_op 3 CS 5 ps sg ta hs (nt ps 1).
(* the two ends: σ_y ; p ≡ h ; (τ_y ; p), from u : σ_y ≡ h ; τ_y *)
Definition ye (ps sg ta : list (Tm name)) h u := side (nt ps 0) (nt ps 1) (nt ps 2) (mp (nt sg 0) (nt ta 0) h) u (mp (nt ta 0) (nt ps 0) (nt ta 1)).
Definition RVd ps sg ta hs := let a := ye ps sg ta (nt hs 0) (Uy ps sg ta hs) in let b := Uxx ps sg ta hs in
  cvd (nt sg 0) (nt ps 1) (lhs a) (lhs b) (nt sg 3) (rhs a) (pf a) (rhs b) (pf b).
Definition Ccd := eqv (raw_t 3 CS 6) (raw_c 3 CS 6) (RVd (Row 0 3) s7 t7 h7).
Definition hs1d := ones 3 CS 6.
Definition A6 := match lookup CS 6 with Some A => A | None => star end.
Definition p0d := whisk n_st n_cell Kernel.bare_same Kernel.multimap 3 CS (ids 7) (ids 7) (fun k => unit_ star (v k)) (one_at n_st n_cell Kernel.bare_same Kernel.multimap 3 CS) A6 (v 6).
Definition nbd := kn_beta 3 (raw_head 3 CS 6 A6) (Row 0 6 ++ [p0d]).
Definition Cond := subst_ty Ccd (list_sub (Row 0 7 ++ s6 ++ hs1d)).
(* at h = 1 *)
Definition u1d k F := usual_one 3 CS k (Row 0 3) s7 F.
Definition tr3 W X f g x y z q r := CocartesianForm.trans_ n_cell W X f g x y z q r.
Definition Dwd : list (Ty name) := [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3); ot 2; eqv (ot 2) (v 5) (ou 2); ot 3; eqv (ot 3) (v 7) (ou 3)].
Definition rvd_one := under Dwd (arr (ob 0 1) (opv 2) (opv 3)) (lwhisker (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) (v 3) (v 4)) (cvd (v 0) (v 1) (v 2) (v 3) (v 4) (opv 2) (v 5) (opv 3) (v 7))
  [v 3; v 1; comp (v 3) (v 0) (v 4) (v 1) (v 2); v 5; v 6; pf (ye (Row 0 3) s7 s6 (nt hs1d 0) (Uy (Row 0 3) s7 s6 hs1d));
   side_one (v 3) (v 0) (v 4) (v 1) (v 2) (pf (Uy (Row 0 3) s7 s6 hs1d)) (u1d 4 (v 0)); pf (Uxx (Row 0 3) s7 s6 hs1d); u1d 5 (v 1)].
Definition bCd := match Cond with eqv (arr _ a b) x y => tr3 (v 3) (v 1) a b x p0d y nbd rvd_one | _ => v 0 end.
Definition Rcd := former (n_st (mk_st s_nat true 3 0)) (over_frame (Brep.take 6 CS) A6 Ccd) (list_sub (Row 0 13 ++ [bCd])).
(* 2. The morphism and the cell. E, X, p; W, y, x, r; W′, y′, x′, r′; h; y ≡ h ; y′; x ≡ h ; x′; r carried is h ◃ r′ *)
Section CommaMor.
Context (ps sg ta : list (Tm name)) (h : Tm name) (ue ux : eq_ (K := name)) (KK : Tm name).
Let W := nt sg 0. Let W' := nt ta 0. Let E0 := nt ps 0. Let X := nt ps 1. Let p := nt ps 2.
Definition yp t := comp (nt t 0) E0 (nt t 1) X p.
Definition hr := lwhisker W W' h X (yp ta) (nt ta 2) (nt ta 3).
Definition cvs (a b : eq_ (K := name)) := cvd W X (yp sg) (nt sg 2) (nt sg 3) (rhs a) (pf a) (rhs b) (pf b).
Definition agree_d := eqv (arr (hom W X) (rhs (ye ps sg ta h ue)) (rhs ux)) (cvs (ye ps sg ta h ue) ux) hr.
Definition hed := raw_op 3 CS 4 ps sg ta [h] E0 ue. Definition hxd := raw_op 3 CS 5 ps sg ta [h; hed] X ux.
Definition hd3 := [h; hed; hxd].
Definition nnd := under [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7);
     eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (arr (ob 0 1) (v 5) (v 7))
   (cvd (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cvd (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Definition hcd : Tm name := let ar := list_sub (ps ++ sg ++ firstn 3 ta ++ hd3) in
  let u2 := Uy ps sg ta hd3 in let a := ye ps sg ta h ue in let a' := ye ps sg ta h u2 in let b' := Uxx ps sg ta hd3 in
  let f' := rhs a in let g' := rhs ux in
  tr3 W X f' g' (subst_tm (lhs_of Ccd) ar) (cvs a' b') hr (subst_tm Rcd ar)
   (tr3 W X f' g' (cvs a' b') (cvs a ux) hr
     (nnd [W; X; yp sg; nt sg 2; nt sg 3; f'; pf a; g'; pf ux; pf a'; sg_ ps sg ta h E0 (nt sg 1) p (nt ta 1) (pf u2) (pf ue) (uo 3 CS 4 ps sg ta hd3 E0 ue); pf b'; uo 3 CS 5 ps sg ta hd3 X ux]) KK).
Definition hd4 := hd3 ++ [hcd].
(* h ; [τ] ≡ [σ] *)
Definition comma_fuse := fuse_ 3 CS ps sg ta hd4.
End CommaMor.
Definition Md0 : list (Ty name) := map (fun i => match lookup CS i with Some A => A | None => star end) (seq 0 7).
Definition Md1 := Md0 ++ map (fun i => match lookup CS (3 + i) with Some A => subst_ty A (list_sub (Row 0 3 ++ Row 7 4)) | None => star end) (seq 0 4) ++
  [ob 3 7; eqv (ob 3 0) (v 4) (comp (v 3) (v 7) (v 11) (v 0) (v 8)); eqv (ob 3 1) (v 5) (comp (v 3) (v 7) (v 11) (v 1) (v 9))].
Definition UEd := eqn (v 3) (v 0) (v 4) (comp (v 3) (v 7) (v 11) (v 0) (v 8)) (v 12). Definition UXd := eqn (v 3) (v 1) (v 5) (comp (v 3) (v 7) (v 11) (v 1) (v 9)) (v 13).
Definition Md := Md1 ++ [agree_d (Row 0 3) (Row 3 4) (Row 7 4) (v 11) UEd UXd].
Definition CF := comma_fuse (Row 0 3) (Row 3 4) (Row 7 4) (v 11) UEd UXd (v 14).
(* 3. what the fused cell is after cod *)
Definition cod_at ps sg ta h ue ux KK : Tm name := let hs := hd4 ps sg ta h ue ux KK in let F := nt ps 1 in
  let a := subst_tm (fuse_at_g 3 CS 5 (v 1)) (list_sub (ps ++ sg ++ ta ++ hs)) in
  let W := nt sg 0 in let hm := mp W (nt ta 0) h in let L := assoc hm (mp (nt ta 0) (Uo 3 CS ps) (lft 3 CS ps ta)) (mp (Uo 3 CS ps) F (gn 3 CS ps 5)) in
  let P := path L [pre_ hm (turn (lk 3 CS ps ta 5 F))] in let Q := lk 3 CS ps sg 5 F in let u' := usual_op 3 CS 5 ps sg ta hs F in
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 4); ob 0 1; eqv (ob 0 1) (v 3) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 4 8) [turn (e 3 4 i); e 3 9 10]) in
  let c := under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [W; F; lhs P; nt sg 2; rhs ux; pf u'; pf ux; uo 3 CS 5 ps sg ta (hd3 ps sg ta h ue ux) F ux; pf P; rhs Q; pf Q] in
  ctr a c (at_k 3 CS ps sg ta hs 5 F) (path P [turn u'; Q]) (path P [turn ux; Q]).
Definition cod_at' ps sg ta h ux : eq_ := let F := nt ps 1 in let hm := mp (nt sg 0) (nt ta 0) h in
  path (path (assoc hm (mp (nt ta 0) (Uo 3 CS ps) (lft 3 CS ps ta)) (mp (Uo 3 CS ps) F (gn 3 CS ps 5))) [pre_ hm (turn (lk 3 CS ps ta 5 F))]) [turn ux; lk 3 CS ps sg 5 F].
Definition cod_ty ps sg ta h ue ux KK := let e := at_k 3 CS ps sg ta (hd4 ps sg ta h ue ux KK) 5 (nt ps 1) in eqv (eq_ty e) (pf e) (pf (cod_at' ps sg ta h ux)).
Theorem Md_ok : ok_ctx name T (ctx_of Md). Proof. apply closed_sound. vmc. Qed.
Theorem comma_fuse_ok : good (ctx_of Md) CF. Proof. apply good_sound. vmc. Qed.
Theorem cod_at_ok : ok_tm name T (ctx_of Md) (cod_at (Row 0 3) (Row 3 4) (Row 7 4) (v 11) UEd UXd (v 14)) (cod_ty (Row 0 3) (Row 3 4) (Row 7 4) (v 11) UEd UXd (v 14)).
Proof. apply ctm_sound. vmc. Qed.
Print Assumptions comma_fuse_ok.
