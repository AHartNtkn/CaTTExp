(* Maps out of the object D with two parallel arrows on W, and when two of them are equal. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.Cylinder Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* Maps out of the object with two arrows between the same maps: s, t : W → X and i, i′ : s → t, as a first structure. As in Core/Cylinder.v, for each of the two arrows (a = 0, 1). *)
Definition DY : Ctx name := ctx_of [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3].
Definition eD k := Brep.take k DY.
Definition Fd_ k (ps sg ta hs : list (Tm name)) : eq_ := let F := v 0 in let m := k - 1 in let E0 := eD k in let on := map (fun t => subst_tm t (list_sub (ps ++ sg))) (ones 1 DY k) in
  let W := nt ps 0 in let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in let x := mp W (nt sg 0) (nt sg m) in
  eqn W (nt ta 0) (along n_st 1 E0 (into_tau 1 E0 F 1) (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m)) (tm (cmp x h))
    (carried n_st n_cell 1 E0 F 1 (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m) on).
Definition udy_ k ps sg ta hs : eq_ := let W := nt ps 0 in let c := Fd_ k ps sg ta hs in path (turn c) [eqn W (nt ta 0) (lhs c) (nt ta (k - 1)) (nt hs (k - 1))].
Definition rawd k ps sg ta hs (u : eq_) : Tm name := pf (path (Fd_ k ps sg ta hs) [u]).
Definition usd ps sg ta hs i := udy_ (2 + i) ps sg ta hs.
Definition iwd a ps sg ta (h : Tm name) := whisker (nt ps 0) (nt sg 0) (nt sg 1) (nt sg 2) (nt sg (3 + a)) (nt ta 0) h.
Definition nicd a ps sg ta h (us : nat -> eq_ (K := name)) := let x := us 0 in let y := us 1 in cd_ (nt ps 0) (nt ta 0) (lhs x) (lhs y) (iwd a ps sg ta h) (rhs x) (pf x) (rhs y) (pf y).
Definition sd_ a := Row 1 (4 + a). Definition td_ a := Row (5 + a) (3 + a). Definition hd_ a := Row (8 + 2 * a) (3 + a).
Definition Dy a := eqv (raw_t 1 DY (4 + a)) (raw_c 1 DY (4 + a)) (nicd a PY (sd_ a) (td_ a) (nt (hd_ a) 0) (usd PY (sd_ a) (td_ a) (hd_ a))).
Definition ond a := ones 1 DY (4 + a).
Definition Dy1_ a := subst_ty (Dy a) (list_sub (Row 0 (5 + a) ++ Row 1 (3 + a) ++ ond a)).
Definition A4d a := match lookup DY (4 + a) with Some A => A | None => star end.
Definition nbd a := kn_beta 1 (raw_head 1 DY (4 + a) (A4d a)) (Row 0 (5 + a)).
Definition Fd_beta k := let E0 := eD k in former (n_st (mk_st s_nat_beta true 1 0)) (d_ctx E0 [] (d_ctx (extend E0 (arr star (v 0) (v 1))) [] (d_sub (ids k) (d_ty (carried_C n_st 1 E0 (v 0) 1) d_nil)))).
(* at h = 1: the cells at s and t *)
Definition udy1 a k := let sg := Row 1 (4 + a) in let F := v 0 in let x := v k in let E0 := eD k in let c := Fd_ k PY sg sg (ond a) in let o := nt (ond a) (k - 1) in
  let base := then_one n_cell F (v 1) (along n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) (Row 1 (k - 1)) (ones 1 DY k) x) x (along_one n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) x) in
  let x1 := comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1)) in let th := then_one n_cell (v 0) (v 1) (v 3) (v 2) (v 4) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) x1; eqv (eqv (ob 0 1) (v 3) x1) (v 5) th] (eqv (ob 0 1) x1 (v 2))
    (pf (path (turn (eqn (v 0) (v 1) (v 3) x1 (v 5))) [eqn (v 0) (v 1) (v 3) (v 2) (v 4)])) (pf (one_r (mpv 0 1 2)))
    [F; v 1; x; lhs c; o; pf c; Fd_beta k (list_sub (Row 0 k ++ [x; base]))].
Definition ny1d a := ny1 [v 0; v 1; v 2; v 3; v (4 + a); pf (usd PY (sd_ a) (sd_ a) (ond a) 0); udy1 a 2; pf (usd PY (sd_ a) (sd_ a) (ond a) 1); udy1 a 3].
Definition based a := trc (v 0) (v 1) (v 2) (v 3) (lhs_of (Dy1_ a)) (v (4 + a)) (nicd a PY (sd_ a) (sd_ a) (nt (ond a) 0) (usd PY (sd_ a) (sd_ a) (ond a))) (nbd a) (ny1d a).
Definition RSd a := former (n_st (mk_st s_nat true 1 0)) (over_frame (eD (4 + a)) (A4d a) (Dy a)) (list_sub (Row 0 (5 + a) ++ td_ a ++ hd_ a ++ [based a])).



Definition ard a (ps sg ta hs : list (Tm name)) := list_sub (ps ++ firstn (4 + a) sg ++ firstn (3 + a) ta ++ firstn (3 + a) hs).
Definition rwd a ps sg ta hs := subst_tm (lhs_of (Dy a)) (ard a ps sg ta hs).
(* [σ] ; h ≡ [τ] from cells in the usual form *)
Definition s6 := Row 1 5. Definition t7 := Row 6 5. Definition h7 := Row 11 5.
Definition cyd ps := at_head n_st s_form true 1 1 (sig_ix DY) (list_sub ps).
Definition recd ps sg := at_head n_st s_lift true 1 1 (sig_ix DY) (list_sub (ps ++ sg)).
Definition rmd ps sg := mp (cyd ps) (nt sg 0) (recd ps sg).
Definition fudC := eqv (hom (cyd PY) (v 6)) (tm (cmp (rmd PY s6) (mpv 1 6 11))) (recd PY t7).
Definition fudb := pf (one_r (rmd PY s6)).
Definition fud ps sg ta hs := eqn (cyd ps) (nt ta 0) (tm (cmp (rmd ps sg) (mp (nt sg 0) (nt ta 0) (nt hs 0)))) (recd ps ta)
  (subst_tm (former (n_st (mk_st s_nat true 1 0)) (d_ctx DY [] (d_ty fudC d_nil)) (list_sub (Row 0 16 ++ [fudb]))) (list_sub (ps ++ sg ++ ta ++ hs))).
Definition upd ps := map (fun j => at_head n_st (if Nat.eqb j 1 then s_form else s_gen) true 1 j (sig_ix DY) (list_sub ps)) (seq 1 5).
Definition lcd ps sg := map (fun j => at_head n_st (if Nat.eqb j 1 then s_lift else s_lift_cell) true 1 j (sig_ix DY) (list_sub (ps ++ sg))) (seq 1 5).
Definition ld_ ps sg i := usd ps (upd ps) sg (lcd ps sg) i.
Definition unid ps := usual_unit_at n_st n_cell Kernel.bare_same Kernel.multimap true 1 1 (sig_ix DY) (list_sub ps).
Definition lcdc a ps sg := let ar := ard a ps (upd ps) sg (lcd ps sg) in let raw := subst_tm (lhs_of (Dy a)) ar in let n := nicd a ps (upd ps) sg (recd ps sg) (ld_ ps sg) in
  let W := nt ps 0 in let X := nt sg 0 in trc W X (nt sg 1) (nt sg 2) n raw (nt sg (3 + a)) (csd W X (nt sg 1) (nt sg 2) raw n (subst_tm (RSd a) ar)) (nt (lcd ps sg) (3 + a)).
Section CylMor.
Context (ps sg ta : list (Tm name)) (h : Tm name) (us : nat -> eq_ (K := name)) (KK : nat -> Tm name).
Definition hds := rawd 2 ps sg ta [h] (us 0). Definition hdt := rawd 3 ps sg ta [h; hds] (us 1).
Definition hs3d := [h; hds; hdt].
Definition u2d := usd ps sg ta hs3d.
Definition uod i := let c := Fd_ (2 + i) ps sg ta hs3d in let u := us i in
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 2); eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 3)) (pf (path (turn (eqvv 0 1 (v 4) (v 2) 5)) [path (eqvv 0 1 (v 4) (v 2) 5) [eqvv 0 1 (v 2) (v 3) 6]])) (v 6)
   [from u; to u; lhs u; rhs u; lhs c; pf c; pf u].
Definition hcd a hs := let W := nt ps 0 in let X := nt ta 0 in let s' := nt ta 1 in let t' := nt ta 2 in
  let ar := ard a ps sg ta hs in let raw := subst_tm (lhs_of (Dy a)) ar in let n1 := nicd a ps sg ta h u2d in let n2 := nicd a ps sg ta h us in
  let nn' := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (cl 0 1 5 7)
     (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
     [W; X; lhs (us 0); lhs (us 1); iwd a ps sg ta h; s'; pf (us 0); t'; pf (us 1); pf (u2d 0); uod 0; pf (u2d 1); uod 1] in
  trc W X s' t' raw n1 (nt ta (3 + a)) (subst_tm (RSd a) ar) (trc W X s' t' n1 n2 (nt ta (3 + a)) nn' (KK a)).
Definition hs4d := hs3d ++ [hcd 0 hs3d]. Definition hs5d := hs4d ++ [hcd 1 hs4d].
Definition Dfuse := fud ps sg ta hs5d.
End CylMor.
Definition udv i := if Nat.eqb i 0 then eqn (v 0) (v 6) (comp (v 0) (v 1) (v 2) (v 6) (v 11)) (v 7) (v 12) else eqn (v 0) (v 6) (comp (v 0) (v 1) (v 3) (v 6) (v 11)) (v 8) (v 13).
Definition KKv a := v (14 + a).
Definition MDl : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; star; ob 0 6; ob 0 6; cl 0 6 7 8; cl 0 6 7 8; ob 1 6; eq_ty (udv 0); eq_ty (udv 1)] ++
  map (fun a => eqv (cl 0 6 7 8) (nicd a PY s6 t7 (v 11) udv) (v (9 + a))) [0; 1].
Definition MD := ctx_of MDl.
Definition DF := Dfuse PY s6 t7 (v 11) udv KKv.
Lemma MD_ok : ok_ctx name T MD. Proof. apply closed_sound. vmc. Qed.
Lemma cyd_fuse : good MD DF. Proof. apply good_sound. vmc. Qed.
Lemma ldc_ok a : a < 2 -> ok_tm name T DY (lcdc a PY s6) (eqv (cl 0 1 2 3) (nicd a PY (upd PY) s6 (recd PY s6) (ld_ PY s6)) (v (4 + a))). Proof. intros h. destruct a as [|[|]]; [| |lia]; apply ctm_sound; vmc. Qed.
(* what [σ] ; h ≡ [τ] is along s and t (i = 0, 1) *)
Definition lgd ps i := mp (nt ps 0) (cyd ps) (nt (upd ps) (S i)).
Definition aLd ps sg ta hs i := pre_ (lgd ps i) (fud ps sg ta hs).
Definition aRd ps sg ta h i (u : eq_ (K := name)) := path (turn (assoc (lgd ps i) (rmd ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (ld_ ps sg i) (mp (nt sg 0) (nt ta 0) h); u; turn (ld_ ps ta i)].
Definition onD := ones 1 DY 6.
Definition acd i := eqt_ (aLd PY s6 t7 h7 i) (aRd PY s6 t7 (v 11) i (usd PY s6 t7 h7 i)).
Definition fd1 := pf (fud PY s6 s6 onD).
Definition fd2 := kn_beta 1 (d_ctx DY [] (d_ty fudC d_nil)) (Row 0 6 ++ [fudb]).
Definition udy1g k := let sg := s6 in let F := v 0 in let x := v k in let E0 := eD k in let c := Fd_ k PY sg sg onD in let o := nt onD (k - 1) in
  let base := then_one n_cell F (v 1) (along n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) (Row 1 (k - 1)) (ones 1 DY k) x) x (along_one n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) x) in
  let x1 := comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1)) in let th := then_one n_cell (v 0) (v 1) (v 3) (v 2) (v 4) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) x1; eqv (eqv (ob 0 1) (v 3) x1) (v 5) th] (eqv (ob 0 1) x1 (v 2))
    (pf (path (turn (eqn (v 0) (v 1) (v 3) x1 (v 5))) [eqn (v 0) (v 1) (v 3) (v 2) (v 4)])) (pf (one_r (mpv 0 1 2)))
    [F; v 1; x; lhs c; o; pf c; Fd_beta k (list_sub (Row 0 k ++ [x; base]))].
Definition adb i := bs_ [v 0; cyd PY; v 1; nt (upd PY) (S i); recd PY s6; nt s6 (S i); pf (ld_ PY s6 i); fd1; fd2; pf (usd PY s6 s6 onD i); udy1g (2 + i)].
Definition acd1 i := subst_ty (acd i) (list_sub (Row 0 6 ++ Row 1 5 ++ onD)).
Definition aD i := former (n_st (mk_st s_nat true 1 0)) (d_ctx DY [] (d_ty (acd i) d_nil)) (list_sub (Row 0 16 ++ [adb i])).
Definition aDf ps sg ta h us KK i : Tm name := let hs := hs5d ps sg ta h us KK in
  let X := path (turn (assoc (lgd ps i) (rmd ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (ld_ ps sg i) (mp (nt sg 0) (nt ta 0) h)] in let Y := turn (ld_ ps ta i) in
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 4) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 3 8) [e 3 4 i; e 4 9 10]) in
  let c := under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [from X; to X; lhs X; lhs (us i); rhs (us i); pf (u2d ps sg ta h us i); pf (us i); uod ps sg ta h us i; pf X; rhs Y; pf Y] in
  let R u := path X [u; Y] in ctr (subst_tm (aD i) (list_sub (ps ++ sg ++ ta ++ hs))) c (aLd ps sg ta hs i) (R (u2d ps sg ta h us i)) (R (us i)).
