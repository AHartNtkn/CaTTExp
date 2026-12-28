(* Maps out of the cylinder W ⊗ D¹, and when two of them are equal. *)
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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* Maps out of the cylinder Cyl(W) = W ⊗ D¹, the first structure with s, t : W → X and i : s → t.
   For σ = (X, s, t, i), τ and h : X → X′ with s ; h ≡ s′, t ; h ≡ t′ and i ▹ h carried to i′:  [σ] ; h ≡ [τ]. *)
Definition CY : Ctx name := ctx_of [star; star; ob 0 1; ob 0 1; cl 0 1 2 3].
(* a directed cell carried: 0 1 objects, 2 f, 3 g, 4 c : f → g, 5 f′, 6 : f ≡ f′, 7 g′, 8 : g ≡ g′ *)
Definition Dvd : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7)].
Definition cd_ (W S f g c f' a g' b : Tm name) := coh_ n_cell (ctx_of Dvd) (cl 0 1 5 7) (list_sub [W; S; f; g; c; f'; a; g'; b]).
Definition Fc_ k (ps sg ta hs : list (Tm name)) : eq_ := let F := v 0 in let m := k - 1 in let E0 := Brep.take k CY in let on := map (fun t => subst_tm t (list_sub (ps ++ sg))) (ones 1 CY k) in
  let W := nt ps 0 in let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in let x := mp W (nt sg 0) (nt sg m) in
  eqn W (nt ta 0) (along n_st 1 E0 (into_tau 1 E0 F 1) (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m)) (tm (cmp x h))
    (carried n_st n_cell 1 E0 F 1 (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m) on).
Definition ucy_ k ps sg ta hs : eq_ := let W := nt ps 0 in let c := Fc_ k ps sg ta hs in path (turn c) [eqn W (nt ta 0) (lhs c) (nt ta (k - 1)) (nt hs (k - 1))].
Definition rawy k ps sg ta hs (u : eq_) : Tm name := pf (path (Fc_ k ps sg ta hs) [u]).
(* s ; h ≡ s′ and t ; h ≡ t′ from the raw components *)
Definition usy ps sg ta hs i := ucy_ (2 + i) ps sg ta hs.
(* i ▹ h carried *)
Definition iwh ps sg ta (h : Tm name) := whisker (nt ps 0) (nt sg 0) (nt sg 1) (nt sg 2) (nt sg 3) (nt ta 0) h.
Definition nicy ps sg ta h (us : nat -> eq_ (K := name)) := let a := us 0 in let b := us 1 in cd_ (nt ps 0) (nt ta 0) (lhs a) (lhs b) (iwh ps sg ta h) (rhs a) (pf a) (rhs b) (pf b).
Definition PY := Row 0 1. Definition s5 := Row 1 4. Definition t5 := Row 5 3. Definition h5 := Row 8 3.
Definition Cy := eqv (raw_t 1 CY 4) (raw_c 1 CY 4) (nicy PY s5 t5 (v 8) (usy PY s5 t5 h5)).
Eval vm_compute in (raw_t 1 CY 4, lhs_of (raw_t 1 CY 4)).
Definition nicyt := ty_of Cy.
(* at h = 1 *)
Definition eqt_ (e e' : eq_ (K := name)) := eqv (eq_ty e) (pf e) (pf e').
Definition vs a b : list (Tm name) := map v (seq a b).
Definition ony := ones 1 CY 4.
Definition Fy_beta k := let E0 := Brep.take k CY in 
  former (n_st (mk_st s_nat_beta true 1 0)) (d_ctx E0 [] (d_ctx (extend E0 (arr star (v 0) (v 1))) [] (d_sub (ids k) (d_ty (carried_C n_st 1 E0 (v 0) 1) d_nil)))).
Definition uy1 k := let sg := Row 1 4 in let F := v 0 in let x := v k in let E0 := Brep.take k CY in let c := Fc_ k PY sg sg ony in let o := nt ony (k - 1) in
  let base := then_one n_cell F (v 1) (along n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) (Row 1 (k - 1)) (ones 1 CY k) x) x (along_one n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) x) in
  let x1 := comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1)) in let th := then_one n_cell (v 0) (v 1) (v 3) (v 2) (v 4) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) x1; eqv (eqv (ob 0 1) (v 3) x1) (v 5) th] (eqv (ob 0 1) x1 (v 2))
    (pf (path (turn (eqn (v 0) (v 1) (v 3) x1 (v 5))) [eqn (v 0) (v 1) (v 3) (v 2) (v 4)])) (pf (one_r (mpv 0 1 2)))
    [F; v 1; x; lhs c; o; pf c; Fy_beta k (list_sub (Row 0 k ++ [x; base]))].
Definition uy1_ty k := eqt_ (usy PY s5 s5 ony (k - 2)) (one_r (mpv 0 1 k)).
Eval vm_compute in (ctm CY (uy1 2) (uy1_ty 2), ctm CY (uy1 3) (uy1_ty 3)).
Definition Dny1 : list (Ty name) := let o i := comp (v 0) (v 1) (v i) (v 1) (one_ (v 1)) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; eqv (ob 0 1) (o 2) (v 2); eqv (eqv (ob 0 1) (o 2) (v 2)) (v 5) (pf (one_r (mpv 0 1 2)));
  eqv (ob 0 1) (o 3) (v 3); eqv (eqv (ob 0 1) (o 3) (v 3)) (v 7) (pf (one_r (mpv 0 1 3)))].
Definition ny1 s := let o i := comp (v 0) (v 1) (v i) (v 1) (one_ (v 1)) in
  under Dny1 (cl 0 1 2 3) (v 4) (cd_ (v 0) (v 1) (o 2) (o 3) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 1) (one_ (v 1))) (v 2) (v 5) (v 3) (v 7)) s.
Eval vm_compute in (ctm (ctx_of Dny1) (ny1 (vs 0 9)) (eqv (cl 0 1 2 3) (v 4) (cd_ (v 0) (v 1) (comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1))) (comp (v 0) (v 1) (v 3) (v 1) (one_ (v 1))) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 1) (one_ (v 1))) (v 2) (v 5) (v 3) (v 7)))).
Definition Cy1 := subst_ty Cy (list_sub (Row 0 5 ++ Row 1 3 ++ ony)).
Definition A4 := match lookup CY 4 with Some A => A | None => star end.
Definition nby := kn_beta 1 (raw_head 1 CY 4 A4) (Row 0 4 ++ [v 4]).
Definition ny1t := ny1 [v 0; v 1; v 2; v 3; v 4; pf (usy PY s5 s5 ony 0); uy1 2; pf (usy PY s5 s5 ony 1); uy1 3].
(* x ≡ y ≡ z of cells between maps *)
Definition trc a b f g x y z p q := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] (cl 0 1 2 3) (v 4) (v 6) [a; b; f; g; x; y; z; p; q].
Definition basey := trc (v 0) (v 1) (v 2) (v 3) (lhs_of Cy1) (v 4) (nicy PY s5 s5 (nt ony 0) (usy PY s5 s5 ony)) nby ny1t.
Eval vm_compute in (ctm CY nby (eqv (cl 0 1 2 3) (lhs_of Cy1) (v 4)), ctm CY ny1t (eqv (cl 0 1 2 3) (v 4) (nicy PY s5 s5 (nt ony 0) (usy PY s5 s5 ony))), ctm CY basey Cy1).
(* the raw component is the usual one *)
Definition RSy := former (n_st (mk_st s_nat true 1 0)) (over_frame (Brep.take 4 CY) A4 Cy) (list_sub (Row 0 5 ++ Row 5 6 ++ [basey])).
Definition MYr : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 0 5; ob 0 5; ob 1 5; eqv (ob 0 5) (lhs (Fc_ 2 PY s5 t5 [v 8])) (v 6); eqv (ob 0 5) (lhs (Fc_ 3 PY s5 t5 [v 8; v 9])) (v 7)].
Definition MYc := ctx_of MYr.
Lemma MYr_ok : ok_ctx name T MYc. Proof. apply closed_sound. vmc. Qed.
Lemma RSy_ok : ok_tm name T MYc RSy Cy. Proof. apply ctm_sound. vmc. Qed.
(* [σ] ; h ≡ [τ] from cells in the usual form *)
Definition cyl_ ps := at_head n_st s_form true 1 1 (sig_ix CY) (list_sub ps).
Definition recy ps sg := at_head n_st s_lift true 1 1 (sig_ix CY) (list_sub (ps ++ sg)).
Definition rmy ps sg := mp (cyl_ ps) (nt sg 0) (recy ps sg).
Definition fuyC := eqv (hom (cyl_ PY) (v 5)) (tm (cmp (rmy PY s5) (mpv 1 5 9))) (recy PY (Row 5 4)).
Definition fuyb := pf (one_r (rmy PY s5)).
Definition fuy ps sg ta hs := eqn (cyl_ ps) (nt ta 0) (tm (cmp (rmy ps sg) (mp (nt sg 0) (nt ta 0) (nt hs 0)))) (recy ps ta)
  (subst_tm (former (n_st (mk_st s_nat true 1 0)) (d_ctx CY [] (d_ty fuyC d_nil)) (list_sub (Row 0 13 ++ [fuyb]))) (list_sub (ps ++ sg ++ ta ++ hs))).
Definition upy ps := map (fun j => at_head n_st (if Nat.eqb j 1 then s_form else s_gen) true 1 j (sig_ix CY) (list_sub ps)) (seq 1 4).
Definition lcy ps sg := map (fun j => at_head n_st (if Nat.eqb j 1 then s_lift else s_lift_cell) true 1 j (sig_ix CY) (list_sub (ps ++ sg))) (seq 1 4).
Definition ly_ ps sg i := usy ps (upy ps) sg (lcy ps sg) i.
Definition uniy ps := usual_unit_at n_st n_cell Kernel.bare_same Kernel.multimap true 1 1 (sig_ix CY) (list_sub ps).
Definition csd a b f g x y p := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5)] (cl 0 1 2 3) (v 5) (v 4) [a; b; f; g; x; y; p].
(* the cell of a lift at i, in the usual form: nicy at the cells ly_ is i *)
Definition lcyc ps sg := let ar := list_sub (ps ++ upy ps ++ firstn 3 sg ++ firstn 3 (lcy ps sg)) in let raw := subst_tm (lhs_of Cy) ar in let n := nicy ps (upy ps) sg (recy ps sg) (ly_ ps sg) in
  let W := nt ps 0 in let X := nt sg 0 in trc W X (nt sg 1) (nt sg 2) n raw (nt sg 3) (csd W X (nt sg 1) (nt sg 2) raw n (subst_tm RSy ar)) (nt (lcy ps sg) 3).
Section CylMor.
Context (ps sg ta : list (Tm name)) (h : Tm name) (us : nat -> eq_ (K := name)) (KK : Tm name).
Definition hys := rawy 2 ps sg ta [h] (us 0). Definition hyt := rawy 3 ps sg ta [h; hys] (us 1).
Definition hs3y := [h; hys; hyt].
Definition u2y := usy ps sg ta hs3y.
Definition uoy i := let c := Fc_ (2 + i) ps sg ta hs3y in let u := us i in
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 2); eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 3)) (pf (path (turn (eqvv 0 1 (v 4) (v 2) 5)) [path (eqvv 0 1 (v 4) (v 2) 5) [eqvv 0 1 (v 2) (v 3) 6]])) (v 6)
   [from u; to u; lhs u; rhs u; lhs c; pf c; pf u].
Definition hcy := let W := nt ps 0 in let X := nt ta 0 in let s' := nt ta 1 in let t' := nt ta 2 in
  let ar := list_sub (ps ++ sg ++ firstn 3 ta ++ hs3y) in let raw := subst_tm (lhs_of Cy) ar in let n1 := nicy ps sg ta h u2y in let n2 := nicy ps sg ta h us in
  let nn' := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (cl 0 1 5 7)
     (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
     [W; X; lhs (us 0); lhs (us 1); iwh ps sg ta h; s'; pf (us 0); t'; pf (us 1); pf (u2y 0); uoy 0; pf (u2y 1); uoy 1] in
  trc W X s' t' raw n1 (nt ta 3) (subst_tm RSy ar) (trc W X s' t' n1 n2 (nt ta 3) nn' KK).
Definition Yfuse := fuy ps sg ta (hs3y ++ [hcy]).
End CylMor.
Definition uyv i := if Nat.eqb i 0 then eqn (v 0) (v 5) (comp (v 0) (v 1) (v 2) (v 5) (v 9)) (v 6) (v 10) else eqn (v 0) (v 5) (comp (v 0) (v 1) (v 3) (v 5) (v 9)) (v 7) (v 11).
Definition MYl : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 0 5; ob 0 5; cl 0 5 6 7; ob 1 5; eq_ty (uyv 0); eq_ty (uyv 1); eqv (cl 0 5 6 7) (nicy PY s5 (Row 5 4) (v 9) uyv) (v 8)].
Definition MY := ctx_of MYl.
Definition YF := Yfuse PY s5 (Row 5 4) (v 9) uyv (v 12).
Lemma MY_ok : ok_ctx name T MY. Proof. apply closed_sound. vmc. Qed.
Lemma cyl_fuse : good MY YF. Proof. apply good_sound. vmc. Qed.
Lemma lyc_ok : ok_tm name T CY (lcyc PY s5) (eqv (cl 0 1 2 3) (nicy PY (upy PY) s5 (recy PY s5) (ly_ PY s5)) (v 4)). Proof. apply ctm_sound. vmc. Qed.
(* what [σ] ; h ≡ [τ] is along s and t (i = 0, 1) *)
Definition lgy ps i := mp (nt ps 0) (cyl_ ps) (nt (upy ps) (S i)).
Definition hz_ sg ta hs : map_ (K := name) := mp (nt sg 0) (nt ta 0) (nt hs 0).
Definition aLy ps sg ta hs i := pre_ (lgy ps i) (fuy ps sg ta hs).
Definition aRy ps sg ta h i (u : eq_ (K := name)) := path (turn (assoc (lgy ps i) (rmy ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (ly_ ps sg i) (mp (nt sg 0) (nt ta 0) h); u; turn (ly_ ps ta i)].
Definition t6 := Row 5 4. Definition h6 := Row 9 4.
Definition onG := ones 1 CY 5.
Definition aCy i := eqt_ (aLy PY s5 t6 h6 i) (aRy PY s5 t6 (v 9) i (usy PY s5 t6 h6 i)).
(* the base, over generic data: 0 W, 1 V, 2 X, 3 g : W → V, 4 l : V → X, 5 f, 6 g ; l ≡ f, 7 8 l ; 1 ≡ l, 9 10 f ; 1 ≡ f *)
Definition bs_D : list (Ty name) := let one2 := unit_ star (v 2) in let h := mp (v 2) (v 2) one2 in 
  [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5); eqv (ob 1 2) (comp (v 1) (v 2) (v 4) (v 2) one2) (v 4); eqv (eqv (ob 1 2) (comp (v 1) (v 2) (v 4) (v 2) one2) (v 4)) (v 7) (pf (one_r (mpv 1 2 4)));
   eqv (ob 0 2) (comp (v 0) (v 2) (v 5) (v 2) one2) (v 5); eqv (eqv (ob 0 2) (comp (v 0) (v 2) (v 5) (v 2) one2) (v 5)) (v 9) (pf (one_r (mpv 0 2 5)))].
Definition bs_ l0 := let one2 := unit_ star (v 2) in let h := mp (v 2) (v 2) one2 in let l := mpv 1 2 4 in let f := mpv 0 2 5 in let g := mpv 0 1 3 in let lk := eqn (v 0) (v 2) (tm (cmp g l)) (v 5) (v 6) in
  let fz := eqn (v 1) (v 2) (tm (cmp l h)) (v 4) (v 7) in let us := eqn (v 0) (v 2) (tm (cmp f h)) (v 5) (v 9) in
  let a := pre_ g fz in let b := path (turn (assoc g l h)) [post_ lk h; us; turn lk] in under bs_D (eq_ty a) (pf a) (pf b) l0.
Definition fz1 := pf (fuy PY s5 s5 onG).
Definition fz2 := kn_beta 1 (d_ctx CY [] (d_ty fuyC d_nil)) (Row 0 5 ++ [fuyb]).
Definition aSb i := bs_ [v 0; cyl_ PY; v 1; nt (upy PY) (S i); recy PY s5; nt s5 (S i); pf (ly_ PY s5 i); fz1; fz2; pf (usy PY s5 s5 onG i); uy1 (2 + i)].
Definition aCy1 i := subst_ty (aCy i) (list_sub (Row 0 5 ++ Row 1 4 ++ onG)).
Eval vm_compute in (ctm CY fz2 (eqv (hom (cyl_ PY) (v 1)) fz1 fuyb)).
Eval vm_compute in (ctm CY (aSb 0) (aCy1 0), ctm CY (aSb 1) (aCy1 1)).
Definition aS i := former (n_st (mk_st s_nat true 1 0)) (d_ctx CY [] (d_ty (aCy i) d_nil)) (list_sub (Row 0 13 ++ [aSb i])).
(* at the usual components *)
Definition aF ps sg ta h us KK i : Tm name := let hs := hs3y ps sg ta h us ++ [hcy ps sg ta h us KK] in
  let X := path (turn (assoc (lgy ps i) (rmy ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (ly_ ps sg i) (mp (nt sg 0) (nt ta 0) h)] in let Y := turn (ly_ ps ta i) in
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 4) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 3 8) [e 3 4 i; e 4 9 10]) in
  let c := under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [from X; to X; lhs X; lhs (us i); rhs (us i); pf (u2y ps sg ta h us i); pf (us i); uoy ps sg ta h us i; pf X; rhs Y; pf Y] in
  let R u := path X [u; Y] in ctr (subst_tm (aS i) (list_sub (ps ++ sg ++ ta ++ hs))) c (aLy ps sg ta hs i) (R (u2y ps sg ta h us i)) (R (us i)).
Definition aFt i := aF PY s5 t6 (v 9) uyv (v 12) i.
Definition aFty i := eqt_ (pre_ (lgy PY i) YF) (aRy PY s5 t6 (v 9) i (uyv i)).
Lemma cyl_fuse_at : (ok_tm name T MY (aFt 0) (aFty 0) * ok_tm name T MY (aFt 1) (aFty 1))%type. Proof. split; apply ctm_sound; vmc. Qed.
(* the unit at the cell entry *)
Definition o_i := nt onG 3.
Eval vm_compute in (same_tm o_i nby).
