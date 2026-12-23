(* 0 : ⊤ → ℤ goes to the constant loop of S¹.

     [zero_abstract]     over a context with the equality E ≡ ⊤ and the fibre inclusion as variables
     [zero_is_constant]  0 ; g ≡ [1, 1, 1], for g : ℤ → ΩS¹ the map of the cell of Core/CircleLoops.v.
                         In the empty context
   With Core/CircleSuccessor.v this says what g is: g(0) is constant, and g(n + 1) is g(n) and then the loop. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.CircleMap Core.PullLiftLoops Core.PointValues Core.LoopOverCover Core.GluedCellOver Core.CoverOverLoop Core.CircleSuccessor.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* 0 E, 1 S, 2 w : E ≡ ⊤, 3 f : E → ⊤, 4 |w| ≡ f, 5 Z, 6 z : ⊤ → Z, 7 ι : Z → E, 8 f ; (z ; ι) ≡ 1, 9 π : E → S, 10 b : ⊤ → S, 11 d : Z → ⊤, 12 ι ; π ≡ d ; b *)
Definition ZC : list (Ty name) := [star; star; eqv star (v 0) top_; hom (v 0) top_; eqv (hom (v 0) top_) (arO (v 0) top_ (v 2)) (v 3); star; hom top_ (v 5); ob 5 0; eqv (ob 0 0) (comp (v 0) top_ (v 3) (v 0) (comp top_ (v 5) (v 6) (v 0) (v 7))) (unit_ star (v 0));
  ob 0 1; hom top_ (v 1); hom (v 5) top_; eqv (ob 5 1) (comp (v 5) (v 0) (v 7) (v 1) (v 9)) (comp (v 5) top_ (v 11) (v 1) (v 10))].
Definition hz : map_ (K := name) := mp top_ (v 5) (v 6). Definition hio := mpv 5 0 7. Definition hpi := mpv 0 1 9. Definition hb_ : map_ (K := name) := mp top_ (v 1) (v 10). Definition hd_ : map_ (K := name) := mp (v 5) top_ (v 11). Definition hf : map_ (K := name) := mp (v 0) top_ (v 3).
Definition hbt : eq_ (K := name) := eqn (v 5) (v 1) (tm (cmp hio hpi)) (tm (cmp hd_ hb_)) (v 12).
Definition hg := cmp hz hio. Definition zt : map_ (K := name) := mp (v 0) top_ (arO (v 0) top_ (v 2)). Definition zs' : map_ (K := name) := mp top_ (v 0) (arO top_ (v 0) (symO (v 0) top_ (v 2))).
Definition zl : eq_ (K := name) := eqn top_ top_ (tm (cmp hz hd_)) (unit_ star top_) (top_cc top_ (tm (cmp hz hd_)) (unit_ star top_)).
Definition zk : eq_ (K := name) := path (assoc hz hio hpi) [pre_ hz hbt; turn (assoc hz hd_ hb_); post_ zl hb_; one_l hb_].
Definition zq : eq_ (K := name) := esb bwq [v 0; top_; v 1; v 2; v 3; v 4; tm hg; v 8; v 9; v 10; pf zk].
Definition zk0 : eq_ (K := name) := eqn (v 0) (v 1) (tm (cmp zt (cmp zs' hpi))) (v 9) (sub_ (k0 (v 5) (v 6)) [v 0; v 1; v 1; v 10; v 9; top_; v 2]).
Definition zka : eq_ (K := name) := path (turn (pre_ zt zq)) [zk0].
Definition idt : map_ (K := name) := id_ top_.
Definition zc_ : eq_ (K := name) := eqn top_ top_ (tm (cmp hg zt)) (unit_ star top_) (top_cc top_ (tm (cmp hg zt)) (unit_ star top_)).
Definition zfg : eq_ (K := name) := eqn (v 0) (v 0) (tm (cmp hf hg)) (unit_ star (v 0)) (v 8). Definition zaa : eq_ (K := name) := eqn (v 0) top_ (tm zt) (v 3) (v 4).
Definition zwt : eq_ (K := name) := eqn top_ top_ (tm (cmp zs' zt)) (unit_ star top_) (sub_ bwt [v 0; top_; v 0; v 2]).
Definition ww1 : eq_ (K := name) := eqn (v 0) (v 0) (tm (cmp zt zs')) (unit_ star (v 0)) (under [star; star; eqv star (v 0) (v 1)] (ob 0 0) (comp (v 0) (v 1) (arO (v 0) (v 1) (v 2)) (v 0) (arO (v 1) (v 0) (symO (v 0) (v 1) (v 2)))) (unit_ star (v 0)) [v 0; top_; v 2]).
Definition zX := path (assoc zs' hf hg) [pre_ zs' zfg; one_r zs'].
Definition zsl := [turn zX; post_ (turn (pre_ zs' zaa)) hg; post_ zwt hg; one_l hg].
Definition zsig := pathl zsl.
Definition zs1 := path (turn (post_ zc_ zs')) [assoc hg zt zs'; pre_ hg ww1; one_r hg].
Definition zsig0 := path (turn (one_l zs')) [zs1].
(* maps with a right inverse are faithful after: x ≡ y from x ▹ t ≡ y ▹ t, for t ; s ≡ 1 *)
Definition nbr (eps x : eq_ (K := name)) : Tm name := let X := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let E_ := eqn (v 1) (v 1) (v 5) (unit_ star (v 1)) (v 6) in let A := mpv 0 1 2 in let B := mpv 0 1 3 in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 1 1; eqv (ob 1 1) (v 5) (unit_ star (v 1))] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (pf (path (turn (one_r A)) [turn (pre_ A E_); post_ X (mpv 1 1 5); pre_ B E_; one_r B]))
   [from x; to x; lhs x; rhs x; pf x; lhs eps; pf eps].
(* e ▹ (g ; h) ≡ assoc⁻¹ · (e ▹ g) ▹ h · assoc *)
Definition pas (e : eq_ (K := name)) (g h : map_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let J := mpv 1 2 7 in let B := mpv 2 3 8 in let L := post_ E0 (cmp J B) in let R := path (turn (assoc (mpv 0 1 4) J B)) [post_ (post_ E0 J) B; assoc (mpv 0 1 5) J B] in
  under [star; star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 1 2; ob 2 3] (eq_ty L) (pf L) (pf R) [from e; to e; cod_ g; cod_ h; lhs e; rhs e; pf e; tm g; tm h].
Definition fai2 (t s : map_ (K := name)) (x y : eq_ (K := name)) (q : Tm name) : Tm name := let a := lhs_m x in let b := rhs_m x in
  calc [(0, false, assoc a t s); (1, true, post_ (post_ y t) s); (2, true, assoc b t s)]
   [(1, 2, post_ (post_ x t) s, (fun g s => g 1), po2 (post_ x t) (post_ y t) q s);
    (0, 3, post_ x (cmp t s), (fun g s => path (turn (g 0)) [s 0; g 2]), pas x t s); (0, 3, post_ y (cmp t s), (fun g s => path (turn (g 0)) [g 1; g 2]), pas y t s)]
   (fun g s => s 1) (fun g s => s 2).
Definition faithR (t s : map_ (K := name)) (eps x y : eq_ (K := name)) (q : Tm name) : Tm name := let a := lhs_m x in let b := rhs_m x in let ph := cmp t s in
  calc [(0, false, one_r a); (1, false, pre_ a eps); (2, true, post_ y ph); (3, true, pre_ b eps); (4, true, one_r b)]
   [(2, 3, post_ x ph, (fun g s => g 2), fai2 t s x y q); (0, 5, x, (fun g s => path (turn (g 0)) [turn (g 1); s 0; g 3; g 4]), nbr eps x); (0, 5, y, (fun g s => path (turn (g 0)) [turn (g 1); g 2; g 3; g 4]), nbr eps y)]
   (fun g s => s 1) (fun g s => s 2).
Definition zsame : Tm name := faithR zt zs' ww1 zsig zsig0 (tsam (post_ zsig zt) (post_ zsig0 zt)).
Definition pstT (e : eq_ (K := name)) (h : map_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let H := mpv 1 2 6 in let L := post_ (turn E0) H in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2] (eq_ty L) (pf L) (pf (turn (post_ E0 H))) [from e; to e; cod_ h; lhs e; rhs e; pf e; tm h].
Definition pone (s p : map_ (K := name)) : Tm name := let S_ := mpv 0 1 3 in let P := mpv 1 2 4 in let I := mp (v 0) (v 0) (unit_ star (v 0)) in let L := post_ (turn (one_l S_)) P in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty L) (pf L) (pf (path (turn (one_l (cmp S_ P))) [turn (assoc I S_ P)])) [dom s; cod_ s; cod_ p; tm s; tm p].
(* over w : E ≡ F, g : W → E, h : W → F, c : g ; |w| ≡ h, p : E → S *)
Definition zTd : list (Ty name) := [star; star; eqv star (v 0) (v 1); star; ob 3 0; ob 3 1; eqv (ob 3 1) (comp (v 3) (v 0) (v 4) (v 1) (arO (v 0) (v 1) (v 2))) (v 5); star; ob 0 7].
Definition zTt : Tm name := let t := mp (v 0) (v 1) (arO (v 0) (v 1) (v 2)) in let s := mp (v 1) (v 0) (arO (v 1) (v 0) (symO (v 0) (v 1) (v 2))) in let g := mpv 3 0 4 in let h := mpv 3 1 5 in let p := mpv 0 7 8 in
  let c := eqn (v 3) (v 1) (tm (cmp g t)) (v 5) (v 6) in let k := eqn (v 0) (v 7) (tm (cmp t (cmp s p))) (v 8) (sub_ (k0 (v 5) (v 6)) [v 0; v 7; v 7; v 7; v 8; v 1; v 2]) in
  let w1 := eqn (v 0) (v 0) (tm (cmp t s)) (unit_ star (v 0)) (under [star; star; eqv star (v 0) (v 1)] (ob 0 0) (comp (v 0) (v 1) (arO (v 0) (v 1) (v 2)) (v 0) (arO (v 1) (v 0) (symO (v 0) (v 1) (v 2)))) (unit_ star (v 0)) [v 0; v 1; v 2]) in
  let L := post_ (path (turn (post_ c s)) [assoc g t s; pre_ g w1; one_r g]) p in under zTd (eq_ty L) (pf L) (pf (path (assoc h s p) [turn (post_ c (cmp s p)); assoc g t (cmp s p); pre_ g k])) [v 0; top_; v 2; top_; tm hg; unit_ star top_; pf zc_; v 1; v 9].
Definition zT0 : Tm name := let sp := cmp zs' hpi in calc [(0, false, one_l sp); (1, false, assoc idt zs' hpi); (1, false, post_ zc_ sp); (3, true, assoc hg zt sp); (4, true, pre_ hg zk0)]
  [(0, 2, post_ (turn (one_l zs')) hpi, (fun g s => path (turn (g 0)) [turn (g 1)]), pone zs' hpi); (2, 5, post_ zs1 hpi, (fun g s => path (g 1) [turn (g 2); g 3; g 4]), zTt);
   (0, 5, post_ zsig0 hpi, (fun g s => path (s 0) [s 1]), postN [turn (one_l zs'); zs1] hpi)]
  (fun g s => s 2) (fun g s => path (turn (g 0)) [turn (g 2); g 3; g 4]).
Definition zT0R := path (turn (one_l (cmp zs' hpi))) [turn (post_ zc_ (cmp zs' hpi)); assoc hg zt (cmp zs' hpi); pre_ hg zk0].
Definition zTq : Tm name := let P e := post_ e hpi in calc [(0, false, P zX); (1, true, P (post_ (turn (pre_ zs' zaa)) hg)); (2, true, P (post_ zwt hg)); (3, true, P (one_l hg)); (4, true, zk)]
  [(0, 1, P (turn zX), (fun g s => turn (g 0)), pstT zX hpi); (0, 4, P zsig, (fun g s => path (s 0) [g 1; g 2; g 3]), postN zsl hpi); (0, 4, P zsig, (fun g s => s 1), rfl2 (P zsig)); (0, 4, P zsig0, (fun g s => s 2), csy (P zsig) (P zsig0) (po2 zsig zsig0 zsame hpi))]
  (fun g s => path (turn (g 0)) [g 1; g 2; g 3; g 4]) (fun g s => path (s 3) [g 4]).
(* g ◃ (t ◃ q) through c : g ; t ≡ h *)
Definition zLQ (g t : map_ (K := name)) (c q : eq_ (K := name)) : Tm name := let G_ := mpv 0 1 4 in let T_ := mpv 1 2 5 in let H := mpv 0 2 6 in let C_ := eqn (v 0) (v 2) (tm (cmp G_ T_)) (v 6) (v 7) in let q0 := eqn (v 2) (v 3) (v 8) (v 9) (v 10) in
  let a := mpv 2 3 8 in let b := mpv 2 3 9 in let L := pre_ G_ (pre_ T_ q0) in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 6); ob 2 3; ob 2 3; eqv (ob 2 3) (v 8) (v 9)] (eq_ty L) (pf L) (pf (path (turn (assoc G_ T_ a)) [post_ C_ a; pre_ H q0; turn (post_ C_ b); assoc G_ T_ b]))
   [dom g; cod_ g; cod_ t; to q; tm g; tm t; rhs c; pf c; lhs q; rhs q; pf q].
(* z ; ι after κ *)
Definition zgk : Tm name := let sp := cmp zs' hpi in calc [(0, false, assoc hg zt hb_); (1, true, post_ zc_ hb_); (2, true, one_l hb_); (3, false, zk); (4, false, pre_ hg zk0); (5, false, assoc hg zt sp); (6, true, post_ zc_ sp); (7, true, one_l sp)]
  [(8, 4, post_ zsig0 hpi, (fun g s => path (turn (g 7)) [turn (g 6); g 5; g 4]), zT0); (8, 3, zq, (fun g s => path (s 0) [g 3]), zTq); (7, 2, pre_ idt zq, (fun g s => path (g 7) [s 1; turn (g 2)]), un1 zq);
   (5, 0, pre_ hg (pre_ zt zq), (fun g s => path (turn (g 5)) [g 6; s 2; turn (g 1); g 0]), zLQ hg zt zc_ zq); (0, 5, pre_ hg (turn (pre_ zt zq)), (fun g s => turn (s 3)), preT hg (pre_ zt zq));
   (0, 4, pre_ hg zka, (fun g s => path (s 4) [g 4]), preN hg [turn (pre_ zt zq); zk0])]
  (fun g s => s 5) (fun g s => path (turn (g 0)) [g 1; g 2; turn (g 3)]).
Definition zgkR := path (turn (assoc hg zt hb_)) [post_ zc_ hb_; one_l hb_; turn zk].
Definition top2 (f g : map_ (K := name)) := eqn (dom f) top_ (tm f) (tm g) (top_cc (dom f) (tm f) (tm g)).
Definition zue := top2 idt (cmp hz (cmp hio zt)). Definition zux := top2 idt (cmp hz hd_).
Definition zkc := path (assoc hio zt hb_) [pre_ hio zka; hbt].
Definition rfl_ (f g : map_ (K := name)) : eq_ (K := name) := let h := cmp f g in eqn (dom f) (cod_ g) (tm h) (tm h) (refl_ n_cell (hom (dom f) (cod_ g)) (tm h)).
Definition zc0 : eq_ (K := name) := rfl_ idt hb_.
Definition zFs := path (post_ zue hb_) [assoc hz (cmp hio zt) hb_; pre_ hz zkc; turn (assoc hz hd_ hb_); turn (post_ zux hb_)].
Definition zev : Tm name := let P e := post_ e hb_ in let ca := path (assoc hz hio zt) [turn zue] in
  calc [(0, true, P zue); (1, true, assoc hz (cmp hio zt) hb_); (2, true, pre_ hz (assoc hio zt hb_)); (3, false, assoc hz hio (cmp zt hb_)); (0, true, one_l hb_); (0, true, P zux); (6, true, assoc hz hd_ hb_); (7, false, pre_ hz hbt); (8, false, assoc hz hio hpi); (4, false, assoc hg zt hb_)]
  [(10, 1, P (assoc hz hio zt), (fun g s => path (g 9) [g 3; turn (g 2); turn (g 1)]), pn false hz hio zt hb_); (1, 0, P (turn zue), (fun g s => turn (g 0)), pstT zue hb_); (10, 0, P ca, (fun g s => path (s 0) [s 1]), postN [assoc hz hio zt; turn zue] hb_);
   (10, 0, P zc_, (fun g s => s 2), po2 zc_ ca (tsam zc_ ca) hb_); (6, 0, P (turn zux), (fun g s => turn (g 5)), pstT zux hb_); (6, 0, P zl, (fun g s => s 4), po2 zl (turn zux) (tsam zl (turn zux)) hb_);
   (9, 5, zk, (fun g s => path (g 8) [g 7; turn (g 6); s 5; g 4]), rfl2 zk); (4, 9, pre_ hg zka, (fun g s => path (turn (g 9)) [s 3; g 4; turn (s 6)]), zgk);
   (3, 8, pre_ hz (pre_ hio zka), (fun g s => path (turn (g 3)) [s 7; g 8]), prpr false hz hio zka); (2, 7, pre_ hz zkc, (fun g s => path (g 2) [s 8; g 7]), preN hz [assoc hio zt hb_; pre_ hio zka; hbt])]
  (fun g s => rfl (v 0) (v 1) (v 2)) (fun g s => path (g 0) [g 1; s 9; turn (g 6); turn (g 5)]).
(* z ; g ≡ the constant loop *)
Definition zP := [top_; v 1; v 10; top_; v 10]. Definition zPO := plb top_ (v 1) (v 10) top_ (v 10).
Definition zG := sub_ lxs [v 0; v 1; top_; v 10; v 9; top_; v 10; tm zt; pf zka; v 5; v 7; v 11; v 12].
Definition constant_ (S_ b : Tm name) := lft 5 PS [top_; S_; b; top_; b] [top_; unit_ star top_; unit_ star top_; pf (rfl_ idt (mp top_ S_ b))].
Definition zfus := sub_ PFs (zP ++ [top_; unit_ star top_; unit_ star top_; pf zc0] ++ [v 5; tm (cmp hio zt); v 11; pf zkc] ++ [v 6; pf zue; pf zux; zev]).
Theorem zero_abstract : ok_ctx name T (ctx_of ZC) * ok_tm name T (ctx_of ZC) zfus (eqv (hom top_ zPO) (comp top_ (v 5) (v 6) zPO zG) (constant_ (v 1) (v 10))).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition ptz := Z_part s_gen 2.
Definition ZCa := [zE_; Sc; toP; bang_ zE_; toPa; Z_; ptz; nt cE_ 1; sub_ (pf fin) Fl; piE; base_; down6; bt_].
Lemma ZC_from x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : let l := [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12] in
  ok_tm name T empty x0 star -> ok_tm name T empty x1 star -> ok_tm name T empty x2 (eqv star x0 top_) -> ok_tm name T empty x3 (hom x0 top_) -> ok_tm name T empty x4 (eqv (hom x0 top_) (arO x0 top_ x2) x3) -> ok_tm name T empty x5 star ->
  ok_tm name T empty x6 (hom top_ x5) -> ok_tm name T empty x7 (hom x5 x0) -> ok_tm name T empty x8 (eqv (hom x0 x0) (comp x0 top_ x3 x0 (comp top_ x5 x6 x0 x7)) (unit_ star x0)) -> ok_tm name T empty x9 (hom x0 x1) ->
  ok_tm name T empty x10 (hom top_ x1) -> ok_tm name T empty x11 (hom x5 top_) -> ok_tm name T empty x12 (eqv (hom x5 x1) (comp x5 x0 x7 x1 x9) (comp x5 top_ x11 x1 x10)) -> ok_sub name T empty (list_sub l) (ctx_of ZC).
Proof.
  intros l. intros. apply (args_known empty (ctx_of ZC) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12]); [reflexivity|]. cbn [known]. repeat split;
  match goal with d : ok_tm _ _ _ ?y ?A |- ok_tm _ _ _ (nth _ _ _) ?B => let q := fresh in assert (q : A = B) by (vm_compute; reflexivity); exact (eq_rect _ (fun X => ok_tm name T empty y X) d _ q) end.
Qed.
Lemma ptz_ok : ok_tm name T empty ptz (hom top_ Z_). Proof. apply ctm_sound. vmc. Qed.
Lemma ZCa_ok : ok_sub name T empty (list_sub ZCa) (ctx_of ZC).
Proof. exact (ZC_from _ _ _ _ _ _ _ _ _ _ _ _ _ tE_ok (fst sS_ok) (fst total_same_point) bE_ok (snd total_same_point) zz_ok ptz_ok iB_ok total_is_point pi_ok (snd sS_ok) dn_ok bt_ok). Qed.
Lemma zG_at x0 x1 x2 x3 x4 x7 x8 x9 x10 x11 x12 : sub_ zG [x0; x1; x2; x3; x4; Z_; ptz; x7; x8; x9; x10; x11; x12] = sub_ lxs [x0; x1; top_; x10; x9; top_; x10; arO x0 top_ x2;
  sub_ (kq (v 7) (v 8)) [x0; x1; top_; x10; x9; top_; x2; x10; sub_ (pf bwq) [x0; top_; x1; x2; x3; x4; comp top_ Z_ ptz x0 x7; x8; x9; x10; sub_ (pf kpq) [x0; x7; x1; x9; x11; x10; x12]]]; Z_; x7; x11; x12].
Proof. vm_compute. reflexivity. Qed.
Lemma zty_at x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : let l := [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12] in
  subst_ty (eqv (hom top_ zPO) (comp top_ (v 5) (v 6) zPO zG) (constant_ (v 1) (v 10))) (list_sub l) = eqv (hom top_ (pull n_st top_ x1 x10 top_ x10)) (comp top_ x5 x6 (pull n_st top_ x1 x10 top_ x10) (sub_ zG l)) (constant_ x1 x10).
Proof. vm_compute. reflexivity. Qed.
Definition lift_zero := sub_ zfus ZCa.
Lemma zero_of_lift : ok_tm name T empty lift_zero (eqv (hom top_ loops) (comp top_ Z_ ptz loops gLift) (constant_ Sc base_)).
Proof.
  refine (eq_rect _ (fun A => ok_tm name T empty lift_zero A) (puts _ _ _ _ _ _ (fst zero_abstract) ZCa_ok (snd zero_abstract) (zty_at _ _ _ _ _ _ _ _ _ _ _ _ _)) _ _).
  rewrite zG_at. reflexivity.
Qed.
Definition Czz : Ctx name := ctx_of [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 5)) (v 7)].
Definition czz : eq_ (K := name) := path (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))) [eqn (v 0) (v 2) (comp (v 0) (v 1) (v 3) (v 2) (v 5)) (v 7) (v 8)].
Lemma Czz_ok : ok_ctx name T Czz * ok_tm name T Czz (pf czz) (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 7)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma join_zero P Z O z g g' c q r : ok_tm name T empty P star -> ok_tm name T empty Z star -> ok_tm name T empty O star -> ok_tm name T empty z (hom P Z) -> ok_tm name T empty q (eqv (hom Z O) g g') -> ok_tm name T empty r (eqv (hom P O) (comp P Z z O g') c) ->
  ok_tm name T empty (sub_ (pf czz) [P; Z; O; z; g; g'; q; c; r]) (eqv (hom P O) (comp P Z z O g) c).
Proof.
  intros dP dZ dO dz dq dr. destruct (eqv_ends _ _ _ _ dq) as [g1 g2]. destruct (eqv_ends _ _ _ _ dr) as [_ g3]. refine (puts _ _ _ _ _ _ (fst Czz_ok) _ (snd Czz_ok) eq_refl).
  apply (args_known empty Czz [0; 1; 2; 3; 4; 5; 6; 7; 8]); [reflexivity|]. cbn [known]. repeat split; assumption.
Qed.
Definition gen_zero := sub_ (pf czz) [top_; Z_; loops; ptz; gmap; gLift; gmap_cell; constant_ Sc base_; lift_zero].
Theorem zero_is_constant : ok_tm name T empty gen_zero (eqv (hom top_ loops) (comp top_ Z_ ptz loops gmap) (constant_ Sc base_)).
Proof. exact (join_zero _ _ _ _ _ _ _ _ _ tp_ok zz_ok (snd obs_ok) ptz_ok gmap_is zero_of_lift). Qed.
Print Assumptions zero_is_constant.
