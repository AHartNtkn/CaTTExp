(* A map into a pullback is determined by its two components.

   Let P = X ×_S E with its cell. A map f : W → P is the lift of its composites with up and down
   ([point_is], with the composites of this cell in [point_is_up] and [point_is_down]). So two maps f, g : W → P
   with cells f ; up ≡ g ; up and f ; down ≡ g ; down that agree over S are equal ([same_components]), by a cell
   with exactly these composites ([same_components_up], [same_components_down]). *)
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
(* the unit cell with down, as in Core/PullUnit.v *)
Definition jaD := pf_at (Row 0 5) jgs jgs (tm jj) jb6 jb7 (sub_ FKK (Row 0 5 ++ jgs ++ jgs ++ [tm jj; pf jb6; pf jb7; ls_ (Row 0 5) jgs])) 7.
Definition jRd := path (turn jb7) [turn (one_l jdn)].
Definition jtd : Tm name := let b := jun in calc [(0, false, assoc jj jj jdn); (0, false, pre_ jj jb7); (2, false, pre_ jj (one_l jdn)); (3, false, assoc jj j1 jdn); (2, false, jb7)]
  [(0, 2, pre_ jj (turn jb7), (fun g s => turn (g 1)), preT jj jb7);
   (2, 3, pre_ jj (turn (one_l jdn)), (fun g s => turn (g 2)), preT jj (one_l jdn));
   (1, 2, post_ jpsi jdn, (fun g s => path (path (g 0) [s 0]) [turn (g 4); g 4]), jaD);
   (2, 4, post_ (turn (one_r jj)) jdn, (fun g s => path (s 1) [turn (g 3)]), tri jj jdn);
   (1, 4, post_ jM jdn, (fun g s => path (s 2) [s 3]), postN [jpsi; turn (one_r jj)] jdn);
   (1, 4, post_ (pre_ jj jeps) jdn, (fun g s => s 4), po2 (pre_ jj jeps) jM (v 6) jdn);
   (0, 3, pre_ jj (post_ jeps jdn), (fun g s => path (turn (g 0)) [s 5; g 3]), prepo jj jeps jdn);
   (0, 3, pre_ jj jRd, (fun g s => path (s 0) [s 1]), preN jj [turn jb7; turn (one_l jdn)])]
  (fun g s => s 6) (fun g s => s 7).
Definition jetd := LoopOverCover.faith j1 jj (path (one_l jj) [jun]) (post_ jeps jdn) jRd jtd.
(* a map f into a base change is the lift of any point that agrees with it. 0-4 E, S, p, X, i; 5-8 the point e, x, c; 9 f, 10 e ≡ f ; up, 11 x ≡ f ; down, 12 the condition over S *)
Definition hP := jP. Definition hf_ := mp (v 5) jP (v 9).
Definition hue : eq_ (K := name) := eqn (v 5) (v 0) (v 6) (tm (cmp hf_ jup)) (v 10). Definition hux : eq_ (K := name) := eqn (v 5) (v 3) (v 7) (tm (cmp hf_ jdn)) (v 11).
Definition hc : eq_ (K := name) := eqn (v 5) (v 1) (comp (v 5) (v 0) (v 6) (v 1) (v 2)) (comp (v 5) (v 3) (v 7) (v 1) (v 4)) (v 8).
Definition hsl := path (post_ hue (mpv 0 1 2)) [assoc hf_ jup (mpv 0 1 2); pre_ hf_ jcl; turn (assoc hf_ jdn (mpv 3 1 4)); turn (post_ hux (mpv 3 1 4))].
Definition PIl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3; eq_ty hc; hom (v 5) jP; eq_ty hue; eq_ty hux; eqt_ hc hsl].
Definition hsg := Row 5 4. Definition hsm := mp (v 5) jP (lft 5 PS (Row 0 5) hsg).
Definition hl6 : eq_ (K := name) := lk 5 PS (Row 0 5) hsg 6 (v 0). Definition hl7 : eq_ (K := name) := lk 5 PS (Row 0 5) hsg 7 (v 3).
Definition hka : eq_ (K := name) := eqn (v 5) jP (tm (cmp hf_ jj)) (tm hsm) (sub_ PFs (Row 0 9 ++ jgs ++ Row 9 4)).
Definition hep : eq_ (K := name) := eqn jP jP (tm jj) (unit_ star jP) (v 13).
Definition hth := path (turn hka) [pre_ hf_ hep; one_r hf_].
(* with the cell of the unit as an entry, and its two composites: 13, 14, 15 *)
Definition jRk (b : eq_ (K := name)) u := path (turn b) [turn (one_l u)].
Definition PIe : list (Ty name) := PIl ++ [eq_ty hep; eqt_ (post_ hep jup) (jRk jb6 jup); eqt_ (post_ hep jdn) (jRk jb7 jdn)].
Definition hat k ue ux := pf_at (Row 0 5) hsg jgs (v 9) ue ux (sub_ FKK (Row 0 9 ++ jgs ++ Row 9 4)) k.
Definition trp (m b : map_ (K := name)) : Tm name := let M := mpv 0 1 3 in let B := mpv 1 2 4 in let L := post_ (one_r M) B in let R := path (assoc M i1_ B) [pre_ M (one_l B)] in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty L) (pf L) (pf R) [dom m; cod_ m; cod_ b; tm m; tm b].
Definition hvt (u : map_ (K := name)) (b lk_ ue : eq_ (K := name)) (val w : Tm name) : Tm name :=
  calc [(0, true, lk_); (0, true, ue); (2, true, pre_ hf_ b); (2, false, pre_ hf_ (one_l u)); (3, false, assoc hf_ jj u); (4, false, assoc hf_ j1 u)]
   [(3, 2, pre_ hf_ (turn b), (fun g s => turn (g 2)), preT hf_ b);
    (5, 1, post_ hka u, (fun g s => path (path (g 4) [s 0]) [turn (g 1); g 0]), w);
    (1, 5, post_ (turn hka) u, (fun g s => turn (s 1)), pstT hka u);
    (2, 4, pre_ hf_ (turn (one_l u)), (fun g s => turn (g 3)), preT hf_ (one_l u));
    (3, 4, pre_ hf_ (jRk b u), (fun g s => path (s 0) [s 3]), preN hf_ [turn b; turn (one_l u)]);
    (3, 4, pre_ hf_ (post_ hep u), (fun g s => s 4), pr2 hf_ (post_ hep u) (jRk b u) val);
    (5, 6, post_ (pre_ hf_ hep) u, (fun g s => path (g 4) [s 5; turn (g 5)]), popre hf_ hep u);
    (6, 2, post_ (one_r hf_) u, (fun g s => path (g 5) [g 3]), trp hf_ u);
    (1, 2, post_ hth u, (fun g s => path (s 2) [s 6; s 7]), postN [turn hka; pre_ hf_ hep; one_r hf_] u)]
   (fun g s => s 8) (fun g s => path (turn (g 0)) [g 1]).
Definition hv6 := hvt jup jb6 hl6 hue (v 14) (hat 6 hue hux). Definition hv7 := hvt jdn jb7 hl7 hux (v 15) (hat 7 hue hux).
(* the entries 13 to 15 are there *)
Definition hpa := Row 0 13 ++ [pf jeps0; sub_ jet jea; sub_ jetd jea].
Definition point_is_ := sub_ (pf hth) hpa.
Lemma PIl_ok : ok_ctx name T (ctx_of PIl). Proof. apply closed_sound. vmc. Qed.
Lemma PIe_ok : ok_ctx name T (ctx_of PIe). Proof. apply closed_sound. vmc. Qed.
Theorem unit_value_down : ok_tm name T PSe jetd (eqt_ (post_ jeps jdn) jRd). Proof. apply ctm_sound. vmc. Qed.
Theorem point_is : ok_tm name T (ctx_of PIe) (pf hth) (eq_ty hth). Proof. apply ctm_sound. vmc. Qed.
Theorem point_is_up : ok_tm name T (ctx_of PIe) hv6 (eqt_ (post_ hth jup) (path (turn hl6) [hue])). Proof. apply ctm_sound. vmc. Qed.
Theorem point_is_down : ok_tm name T (ctx_of PIe) hv7 (eqt_ (post_ hth jdn) (path (turn hl7) [hux])). Proof. apply ctm_sound. vmc. Qed.
(* two maps f, g : W → P with equal components. 0-4 as before, 5 W, 6 f, 7 g, 8 f ; up ≡ g ; up, 9 f ; down ≡ g ; down, 10 the condition over S, 11-13 the unit cell and its composites *)
Definition mf := mp (v 5) jP (v 6). Definition mg := mp (v 5) jP (v 7).
Definition mdu : eq_ (K := name) := eqn (v 5) (v 0) (tm (cmp mf jup)) (tm (cmp mg jup)) (v 8).
Definition mdd : eq_ (K := name) := eqn (v 5) (v 3) (tm (cmp mf jdn)) (tm (cmp mg jdn)) (v 9).
Definition mce f := path (assoc f jup (mpv 0 1 2)) [pre_ f jcl; turn (assoc f jdn (mpv 3 1 4))].
Definition mcl := path (post_ mdu (mpv 0 1 2)) [assoc mg jup (mpv 0 1 2); pre_ mg jcl; turn (assoc mg jdn (mpv 3 1 4)); turn (post_ mdd (mpv 3 1 4))].
Definition SMl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; hom (v 5) jP; hom (v 5) jP; eq_ty mdu; eq_ty mdd; eqt_ (mce mf) mcl; eq_ty hep; eqt_ (post_ hep jup) (jRk jb6 jup); eqt_ (post_ hep jdn) (jRk jb7 jdn)].
Definition mep n : eq_ (K := name) := eqn jP jP (tm jj) (unit_ star jP) (v n).
Definition SMl' := firstn 11 SMl ++ [eq_ty (mep 11); eqt_ (post_ (mep 11) jup) (jRk jb6 jup); eqt_ (post_ (mep 11) jdn) (jRk jb7 jdn)].
Definition SM := ctx_of SMl'.
Definition mr0 := rfl (v 5) (v 0) (tm (cmp mf jup)). Definition mr1 := rfl (v 5) (v 3) (tm (cmp mf jdn)).
Definition mc1R := path (post_ mr0 (mpv 0 1 2)) [assoc mf jup (mpv 0 1 2); pre_ mf jcl; turn (assoc mf jdn (mpv 3 1 4)); turn (post_ mr1 (mpv 3 1 4))].
Definition rfa (a b g : map_ (K := name)) : Tm name := let A := mpv 0 1 4 in let B := mpv 1 2 5 in let G := mpv 2 3 6 in let l := post_ (rfl (v 0) (v 2) (tm (cmp A B))) G in let r := path (assoc A B G) [turn (assoc A B G)] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3] (eq_ty l) (pf l) (pf r) [dom a; cod_ a; cod_ b; cod_ g; tm a; tm b; tm g].
Definition mc1 : Tm name := calc [(0, true, assoc mf jup (mpv 0 1 2)); (1, true, pre_ mf jcl); (2, false, assoc mf jdn (mpv 3 1 4))]
  [(0, 0, post_ mr0 (mpv 0 1 2), (fun g s => path (g 0) [turn (g 0)]), rfa mf jup (mpv 0 1 2)); (3, 3, post_ mr1 (mpv 3 1 4), (fun g s => path (g 2) [turn (g 2)]), rfa mf jdn (mpv 3 1 4))]
  (fun g s => path (g 0) [g 1; turn (g 2)]) (fun g s => path (s 0) [g 0; g 1; turn (g 2); turn (s 1)]).
Definition mun := [v 11; v 12; v 13].
Definition mpt := [v 5; tm (cmp mf jup); tm (cmp mf jdn); pf (mce mf)].
Definition maf := Row 0 5 ++ mpt ++ [v 6; pf mr0; pf mr1; mc1] ++ mun.
Definition mag := Row 0 5 ++ mpt ++ [v 7; v 8; v 9; v 10] ++ mun.
Local Notation esb := LoopOverCover.esb.
Definition mth := path (turn (esb hth maf)) [esb hth mag].
Definition rfc (e : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 2)) (refl_ n_cell (ob 0 1) (v 2)) (pf (path E0 [turn E0])) [from e; to e; lhs e; rhs e; pf e].
Definition mvl (u : map_ (K := name)) (l r d : eq_ (K := name)) (w1 w2 : Tm name) : Tm name := let tf := esb hth maf in let tg := esb hth mag in
  calc [(0, true, l); (0, true, d)] [(0, 0, r, (fun g s => path (g 0) [turn (g 0)]), rfc l); (1, 0, post_ tf u, (fun g s => path (turn (g 0)) [s 0]), w1); (1, 2, post_ tg u, (fun g s => path (turn (g 0)) [g 1]), w2);
     (0, 1, post_ (turn tf) u, (fun g s => turn (s 1)), pstT tf u); (0, 2, post_ mth u, (fun g s => path (s 3) [s 2]), postN [turn tf; tg] u)] (fun g s => s 4) (fun g s => g 1).
Definition mv6 := mvl jup (esb hl6 maf) mr0 mdu (sub_ hv6 maf) (sub_ hv6 mag).
Definition mv7 := mvl jdn (esb hl7 maf) mr1 mdd (sub_ hv7 maf) (sub_ hv7 mag).
Definition mpa := Row 0 11 ++ [pf jeps0; sub_ jet jea; sub_ jetd jea].

Lemma SM_ok : ok_ctx name T SM. Proof. apply closed_sound. vmc. Qed.
Lemma same_components' : ok_tm name T SM (pf mth) (eqv (hom (v 5) jP) (v 6) (v 7)). Proof. apply ctm_sound. vmc. Qed.
Lemma same_up' : ok_tm name T SM mv6 (eqt_ (post_ mth jup) mdu). Proof. apply ctm_sound. vmc. Qed.
Lemma same_down' : ok_tm name T SM mv7 (eqt_ (post_ mth jdn) mdd). Proof. apply ctm_sound. vmc. Qed.
(* The entries 11 to 13 are there. The unit cell and its value under the lift are large terms, so this is done for any terms e, q of their types *)
Definition S0 := ctx_of (firstn 11 SMl).
Lemma S0_ok : ok_ctx name T S0. Proof. apply closed_sound. vmc. Qed.
Lemma ps0_ok : ok_sub name T S0 (list_sub (Row 0 5)) P5. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
Definition mpx e a b := Row 0 11 ++ [e; a; b].
Definition epx e : eq_ (K := name) := eqn jP jP (tm jj) (unit_ star jP) e.
Definition mtx e a b : eq_ (K := name) := eqn (v 5) jP (v 6) (v 7) (sub_ (pf mth) (mpx e a b)).
Lemma unit_values e q : ok_tm name T P5 e (typ PSe 5 (Row 0 5 ++ [e; q])) -> ok_tm name T P5 q (typ PSe 6 (Row 0 5 ++ [e; q])) ->
  ok_tm name T S0 (sub_ (sub_ jet (Row 0 5 ++ [e; q])) (Row 0 5)) (typ SM 12 (mpx (sub_ e (Row 0 5)) (sub_ (sub_ jet (Row 0 5 ++ [e; q])) (Row 0 5)) (sub_ (sub_ jetd (Row 0 5 ++ [e; q])) (Row 0 5)))) *
  ok_tm name T S0 (sub_ (sub_ jetd (Row 0 5 ++ [e; q])) (Row 0 5)) (typ SM 13 (mpx (sub_ e (Row 0 5)) (sub_ (sub_ jet (Row 0 5 ++ [e; q])) (Row 0 5)) (sub_ (sub_ jetd (Row 0 5 ++ [e; q])) (Row 0 5)))).
Proof.
  intros de dq. assert (a : ok_sub name T P5 (list_sub (Row 0 5 ++ [e; q])) PSe) by (apply (args_known _ _ [5; 6]); [vmc|exact (de, (dq, tt))]).
  split.
  - refine (puts _ P5 _ _ _ _ P5_ok ps0_ok (puts _ PSe _ _ _ _ PSe_ok a unit_value eq_refl) _). vm_compute. reflexivity.
  - refine (puts _ P5 _ _ _ _ P5_ok ps0_ok (puts _ PSe _ _ _ _ PSe_ok a unit_value_down eq_refl) _). vm_compute. reflexivity.
Qed.
Lemma fill_unit e a b : ok_tm name T S0 e (typ SM 11 (mpx e a b)) -> ok_tm name T S0 a (typ SM 12 (mpx e a b)) -> ok_tm name T S0 b (typ SM 13 (mpx e a b)) ->
  ok_tm name T S0 (pf (mtx e a b)) (eqv (hom (v 5) jP) (v 6) (v 7)) * ok_tm name T S0 (sub_ mv6 (mpx e a b)) (eqt_ (post_ (mtx e a b) jup) mdu) * ok_tm name T S0 (sub_ mv7 (mpx e a b)) (eqt_ (post_ (mtx e a b) jdn) mdd).
Proof.
  intros de da db. assert (s : ok_sub name T S0 (list_sub (mpx e a b)) SM) by (apply (args_known _ _ [11; 12; 13]); [vmc|exact (de, (da, (db, tt)))]).
  split; [split|].
  - refine (puts _ SM _ _ _ _ SM_ok s same_components' _). vm_compute. reflexivity.
  - refine (puts _ SM _ _ _ _ SM_ok s same_up' _). vm_compute. reflexivity.
  - refine (puts _ SM _ _ _ _ SM_ok s same_down' _). vm_compute. reflexivity.
Qed.
Definition ueS := sub_ (pf jeps0) (Row 0 5). Definition uaS := sub_ (sub_ jet jea) (Row 0 5). Definition ubS := sub_ (sub_ jetd jea) (Row 0 5).
Definition mth0 := mtx ueS uaS ubS. Definition mup0 := sub_ mv6 (mpx ueS uaS ubS). Definition mdn0 := sub_ mv7 (mpx ueS uaS ubS).
Lemma ueS_ok : ok_tm name T S0 ueS (typ SM 11 (mpx ueS uaS ubS)). Proof. refine (puts _ P5 _ _ _ _ P5_ok ps0_ok jeps0_ok _). vm_compute. reflexivity. Qed.
Theorem same_components : ok_tm name T S0 (pf mth0) (eqv (hom (v 5) jP) (v 6) (v 7)) * ok_tm name T S0 mup0 (eqt_ (post_ mth0 jup) mdu) * ok_tm name T S0 mdn0 (eqt_ (post_ mth0 jdn) mdd).
Proof. pose proof (unit_values _ _ jeps0_ok jful_ok) as [da db]. exact (fill_unit _ _ _ ueS_ok da db). Qed.
Print Assumptions same_components.
