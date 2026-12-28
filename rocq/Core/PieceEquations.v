(* A point of ι*E that agrees with y : W → L after can : L → E is sent to y.

   L has a map π to S and a map can to E over S, and ι : B → S. The setting is that in : ι*E → L is over
   can's restriction ι*L → ι*E, in one direction: can_B ; in ≡ up. For a point (e, k, c) of ι*E and
   a cell α : e ≡ y ; can, the map [e, k, c] ; in is equal to y ([same_in_piece]), by a cell whose
   composite with can gives α back ([same_in_piece_at]). *)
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
(* 0 S, 1 E, 2 p, 3 B, 4 ι : B → S, 5 L, 6 π, 7 can, 8 can ; p ≡ π, 9 in : ι*E → L, 10 can_B ; in ≡ up, 11 W, 12 13 14 a point (e, k, c) of ι*E, 15 y : W → L, 16 e ≡ y ; can *)
Local Notation plb := (pull n_st).
Definition ap := mpv 1 0 2. Definition aio := mpv 3 0 4. Definition api := mpv 5 0 6. Definition acn := mpv 5 1 7.
Definition akc : eq_ (K := name) := eqn (v 5) (v 0) (tm (cmp acn ap)) (v 6) (v 8).
Definition aPs := [v 1; v 0; v 2; v 3; v 4]. Definition aLs := [v 5; v 0; v 6; v 3; v 4].
Definition aP := Uo 5 PS aPs. Definition aQ := Uo 5 PS aLs.
Definition aup := mp aP (v 1) (gn 5 PS aPs 6). Definition adn := mp aP (v 3) (gn 5 PS aPs 7). Definition acl : eq_ (K := name) := eqn aP (v 0) (tm (cmp aup ap)) (tm (cmp adn aio)) (gn 5 PS aPs 8).
Definition bup' := mp aQ (v 5) (gn 5 PS aLs 6). Definition bdn' := mp aQ (v 3) (gn 5 PS aLs 7). Definition bcl : eq_ (K := name) := eqn aQ (v 0) (tm (cmp bup' api)) (tm (cmp bdn' aio)) (gn 5 PS aLs 8).
(* can on the restrictions *)
Definition ata := [aQ; tm (cmp bup' acn); tm bdn'; pf (path (assoc bup' acn ap) [pre_ bup' akc; bcl])].
Definition acB := mp aQ aP (lft 5 PS aPs ata).
Definition ain := mp aP (v 5) (v 9). Definition an1 : eq_ (K := name) := eqn aQ (v 5) (tm (cmp acB ain)) (tm bup') (v 10).
Definition asg := [v 11; v 12; v 13; v 14]. Definition ae := mpv 11 1 12. Definition ak_ := mpv 11 3 13. Definition ac : eq_ (K := name) := eqn (v 11) (v 0) (tm (cmp ae ap)) (tm (cmp ak_ aio)) (v 14).
Definition ay := mpv 11 5 15. Definition aal : eq_ (K := name) := eqn (v 11) (v 1) (v 12) (tm (cmp ay acn)) (v 16).
Definition UF : list (Ty name) := [star; star; ob 1 0; star; ob 3 0; star; ob 5 0; ob 5 1; eq_ty akc; hom aP (v 5); eq_ty an1; star; ob 11 1; ob 11 3; eq_ty ac; ob 11 5; eq_ty aal].
Definition ayc := path (turn (pre_ ay akc)) [turn (assoc ay acn ap); turn (post_ aal ap); ac].
Definition ays := [v 11; v 15; v 13; pf ayc]. Definition ayh := mp (v 11) aQ (lft 5 PS aLs ays).
Definition al6 : eq_ (K := name) := lk 5 PS aLs ays 6 (v 5). Definition al7 : eq_ (K := name) := lk 5 PS aLs ays 7 (v 3).
Definition aue := path aal [post_ al6 acn; assoc ayh bup' acn].
Definition alsR : eq_ (K := name) := path (post_ al6 api) [assoc ayh bup' api; pre_ ayh bcl; turn (assoc ayh bdn' aio); turn (post_ al7 aio)].
Definition tyU t := match infer name T (check_premises name T 60) (ctx_of UF) t with Some A => true | _ => false end.
Definition chU t (e e' : eq_ (K := name)) := ctm (ctx_of UF) t (eqv (eq_ty e) (pf e) (pf e')).
Definition ali : eq_ (K := name) := lk 5 PS aPs ata 6 (v 1).
Definition aci : eq_ (K := name) := eqn aP (v 1) (tm (cmp ain acn)) (tm aup) (v 17).
Definition ancR := path (assoc acB ain acn) [pre_ acB aci; turn ali].
Definition UEl := UF ++ [eq_ty aci; eqv (eq_ty (post_ an1 acn)) (pf (post_ an1 acn)) (pf ancR)].
Definition chE t (e e' : eq_ (K := name)) := ctm (ctx_of UEl) t (eqv (eq_ty e) (pf e) (pf e')).
Definition atc : eq_ (K := name) := path (assoc bup' acn ap) [pre_ bup' akc; bcl].
Definition amid := path (post_ aal ap) [assoc ay acn ap; pre_ ay akc; ayc].
Definition aKR := path (post_ aue ap) [assoc ayh (cmp bup' acn) ap; pre_ ayh atc; turn (assoc ayh bdn' aio); turn (post_ al7 aio)].
Definition aK1 : Tm name := calc [(0, true, ac); (0, true, post_ aal ap); (2, true, assoc ay acn ap); (3, true, pre_ ay akc)] [(4, 1, ayc, (fun g s => path (turn (g 3)) [turn (g 2); turn (g 1); g 0]), rfl2 ayc)] (fun g s => g 0) (fun g s => path (g 1) [g 2; g 3; s 0]).
(* 0 W, 1 Q, 2 L, 3 E, 4 S; 5 h, 6 u, 7 can, 8 p, 9 π, 10 can ; p ≡ π, 11 y, 12 y ≡ h ; u *)
Definition l6d : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eqv (ob 2 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9); ob 0 2; eqv (ob 0 2) (v 11) (comp (v 0) (v 1) (v 5) (v 2) (v 6))].
Definition l6g (h u cn p pi y : map_ (K := name)) (kc a : eq_ (K := name)) : eq_ (K := name) * eq_ (K := name) := (assoc h u pi, path (turn (post_ a pi)) [turn (pre_ y kc); turn (assoc y cn p); post_ (post_ a cn) p; post_ (assoc h u cn) p; assoc h (cmp u cn) p; pre_ h (assoc u cn p); pre_ h (pre_ u kc)]).
Definition l6_ (h u cn p pi y : map_ (K := name)) (kc a : eq_ (K := name)) : Tm name :=
  let '(L, R) := l6g (mpv 0 1 5) (mpv 1 2 6) (mpv 2 3 7) (mpv 3 4 8) (mpv 2 4 9) (mpv 0 2 11) (eqn (v 2) (v 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9) (v 10)) (eqn (v 0) (v 2) (v 11) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 12)) in
  under l6d (eq_ty L) (pf L) (pf R) [dom h; cod_ h; cod_ u; cod_ cn; cod_ p; tm h; tm u; tm cn; tm p; tm pi; pf kc; tm y; pf a].
Definition aK2 : Tm name := let P e := post_ e ap in let h := ayh in let u := bup' in
  calc [(0, true, P aal); (1, true, P (post_ al6 acn)); (2, true, P (assoc h u acn)); (3, true, assoc h (cmp u acn) ap); (4, true, pre_ h (assoc u acn ap)); (5, true, pre_ h (pre_ u akc)); (6, true, pre_ h bcl); (7, false, assoc h bdn' aio); (8, false, post_ al7 aio);
     (1, true, assoc ay acn ap); (10, true, pre_ ay akc); (11, true, post_ al6 api)]
   [(12, 6, assoc h u api, (fun g s => path (turn (g 11)) [turn (g 10); turn (g 9); g 1; g 2; g 3; g 4; g 5]), l6_ h u acn ap api ay akc al6);
    (11, 9, ayc, (fun g s => path (g 11) [s 0; g 6; turn (g 7); turn (g 8)]), ls_ aLs ays);
    (0, 3, P aue, (fun g s => path (g 0) [g 1; g 2]), postN [aal; post_ al6 acn; assoc h u acn] ap);
    (4, 7, pre_ h atc, (fun g s => path (g 4) [g 5; g 6]), preN h [assoc u acn ap; pre_ u akc; bcl])]
  (fun g s => path (g 0) [g 9; g 10; s 1]) (fun g s => path (s 2) [g 3; s 3; turn (g 7); turn (g 8)]).
Definition aKK := ctr aK1 aK2 ac amid aKR.
Definition aPFa := aPs ++ asg ++ ata ++ [tm ayh; pf aue; pf al7; aKK].
Definition aPF : eq_ (K := name) := eqn (v 11) aP (tm (cmp ayh acB)) (lft 5 PS aPs asg) (sub_ PFs aPFa).
Definition ax0 := mp (v 11) aP (lft 5 PS aPs asg).
(* φ : [e, k, c] ; in ≡ y *)
Definition aphi := path (turn (post_ aPF ain)) [assoc ayh acB ain; pre_ ayh an1; turn al6].
(* φ after can. 0 W, 1 P, 2 L, 3 E; 4 a, 5 b, 6 a ≡ b; 7 in, 8 can, 9 up, 10 in ; can ≡ up *)
Definition l7g (c : eq_ (K := name)) (i cn u : map_ (K := name)) (ci : eq_ (K := name)) : eq_ (K := name) * eq_ (K := name) := let a := lhs_m c in let b := rhs_m c in
  (post_ (post_ c i) cn, path (assoc a i cn) [pre_ a ci; post_ c u; turn (pre_ b ci); turn (assoc b i cn)]).
Definition l7_ (c : eq_ (K := name)) (i cn u : map_ (K := name)) (ci : eq_ (K := name)) : Tm name :=
  let '(L, R) := l7g (eqn (v 0) (v 1) (v 4) (v 5) (v 6)) (mpv 1 2 7) (mpv 2 3 8) (mpv 1 3 9) (eqn (v 1) (v 3) (comp (v 1) (v 2) (v 7) (v 3) (v 8)) (v 9) (v 10)) in
  under [star; star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 1 2; ob 2 3; ob 1 3; eqv (ob 1 3) (comp (v 1) (v 2) (v 7) (v 3) (v 8)) (v 9)] (eq_ty L) (pf L) (pf R)
   [from c; to c; cod_ i; cod_ cn; lhs c; rhs c; pf c; tm i; tm cn; tm u; pf ci].
Definition a6e : eq_ (K := name) := lk 5 PS aPs asg 6 (v 1).
(* the cell e ≡ y ; can of a cell [e, k, c] ; in ≡ y *)
Definition back_of (q : eq_ (K := name)) := path a6e [turn (pre_ ax0 aci); turn (assoc ax0 ain acn); post_ q acn].
Definition aat : Tm name := pf_at aPs asg ata (tm ayh) aue al7 (sub_ FKK aPFa) 6.
Definition aefT : Tm name := let h := ayh in let P e := post_ e acn in let hb := cmp h acB in
  calc [(0, true, aal); (1, true, P al6); (2, true, assoc h bup' acn); (3, false, pre_ h (turn ali)); (4, false, assoc h acB aup); (5, false, pre_ hb aci); (6, false, assoc hb ain acn);
     (6, true, assoc h acB (cmp ain acn)); (8, false, pre_ h (assoc acB ain acn)); (9, false, assoc h (cmp acB ain) acn); (0, true, a6e); (11, false, pre_ ax0 aci); (12, false, assoc ax0 ain acn)]
   [(5, 11, post_ aPF aup, (fun g s => path (path (g 4) [g 3]) [turn (path (g 0) [g 1; g 2]); g 10]), aat);
    (7, 13, P (post_ aPF ain), (fun g s => path (g 6) [g 5; s 0; turn (g 11); turn (g 12)]), l7_ aPF ain acn aup aci);
    (13, 7, P (turn (post_ aPF ain)), (fun g s => turn (s 1)), pstT (post_ aPF ain) acn);
    (7, 10, P (assoc h acB ain), (fun g s => path (g 6) [g 7; turn (g 8); turn (g 9)]), pn false h acB ain acn);
    (8, 4, pre_ h (pre_ acB aci), (fun g s => path (turn (g 7)) [g 5; g 4]), prpr false h acB aci);
    (9, 3, pre_ h ancR, (fun g s => path (g 8) [s 4; g 3]), preN h [assoc acB ain acn; pre_ acB aci; turn ali]);
    (9, 3, pre_ h (post_ an1 acn), (fun g s => s 5), pr2 h (post_ an1 acn) ancR (v 18));
    (10, 2, P (pre_ h an1), (fun g s => path (g 9) [s 6; turn (g 2)]), popre h an1 acn);
    (2, 1, P (turn al6), (fun g s => turn (g 1)), pstT al6 acn);
    (13, 1, P aphi, (fun g s => path (s 2) [s 3; s 7; s 8]), postN [turn (post_ aPF ain); assoc h acB ain; pre_ h an1; turn al6] acn)]
  (fun g s => path (g 10) [turn (g 11); turn (g 12); s 9]) (fun g s => g 0).
Theorem UE_ok : ok_ctx name T (ctx_of UEl). Proof. apply closed_sound. vmc. Qed.
Theorem UF_ok : ok_ctx name T (ctx_of UF). Proof. apply closed_sound. vmc. Qed.
Theorem same_in_piece : ok_tm name T (ctx_of UF) (pf aphi) (eqv (ob 11 5) (tm (cmp ax0 ain)) (v 15)). Proof. apply ctm_sound. vmc. Qed.
Theorem same_in_piece_at : ok_tm name T (ctx_of UEl) aefT (eqt_ (back_of aphi) aal). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions same_in_piece_at.
