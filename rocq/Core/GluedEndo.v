(* Let L be the pushout of ι_B*E and ι_C*E along W, with a map can : L → E over S that is the projection on each
   leg, and suppose the maps ι_B*E → ι_B*L and ι_C*E → ι_C*L have inverses. Then every endomorphism of L over E
   is the identity ([endo_is_one]).

   On each leg the cell comes from Core/PieceEndo.v. The two agree over W by Core/PieceCells.v, because
   they agree after can. So r ; f ≡ r for a map r ≡ 1 of the pushout. *)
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
From CaTTExp Require Import Core.PieceEntries.
(* 0 S, 1 E, 2 p, 3 B, 4 ι_B, 5 C, 6 ι_C, 7 W, 8 a : W → ι_B*E, 9 b : W → ι_C*E; L the pushout; 10 π, 11 can, 12 can ; p ≡ π, 13 14 the legs ; can ≡ up,
   15-18 an inverse of ι_B*E → ι_B*L, 19-22 of ι_C*E → ι_C*L, 23 f, 24 ζ *)
Definition PeB := Uo 5 PS [v 1; v 0; v 2; v 3; v 4]. Definition PeC := Uo 5 PS [v 1; v 0; v 2; v 5; v 6].
Definition gps := [v 7; PeB; PeC; v 8; v 9]. Definition gL := push_ gps. Definition gU := upsS gps.
Definition giB := nt gU 1. Definition giC := nt gU 2.
Definition osB := [v 0; v 1; v 2; v 3; v 4; gL; v 10; v 11; v 12; giB; v 13; v 15; v 16; v 17; v 18].
Definition osC := [v 0; v 1; v 2; v 5; v 6; gL; v 10; v 11; v 12; giC; v 14; v 19; v 20; v 21; v 22].
Definition gty (l : list (Tm name)) i := typ (ctx_of OS) i l.
Definition gf := mp gL gL (v 23). Definition gk := mp gL (v 1) (v 11). Definition gz : eq_ (K := name) := eqn gL (v 1) (tm (cmp gf gk)) (v 11) (v 24).
Definition G0l : list (Ty name) := [star; star; ob 1 0; star; ob 3 0; star; ob 5 0; star; hom (v 7) PeB; hom (v 7) PeC; hom gL (v 0); hom gL (v 1); gty osB 8; gty osB 10; gty osC 10; gty osB 11; gty osB 12; gty osB 13; gty osB 14; gty osC 11; gty osC 12; gty osC 13; gty osC 14; hom gL gL; eq_ty gz].
Definition G0 := ctx_of G0l.
(* The cells of Core/PieceEndo.v on the two pieces, their composites with can, and the cell of Core/PieceCells.v over W are variables 25-29 at first *)
Definition gwx (b c tb tc : Tm name) := [v 7; PeB; PeC; gL; v 1; v 8; v 9; giB; giC; v 11; v 23; v 24; nt gU 3; b; c; tb; tc].
Definition gwa := gwx (v 25) (v 26) (v 27) (v 28). Definition gwB := v 25. Definition gwC := v 26.
Definition grR := sub_ (pf wR) gwa.
Definition ge_ t : eq_ (K := name) := eqn (v 7) gL (tm (cmp (mp (v 7) PeB (v 8)) (mp PeB gL giB))) (tm (cmp (mp (v 7) PeC (v 9)) (mp PeC gL giC))) t.
(* the two cells over W *)
Definition gcl := v 29.
Definition gus i := if Nat.eqb i 0 then eqn PeB gL (tm (cmp (mp PeB gL giB) gf)) giB gwB else eqn PeC gL (tm (cmp (mp PeC gL giC) gf)) giC gwC.
(* the condition of push_fuse against wR. 0 W, 1 P, 2 Q, 3 L; 4 a, 5 b, 6 i, 7 j, 8 f, 9 c, 10 11 *)
Definition NRl : list (Ty name) := let c_ x y z f g := comp (v x) (v y) (v f) (v z) (v g) in [star; star; star; star; ob 0 1; ob 0 2; ob 1 3; ob 2 3; ob 3 3; eqv (ob 0 3) (c_ 0 1 3 4 6) (c_ 0 2 3 5 7); eqv (ob 1 3) (c_ 1 3 3 6 8) (v 6); eqv (ob 2 3) (c_ 2 3 3 7 8) (v 7)].
Definition nrn := nicef [v 0; v 1; v 2; v 4; v 5] [v 3; v 6; v 7; v 9] [v 3; v 6; v 7; v 9] [v 8] (fun i => if Nat.eqb i 0 then eqn (v 1) (v 3) (comp (v 1) (v 3) (v 6) (v 3) (v 8)) (v 6) (v 10) else eqn (v 2) (v 3) (comp (v 2) (v 3) (v 7) (v 3) (v 8)) (v 7) (v 11)).
Definition nrr := let a := mpv 0 1 4 in let b := mpv 0 2 5 in let i := mpv 1 3 6 in let j := mpv 2 3 7 in let f := mpv 3 3 8 in
  path (turn (pre_ a (eqn (v 1) (v 3) (tm (cmp i f)) (v 6) (v 10)))) [turn (assoc a i f); post_ (eqn (v 0) (v 3) (tm (cmp a i)) (tm (cmp b j)) (v 9)) f; assoc b j f; pre_ b (eqn (v 2) (v 3) (tm (cmp j f)) (v 7) (v 11))].
Definition nru i := if Nat.eqb i 0 then eqn (v 1) (v 3) (comp (v 1) (v 3) (v 6) (v 3) (v 8)) (v 6) (v 10) else eqn (v 2) (v 3) (comp (v 2) (v 3) (v 7) (v 3) (v 8)) (v 7) (v 11).
Definition nrs i := sidf [v 0; v 1; v 2; v 4; v 5] [v 3; v 6; v 7; v 9] [v 3; v 6; v 7; v 9] [v 8] nru i.
Definition nrt : Tm name := let a := mpv 0 1 4 in let b := mpv 0 2 5 in let i := mpv 1 3 6 in let j := mpv 2 3 7 in let f := mpv 3 3 8 in let c := post_ (eqn (v 0) (v 3) (tm (cmp a i)) (tm (cmp b j)) (v 9)) f in
  calc [(0, false, pre_ a (nru 0)); (1, false, assoc a i f); (2, true, c); (3, true, assoc b j f); (4, true, pre_ b (nru 1))]
   [(2, 0, nrs 0, (fun g s => path (g 1) [g 0]), rfl2 (nrs 0)); (3, 5, nrs 1, (fun g s => path (g 3) [g 4]), rfl2 (nrs 1)); (0, 5, nrn, (fun g s => path (turn (s 0)) [g 2; s 1]), cvp c (nrs 0) (nrs 1))]
   (fun g s => s 2) (fun g s => path (turn (g 0)) [turn (g 1); g 2; g 3; g 4]).
Definition gna := [v 7; PeB; PeC; gL; v 8; v 9; giB; giC; v 23; nt gU 3; gwB; gwC].
Definition gnn : eq_ (K := name) := nicef gps gU gU [v 23] gus.
(* t : e1 ≡ e2 and u : e2 ≡ e3 *)
Definition TRl : list (Ty name) := let e n := eqv (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; e 0; e 1; e 2; eqv (e 0) (v 4) (v 5); eqv (e 0) (v 5) (v 6)].
Definition trt := let e t := eqn (v 0) (v 1) (v 2) (v 3) (v t) in ctr (v 7) (v 8) (e 4) (e 5) (e 6).
Definition gtr := [v 7; gL; lhs gnn; rhs gnn; pf gnn; grR; nt gU 3; sub_ nrt gna; gcl]. Definition gKK := sub_ trt gtr.
Definition gms := gps ++ gU ++ gU ++ [v 23; gwB; gwC; gKK].
Definition gfu := sub_ (pf SFv) gms.
(* r ≡ 1 and r ; f ≡ r give f ≡ 1 *)
Definition FIl : list (Ty name) := [star; ob 0 0; ob 0 0; eqv (ob 0 0) (v 2) (unit_ star (v 0)); eqv (ob 0 0) (comp (v 0) (v 0) (v 2) (v 0) (v 1)) (v 2)].
Definition fit := let u := eqn (v 0) (v 0) (v 2) (unit_ star (v 0)) (v 3) in let f := mpv 0 0 1 in pf (path (turn (one_l f)) [turn (post_ u f); eqn (v 0) (v 0) (tm (cmp (mpv 0 0 2) f)) (v 2) (v 4); u]).
Definition gfi := [gL; v 23; recS gps gU; uniS gps; gfu].
Definition gid := sub_ fit gfi.
Definition G1l := G0l ++ map (fun i => typ (ctx_of WAl) i gwa) [13; 14; 15; 16]. Definition G1 := ctx_of G1l.
Definition G2 := extend G1 (eqt_ (ge_ grR) (ge_ (nt gU 3))).
Lemma G0_ok : ok_ctx name T G0. Proof. apply closed_sound. vmc. Qed.
Lemma G2_ok : ok_ctx name T G2. Proof. apply closed_sound. vmc. Qed.
Lemma NR_ok : ok_ctx name T (ctx_of NRl) * ok_tm name T (ctx_of NRl) nrt (eqt_ nrn nrr). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* 1. The argument, over G2 *)
Definition gWA := ctx_of WAl.
Lemma gwa_ok : ok_sub name T G2 (list_sub gwa) gWA. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma wR_ok : ok_tm name T gWA (pf wR) (eq_ty wR). Proof. apply ctm_sound. vmc. Qed.
Lemma grR_ok : ok_tm name T G2 grR (eq_ty (ge_ grR)). Proof. refine (put _ _ _ _ _ _ (fst WA_ok) gwa_ok wR_ok _). vm_compute. reflexivity. Qed.
Lemma gna_ok : ok_sub name T G2 (list_sub gna) (ctx_of NRl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma gnr_ok : ok_tm name T G2 (sub_ nrt gna) (eqt_ (ge_ (pf gnn)) (ge_ grR)). Proof. refine (put _ _ _ _ _ _ (fst NR_ok) gna_ok (snd NR_ok) _). vm_compute. reflexivity. Qed.
Lemma TR_ok : ok_ctx name T (ctx_of TRl) * ok_tm name T (ctx_of TRl) trt (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma FI_ok : ok_ctx name T (ctx_of FIl) * ok_tm name T (ctx_of FIl) fit (eqv (ob 0 0) (v 1) (unit_ star (v 0))). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma nrn_ok : ok_tm name T (ctx_of NRl) (pf nrn) (eq_ty nrn). Proof. apply ctm_sound. vmc. Qed.
Lemma t4 : ok_tm name T G2 (pf gnn) (typ (ctx_of TRl) 4 gtr). Proof. refine (put _ _ _ _ _ _ (fst NR_ok) gna_ok nrn_ok _). vm_compute. reflexivity. Qed.
Lemma t5 : ok_tm name T G2 grR (typ (ctx_of TRl) 5 gtr). Proof. refine (ok_as _ _ _ _ grR_ok _). vm_compute. reflexivity. Qed.
Lemma t7 : ok_tm name T G2 (sub_ nrt gna) (typ (ctx_of TRl) 7 gtr). Proof. refine (ok_as _ _ _ _ gnr_ok _). vm_compute. reflexivity. Qed.
Lemma gtr_ok : ok_sub name T G2 (list_sub gtr) (ctx_of TRl). Proof. apply (args_known _ _ [4; 5; 7]); [vmc|exact (t4, (t5, (t7, tt)))]. Qed.
Lemma m16 : ok_tm name T G2 gKK (typ MS 16 gms). Proof. refine (put _ _ _ _ _ _ (fst TR_ok) gtr_ok (snd TR_ok) _). vm_compute. reflexivity. Qed.
Lemma gms_ok : ok_sub name T G2 (list_sub gms) MS. Proof. apply (args_known _ _ [16]); [vmc|exact (m16, tt)]. Qed.
Lemma i4 : ok_tm name T G2 gfu (typ (ctx_of FIl) 4 gfi). Proof. refine (put _ _ _ _ _ _ (fst push_fuse) gms_ok (snd push_fuse) _). vm_compute. reflexivity. Qed.
Lemma gfi_ok : ok_sub name T G2 (list_sub gfi) (ctx_of FIl). Proof. apply (args_known _ _ [4]); [vmc|exact (i4, tt)]. Qed.
Lemma gid_ok : ok_tm name T G2 gid (eqv (hom gL gL) (v 23) (unit_ star gL)). Proof. refine (put _ _ _ _ _ _ (fst FI_ok) gfi_ok (snd FI_ok) _). vm_compute. reflexivity. Qed.
(* 2. So the variables can be filled in. The terms of Core/PieceEntries.v are large, so this is done for any terms x, y, z, w of their types *)
Lemma osB_OS : ok_sub name T G0 (list_sub osB) OS_. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma osC_OS : ok_sub name T G0 (list_sub osC) OS_. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Section Fill.
Variables x y z w : Tm name.
Let l := Row 0 15 ++ [x; y; z; w].
Hypotheses (dx : ok_tm name T OS_ x (typ (ctx_of OSe) 15 l)) (dy : ok_tm name T OS_ y (typ (ctx_of OSe) 16 l)) (dz : ok_tm name T OS_ z (typ (ctx_of OSe) 17 l)) (dw : ok_tm name T OS_ w (typ (ctx_of OSe) 18 l)).
Definition fos os := os ++ map (fun t => sub_ t os) [x; y; z; w].
(* the four entries, in any context D that starts with OSe *)
Lemma four D os more : (forall i, In i [15; 16; 17; 18] -> lookup D i = lookup (ctx_of OSe) i) -> ok_sub name T G0 (list_sub os) OS_ -> map (fun u => sub_ u os) (Row 0 15) = os -> length os = 15 ->
  ok_tm name T G0 (sub_ x os) (typ D 15 (fos os ++ more)) * (ok_tm name T G0 (sub_ y os) (typ D 16 (fos os ++ more)) * (ok_tm name T G0 (sub_ z os) (typ D 17 (fos os ++ more)) * ok_tm name T G0 (sub_ w os) (typ D 18 (fos os ++ more)))).
Proof.
  intros same s e n.
  assert (go : forall i A u, lookup D i = lookup (ctx_of OSe) i -> lookup (ctx_of OSe) i = Some A -> ty_in (length (firstn i l)) A = true -> ok_tm name T OS_ u (typ (ctx_of OSe) i l) -> forall os', map (fun u => sub_ u os') (firstn i l) = firstn i (fos os' ++ more) -> ok_sub name T G0 (list_sub os') OS_ -> ok_tm name T G0 (sub_ u os') (typ D i (fos os' ++ more))).
  { intros i A u h found inside d os' e' s'. unfold typ. rewrite h. exact (through G0 OS_ (ctx_of OSe) i A l (fos os' ++ more) os' u OS_ok s' found inside e' d). }
  do 15 (destruct os as [|? os]; [discriminate|]). destruct os; [|discriminate].
  clear e.
  repeat split; (eapply go; [apply same; cbn; tauto|reflexivity|vm_compute; reflexivity|assumption|reflexivity|exact s]).
Qed.
Definition foF os := fos os ++ [v 23; v 24].
Lemma foB_ok : ok_sub name T G0 (list_sub (foF osB)) OF.
Proof. apply (args_known _ _ [15; 16; 17; 18]); [vmc|]. pose proof (four OF osB [v 23; v 24]) as f. destruct f as [a [b [c d]]]; [intros i h; repeat (destruct h as [<-|h]; [reflexivity|]); destruct h|exact osB_OS|reflexivity|reflexivity|exact (a, (b, (c, (d, tt))))]. Qed.
Lemma foC_ok : ok_sub name T G0 (list_sub (foF osC)) OF.
Proof. apply (args_known _ _ [15; 16; 17; 18]); [vmc|]. pose proof (four OF osC [v 23; v 24]) as f. destruct f as [a [b [c d]]]; [intros i h; repeat (destruct h as [<-|h]; [reflexivity|]); destruct h|exact osC_OS|reflexivity|reflexivity|exact (a, (b, (c, (d, tt))))]. Qed.
Definition g2x (b c tb tc cl : Tm name) := Row 0 25 ++ [b; c; tb; tc; cl].
(* the terms of Core/PieceEndo.v and Core/PieceCells.v are large too *)
Variables r rt rc : Tm name.
Definition rwe : eq_ (K := name) := eqn (from pwe) (to pwe) (lhs pwe) (rhs pwe) r.
Hypotheses (dr : ok_tm name T OF r (eq_ty pwe)) (drt : ok_tm name T OF rt (eqt_ (post_ rwe acn) (path (assoc ain pf_ acn) [pre_ ain pz]))) (drc : ok_tm name T OG rc (eqv (eq_ty (qg 22)) (v 22) (v 23))).
Definition fB := sub_ r (foF osB). Definition fC := sub_ r (foF osC). Definition ftB := sub_ rt (foF osB). Definition ftC := sub_ rt (foF osC).
Lemma pieces_ok cl : ok_tm name T G0 fB (typ G2 25 (g2x fB fC ftB ftC cl)) * ok_tm name T G0 fC (typ G2 26 (g2x fB fC ftB ftC cl)) * ok_tm name T G0 ftB (typ G2 27 (g2x fB fC ftB ftC cl)) * ok_tm name T G0 ftC (typ G2 28 (g2x fB fC ftB ftC cl)).
Proof.
  repeat split; [refine (puts G0 OF (foF osB) r _ _ OF_ok foB_ok dr _)|refine (puts G0 OF (foF osC) r _ _ OF_ok foC_ok dr _)|refine (puts G0 OF (foF osB) rt _ _ OF_ok foB_ok drt _)|refine (puts G0 OF (foF osC) rt _ _ OF_ok foC_ok drt _)]; vm_compute; reflexivity.
Qed.
Section Over_W.
Variables b c tb tc : Tm name.
Definition frR := sub_ (pf wR) (gwx b c tb tc). Definition frt := sub_ wts (gwx b c tb tc).
Definition foG := fos osB ++ [v 7; v 8; tm (cmp (mp (v 7) PeC (v 9)) (mp PeC gL giC)); frR; nt gU 3; frt].
Definition fcl := sub_ rc foG.
Hypotheses (db : ok_tm name T G0 b (typ G2 25 (g2x b c tb tc fcl))) (dc : ok_tm name T G0 c (typ G2 26 (g2x b c tb tc fcl))) (dtb : ok_tm name T G0 tb (typ G2 27 (g2x b c tb tc fcl))) (dtc : ok_tm name T G0 tc (typ G2 28 (g2x b c tb tc fcl))).
Lemma fwa_ok : ok_sub name T G0 (list_sub (gwx b c tb tc)) gWA.
Proof. apply (args_known _ _ [13; 14; 15; 16]); [vmc|]. repeat split; [exact (eq_rect _ _ db _ eq_refl)|exact (eq_rect _ _ dc _ eq_refl)|exact (eq_rect _ _ dtb _ eq_refl)|exact (eq_rect _ _ dtc _ eq_refl)]. Qed.
Lemma foG_ok : ok_sub name T G0 (list_sub foG) OG.
Proof.
  apply (args_known _ _ [15; 16; 17; 18; 22; 24]); [vmc|]. pose proof (four OG osB [v 7; v 8; tm (cmp (mp (v 7) PeC (v 9)) (mp PeC gL giC)); frR; nt gU 3; frt]) as f.
  destruct f as [e0 [e1 [e2 e3]]]; [|exact osB_OS|reflexivity|reflexivity|].
  { intros i h. destruct h as [<-|[<-|[<-|[<-|[]]]]]; reflexivity. }
  refine (e0, (e1, (e2, (e3, (_, (_, tt)))))).
  - refine (puts _ gWA _ _ _ _ (fst WA_ok) fwa_ok wR_ok _). vm_compute. reflexivity.
  - refine (puts _ gWA _ _ _ _ (fst WA_ok) fwa_ok (snd WA_ok) _). vm_compute. reflexivity.
Qed.
Lemma fcl_ok : ok_tm name T G0 fcl (typ G2 29 (g2x b c tb tc fcl)).
Proof. refine (puts _ OG _ _ _ _ OG_ok foG_ok drc _). vm_compute. reflexivity. Qed.
End Over_W.
Lemma fill_all b c tb tc cl : let l := g2x b c tb tc cl in ok_tm name T G0 b (typ G2 25 l) -> ok_tm name T G0 c (typ G2 26 l) -> ok_tm name T G0 tb (typ G2 27 l) -> ok_tm name T G0 tc (typ G2 28 l) -> ok_tm name T G0 cl (typ G2 29 l) ->
  ok_tm name T G0 (sub_ gid l) (eqv (hom gL gL) (v 23) (unit_ star gL)).
Proof.
  intros l0 db dc dtb dtc dcl. assert (a : ok_sub name T G0 (list_sub l0) G2) by (apply (args_known _ _ [25; 26; 27; 28; 29]); [vmc|exact (db, (dc, (dtb, (dtc, (dcl, tt)))))]).
  refine (puts _ G2 _ _ _ _ G2_ok a gid_ok _). vm_compute. reflexivity.
Qed.
Definition fgid := sub_ gid (g2x fB fC ftB ftC (fcl fB fC ftB ftC)).
Lemma filled : ok_tm name T G0 fgid (eqv (hom gL gL) (v 23) (unit_ star gL)).
Proof. pose proof (pieces_ok (fcl fB fC ftB ftC)) as [[[db dc] dtb] dtc]. exact (fill_all _ _ _ _ _ db dc dtb dtc (fcl_ok _ _ _ _ db dc dtb dtc)). Qed.
End Fill.
(* every map f : L → L over E is the identity *)
Definition gid0 := fgid (nt oar 15) (nt oar 16) (nt oar 17) (nt oar 18) pw pwt (sub_ cn_t qcn).
Theorem endo_is_one : ok_tm name T G0 gid0 (eqv (hom gL gL) (v 23) (unit_ star gL)).
Proof. exact (filled _ _ _ _ o15 o16 o17 o18 _ _ _ endo_cell endo_cell_at cells_over_E). Qed.
Print Assumptions endo_is_one.
