(* Two maps h, h′ : ℤ → X with cells u : suc ; h ≡ h, u′ : suc ; h′ ≡ h′ and a : z ; h ≡ z ; h′
   are equal, and the cell b : h ≡ h′ commutes with the successor ([integers_same]):

     suc ◃ b  ≡  u · b · u′⁻¹                                              ([integers_same_suc])

   With ω = [υ], the lift of the universal structure, Core/IntegerMorphisms.v gives θ : ω ; h ≡ [τ]
   and θ′ : ω ; h′ ≡ [τ] for the same τ, and their values after suc. As ω ≡ 1, the cell
   θ · θ′⁻¹ is ω ◃ b for a cell b (Core/FullyFaithful.v), and it is enough to compare the two sides
   after ω ([faith]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.FullyFaithful Core.IntegerMorphisms.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Two maps h, h′ : ℤ → X with suc ; h ≡ h and suc ; h′ ≡ h′ *)
Definition om := rmZ [v 0] ys. Definition ku := kZ [v 0] ys 3. Definition sS := ystr 3.
Definition mhi i := mp ZO (v 1) (v (2 + i)). Definition mui i := eqn ZO (v 1) (tm (cmp sS (mhi i))) (v (2 + i)) (v (4 + i)).
Definition t0 := mp ZO (v 1) (v 6). Definition kt := eqn ZO (v 1) (tm (cmp sS t0)) (tm (cmp t0 i1X)) (v 7).
Definition thi i := eqn ZO (v 1) (tm (cmp om (mhi i))) (v 6) (v (8 + i)).
Definition usi i := path (mui i) [turn (one_r (mhi i))].
Definition atR (h : map_ (K := name)) (phi us t : eq_ (K := name)) := path (turn (assoc sS om h)) [post_ ku h; path (assoc om sS h) [pre_ om us; turn (assoc om h i1X); post_ phi i1X]; turn t].
Definition W0 : list (Ty name) := [star; star; hom ZO (v 1); hom ZO (v 1); eq_ty (mui 0); eq_ty (mui 1); hom ZO (v 1); eq_ty kt; eq_ty (thi 0); eq_ty (thi 1)].
Definition htT i := eqv (eq_ty (pre_ sS (thi i))) (pf (pre_ sS (thi i))) (pf (atR (mhi i) (thi i) (usi i) kt)).
Definition WL := W0 ++ [htT 0; htT 1].
Definition un := eqn ZO ZO (tm om) (unit_ star ZO) (uniZ [v 0]).
Definition b0 := path (thi 0) [turn (thi 1)].
Definition bb := fl un b0 (mhi 0) (mhi 1).
Definition a2i i := assoc om sS (mhi i). Definition wi i := pre_ om (mui i). Definition Pi_ i := path (turn (assoc sS om (mhi i))) [post_ ku (mhi i)].
Definition nn := path (turn (one_r t0)) [turn kt].
(* L5: suc ◃ θ ≡ (P · a₂ · ω◃u) · θ · n *)
Definition QL : list (Tm name) -> Tm name := fun args => let R := mpv 0 1 4 in let s := mpv 1 2 5 in let h1 := mpv 2 3 6 in let h0 := mpv 1 3 7 in let i := id_ (K := name) (v 3) in let u := eqvv 1 3 (tm (cmp s h1)) (v 7) 8 in let t := mpv 0 3 9 in let th := eqvv 0 3 (tm (cmp R h0)) (v 9) 10 in
  let l := path (assoc R s h1) [pre_ R (path u [turn (one_r h0)]); turn (assoc R h0 i); post_ th i] in let r := path (assoc R s h1) [pre_ R u; th; turn (one_r t)] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eq_ty u; ob 0 3; eq_ty th] (eq_ty l) (pf l) (pf r) args.
Definition L5 i := let q := path (assoc om sS (mhi i)) [pre_ om (usi i); turn (assoc om (mhi i) i1X); post_ (thi i) i1X] in let q' := path (a2i i) [wi i; thi i; turn (one_r t0)] in
  let l := pre_ sS (thi i) in let m := atR (mhi i) (thi i) (usi i) kt in let m' := path (Pi_ i) [q'; turn kt] in let r := path (Pi_ i) [a2i i; wi i; thi i; nn] in
  let t1 := QL [ZO; ZO; ZO; v 1; tm om; tm sS; v (2 + i); v (2 + i); v (4 + i); v 6; v (8 + i)] in
  let t2 := rebrk [(true, Pi_ i); (true, a2i i); (true, wi i); (true, thi i); (false, one_r t0); (false, kt)] (fun g => path (ne g 0) [path (ne g 1) [ne g 2; ne g 3; turn (ne g 4)]; turn (ne g 5)]) (fun g => path (ne g 0) [ne g 1; ne g 2; ne g 3; path (turn (ne g 4)) [turn (ne g 5)]]) in
  ctr (v (10 + i)) (ctr (seg (Pi_ i) q q' (turn kt) t1) t2 m m' r) l m r.
Definition zb := pre_ sS bb. Definition zb' := path (mui 0) [bb; turn (mui 1)].
(* L1: ω ◃ (suc ◃ b), L2: (ω ; suc) ◃ b through ku, L3: suc ◃ (ω ◃ b), L4: suc ◃ (θ · θ′⁻¹) *)
Definition L1 := pre2 om sS bb.
Definition L2 := let s := mpv 0 1 3 in let F := mpv 1 2 4 in let y := mpv 0 2 5 in let k := eqvv 0 2 (tm (cmp s F)) (v 5) 6 in let b := eqvv 2 7 (v 8) (v 9) 10 in let P j := path (turn (assoc s F (mpv 2 7 j))) [post_ k (mpv 2 7 j)] in
  let l := pre_ y b in let r := path (turn (P 8)) [pre_ s (pre_ F b); P 9] in
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty k; star; ob 2 7; ob 2 7; eq_ty b] (eq_ty l) (pf l) (pf r) [ZO; ZO; ZO; tm sS; tm om; tm (cmp om sS); pf ku; v 1; v 2; v 3; pf bb].
Definition L3 := let s := mpv 0 1 2 in let z i := eqvv 1 3 (v 4) (v 5) i in let l := pre_ s (z 6) in
  under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty (z 6); eq_ty (z 6); eqv (eq_ty (z 6)) (v 6) (v 7)] (eq_ty l) (pf l) (pf (pre_ s (z 7))) [ZO; ZO; tm sS; v 1; lhs b0; rhs b0; pf (pre_ om bb); pf b0; ful_ un b0 (mhi 0) (mhi 1)].
Definition L4 := let s := mpv 0 1 2 in let x := eqvv 1 3 (v 4) (v 5) 6 in let y := eqvv 1 3 (v 7) (v 5) 8 in let l := pre_ s (path x [turn y]) in let r := path (pre_ s x) [turn (pre_ s y)] in
  under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty x; ob 1 3; eq_ty y] (eq_ty l) (pf l) (pf r) [ZO; ZO; tm sS; v 1; lhs b0; v 6; v 8; rhs b0; v 9].
Definition L6 := let s := mpv 0 1 2 in let e a b c := eqvv 1 3 (v a) (v b) c in let x := e 4 5 6 in let y := e 5 7 8 in let z := e 9 7 10 in
  let l := pre_ s (path x [y; turn z]) in let r := path (pre_ s x) [pre_ s y; turn (pre_ s z)] in
  under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty x; ob 1 3; eq_ty y; ob 1 3; eq_ty z] (eq_ty l) (pf l) (pf r) [ZO; ZO; tm om; v 1; lhs (mui 0); v 2; v 4; v 3; pf bb; lhs (mui 1); v 5].
(* all of it in one coherence *)
Definition BG : list (Tm name) -> Tm name := fun args => let e a b c := eqvv 0 1 (v a) (v b) c in
  let a2 := e 2 3 4 in let P := e 5 2 6 in let w := e 3 7 8 in let th := e 7 9 10 in let n := e 9 11 12 in let a2' := e 13 14 15 in let P' := e 16 13 17 in let w' := e 14 18 19 in let th' := e 18 9 20 in
  let xs := e 5 11 21 in let xs' := e 16 11 23 in let s0 := e 5 16 25 in let s1 := e 5 16 27 in let yb := e 2 13 29 in let z1 := e 3 14 31 in let wb := e 7 18 33 in let o := ob 0 1 in
  let r := path w [wb; turn w'] in let iz x (y : eq_ (K := name)) : Ty name := eqv (eq_ty x) (pf x) (pf y) in
  under [star; star; o; o; eq_ty a2; o; eq_ty P; o; eq_ty w; o; eq_ty th; o; eq_ty n; o; o; eq_ty a2'; o; eq_ty P'; o; eq_ty w'; eq_ty th';
     eq_ty xs; iz xs (path P [a2; w; th; n]); eq_ty xs'; iz xs' (path P' [a2'; w'; th'; n]); eq_ty s0; iz s0 (path xs [turn xs']); eq_ty s1; iz s1 s0;
     eq_ty yb; iz yb (path (turn P) [s1; P']); eq_ty z1; iz z1 (path (turn a2) [yb; a2']); eq_ty wb; iz wb (path th [turn th'])] (eq_ty z1) (pf z1) (pf r) args.
Definition LL t5 t5' := BG [ZO; v 1; lhs (a2i 0); rhs (a2i 0); pf (a2i 0); lhs (Pi_ 0); pf (Pi_ 0); rhs (wi 0); pf (wi 0); v 6; v 8; rhs nn; pf nn; lhs (a2i 1); rhs (a2i 1); pf (a2i 1); lhs (Pi_ 1); pf (Pi_ 1); rhs (wi 1); pf (wi 1); v 9;
  pf (pre_ sS (thi 0)); t5; pf (pre_ sS (thi 1)); t5'; pf (pre_ sS b0); L4; pf (pre_ sS (pre_ om bb)); L3; pf (pre_ (cmp om sS) bb); L2; pf (pre_ om zb); L1; pf (pre_ om bb); ful_ un b0 (mhi 0) (mhi 1)].
(* ε : φ ≡ 1 and φ ◃ z ≡ φ ◃ z′ give z ≡ z′ *)
Definition faith (eps z z' : eq_ (K := name)) (t : Tm name) := let a := lhs_m z in let b := rhs_m z in let e a b c := eqvv 0 1 (v a) (v b) c in
  let k x := path (turn (e 2 3 4)) [turn (e 5 2 6); x; e 7 8 9; e 8 10 11] in let o := ob 0 1 in
  let u := under [star; star; o; o; eq_ty (e 2 3 4); o; eq_ty (e 5 2 6); o; o; eq_ty (e 7 8 9); o; eq_ty (e 8 10 11); eq_ty (e 5 7 0); eq_ty (e 5 7 0); eqv (eq_ty (e 5 7 0)) (v 12) (v 13)] (eqv o (v 3) (v 10)) (pf (k (e 5 7 12))) (pf (k (e 5 7 13)))
    [from z; to z; lhs (one_l a); rhs (one_l a); pf (one_l a); lhs (post_ eps a); pf (post_ eps a); lhs (post_ eps b); rhs (post_ eps b); pf (post_ eps b); rhs (one_l b); pf (one_l b); pf (pre_ (lhs_m eps) z); pf (pre_ (lhs_m eps) z'); t] in
  ctr (csy (nbl eps z) z (nb_ eps z)) (ctr u (nb_ eps z') (nbl eps z) (nbl eps z') z') z (nbl eps z) z'.
Definition agr t5 t5' := faith un zb zb' (ctr (LL t5 t5') (csy (pre_ om zb') (path (wi 0) [pre_ om bb; turn (wi 1)]) L6) (pre_ om zb) (path (wi 0) [pre_ om bb; turn (wi 1)]) (pre_ om zb')).
(* 2. From the kernel's form of the cell after suc to the one with the component u *)
Definition QC : list (Tm name) -> Tm name := fun args => let R := mpv 0 1 4 in let s := mpv 1 2 5 in let h1 := mpv 2 3 6 in let h0 := mpv 1 3 7 in let i := id_ (K := name) (v 3) in
  let u := eqvv 1 3 (tm (cmp s h1)) (v 7) 8 in let w := eqvv 1 3 (tm (cmp s h1)) (tm (cmp h0 i)) 9 in let w' := path u [turn (one_r h0)] in let t := mpv 0 3 11 in let th := eqvv 0 3 (tm (cmp R h0)) (v 11) 12 in let q k := path (assoc R s h1) [pre_ R k; turn (assoc R h0 i); post_ th i] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eq_ty u; eq_ty w; eqv (eq_ty w) (v 9) (pf w'); ob 0 3; eq_ty th] (eq_ty (q w)) (pf (q w)) (pf (q w')) args.
Definition tm0 := rmZ [v 0] (taX (v 3)). Definition th6 := eqn ZO (v 1) (tm (cmp om mh)) (tm tm0) (v 6). Definition kt6 := kZ [v 0] (taX (v 3)) 3.
Definition us3 := usM 3.
Definition MT : Ctx name := let l := pre_ sS th6 in let r := atR mh th6 (uh 3) kt6 in extend (extend MZ (eq_ty th6)) (eqv (eq_ty l) (pf l) (pf r)).
Definition cvT := let q u := path (assoc om sS mh) [pre_ om u; turn (assoc om mh i1X); post_ th6 i1X] in let P0 := path (turn (assoc sS om mh)) [post_ ku mh] in
  let l := pre_ sS th6 in let m := atR mh th6 (uh 3) kt6 in let r := atR mh th6 us3 kt6 in
  ctr (v 7) (seg P0 (q (uh 3)) (q us3) (turn kt6) (QC [ZO; ZO; ZO; v 1; tm om; tm sS; v 2; v 2; v 5; pf (uh 3); uoZ 3; tm tm0; v 6])) l m r.
(* 3. The two maps with their cells, over QZ *)
Definition WLc := ctx_of WL.
Definition D5 := ctx_of (WL ++ map (fun i => eqv (eq_ty (pre_ sS (thi i))) (pf (pre_ sS (thi i))) (pf (path (Pi_ i) [a2i i; wi i; thi i; nn]))) [0;1]).
Definition eq2_ (a b : eq_ (K := name)) := eqv (eq_ty a) (pf a) (pf b).
Definition mid_ := path (wi 0) [pre_ om bb; turn (wi 1)].
Lemma WL_ok : ok_ctx name T WLc. Proof. apply closed_sound. vmc. Qed.
Lemma D5_ok : ok_ctx name T D5. Proof. apply closed_sound. vmc. Qed.
Lemma L5_ok i : i < 2 -> ok_tm name T WLc (L5 i) (eq2_ (pre_ sS (thi i)) (path (Pi_ i) [a2i i; wi i; thi i; nn])).
Proof. intros lt. destruct i as [|[|i]]; [apply ctm_sound; vmc|apply ctm_sound; vmc|lia]. Qed.
Lemma L6_ok : ok_tm name T WLc L6 (eq2_ (pre_ om zb') mid_). Proof. apply ctm_sound. vmc. Qed.
Lemma LL_ok : ok_tm name T D5 (LL (v 12) (v 13)) (eq2_ (pre_ om zb) mid_). Proof. apply ctm_sound. vmc. Qed.
Definition D7 := extend (extend WLc (eq2_ (pre_ om zb) mid_)) (eq2_ (pre_ om zb') mid_).
Lemma D7_ok : ok_ctx name T D7. Proof. apply closed_sound. vmc. Qed.
Definition faithW := faith un zb zb' (ctr (v 12) (csy (pre_ om zb') mid_ (v 13)) (pre_ om zb) mid_ (pre_ om zb')).
Lemma faith_ok : ok_tm name T D7 faithW (eq2_ zb zb'). Proof. apply ctm_sound. vmc. Qed.
Lemma bb_ok : ok_tm name T WLc (pf bb) (eqv (hom ZO (v 1)) (v 2) (v 3)). Proof. apply ctm_sound. vmc. Qed.
Lemma MT_ok : ok_ctx name T MT. Proof. apply closed_sound. vmc. Qed.
Lemma cvT_ok : ok_tm name T MT cvT (eq2_ (pre_ sS th6) (atR mh th6 us3 kt6)). Proof. apply ctm_sound. vmc. Qed.
(* 4. At the two morphisms *)
Definition MTa := Row 0 6 ++ [thT; sub_ ATZ MorArgs].
Definition cvM := sub_ cvT MTa. Definition cvMt := subst_ty (eq2_ (pre_ sS th6) (atR mh th6 us3 kt6)) (list_sub MTa).
Lemma MTa_ok : ok_sub name T MZ (list_sub MTa) MT.
Proof.
  apply (args_known MZ MT [6; 7]); [vmc|]. split; [|split; [|exact tt]].
  - refine (ok_as _ _ _ _ mor_fused _). vmc.
  - refine (ok_as _ _ _ _ mor_suc _). vmc.
Qed.
Lemma cvM_ok : ok_tm name T MZ cvM cvMt. Proof. exact (Kernel.kernel_subst _ _ _ MZ _ _ _ MT_ok MTa_ok cvT_ok). Qed.
(* O, X, h, h′, u, u′, a : z ; h ≡ z ; h′ *)
Definition zh i := comp (v 0) ZO (nt ys 1) (v 1) (v (2 + i)).
Definition QZ : Ctx name := ctx_of [star; star; hom ZO (v 1); hom ZO (v 1); eq_ty (mui 0); eq_ty (mui 1); eqv (ob 0 1) (zh 0) (zh 1)].
Lemma QZ_ok : ok_ctx name T QZ. Proof. apply closed_sound. vmc. Qed.
Definition Ai i := [v 0; v 1; v (2 + i); zh 1; if Nat.eqb i 0 then v 6 else pf (rfl (v 0) (v 1) (zh 1)); v (4 + i)].
Lemma Ai_ok i : i < 2 -> ok_sub name T QZ (list_sub (Ai i)) MZ.
Proof. intros lt. destruct i as [|[|i]]; [| |lia]; (apply (args_sound QZ MZ []); [vmc|discriminate]). Qed.
Definition Wa := Row 0 6 ++ [sub_ (tm tm0) (Ai 0); sub_ (pf kt6) (Ai 0); sub_ thT (Ai 0); sub_ thT (Ai 1); sub_ cvM (Ai 0); sub_ cvM (Ai 1)].
Lemma Wa_ok : ok_sub name T QZ (list_sub Wa) WLc.
Proof.
  assert (l0 : 0 < 2) by lia. assert (l1 : 1 < 2) by lia.
  apply (args_known QZ WLc [8; 9; 10; 11]); [vmc|]. repeat split.
  - refine (put _ _ _ _ _ _ MZ_ok (Ai_ok 0 l0) mor_fused _). vmc.
  - refine (put _ _ _ _ _ _ MZ_ok (Ai_ok 1 l1) mor_fused _). vmc.
  - refine (put _ _ _ _ _ _ MZ_ok (Ai_ok 0 l0) cvM_ok _). vmc.
  - refine (put _ _ _ _ _ _ MZ_ok (Ai_ok 1 l1) cvM_ok _). vmc.
Qed.
(* suc ◃ b ≡ u · b · u′⁻¹ over WL *)
Definition La := Row 0 12 ++ [L5 0; L5 1]. Definition LLw := sub_ (LL (v 12) (v 13)) La.
Lemma LLw_ok : ok_tm name T WLc LLw (eq2_ (pre_ om zb) mid_).
Proof.
  refine (put _ _ _ _ _ _ D5_ok _ LL_ok _); [|vmc]. apply (args_known WLc D5 [12; 13]); [vmc|]. repeat split.
  - refine (ok_as _ _ _ _ (L5_ok 0 ltac:(lia)) _). vmc.
  - refine (ok_as _ _ _ _ (L5_ok 1 ltac:(lia)) _). vmc.
Qed.
Definition Fa := Row 0 12 ++ [LLw; L6]. Definition sucW := sub_ faithW Fa.
Lemma sucW_ok : ok_tm name T WLc sucW (eq2_ zb zb').
Proof.
  refine (put _ _ _ _ _ _ D7_ok _ faith_ok _); [|vmc]. apply (args_known WLc D7 [12; 13]); [vmc|]. repeat split.
  - refine (ok_as _ _ _ _ LLw_ok _). vmc.
  - refine (ok_as _ _ _ _ L6_ok _). vmc.
Qed.
Definition same_b := sub_ (pf bb) Wa.
Definition same_e := eqn ZO (v 1) (v 2) (v 3) same_b.
Theorem integers_same : ok_tm name T QZ same_b (eqv (hom ZO (v 1)) (v 2) (v 3)).
Proof. refine (put _ _ _ _ _ _ WL_ok Wa_ok bb_ok _). vmc. Qed.
Theorem integers_same_suc : ok_tm name T QZ (sub_ sucW Wa) (eq2_ (pre_ sS same_e) (path (mui 0) [same_e; turn (mui 1)])).
Proof. refine (put _ _ _ _ _ _ WL_ok Wa_ok sucW_ok _). vmc. Qed.
Print Assumptions integers_same. Print Assumptions integers_same_suc.
