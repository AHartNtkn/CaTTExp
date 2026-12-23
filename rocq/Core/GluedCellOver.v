(* The glued cell of a family over S = B ⊔_A C lies over the cell of S.

   Over the arity of the gluing rule at ≡, the glued object G has glue : up ; ι_B ≡ leg ; ι_C and π : G → S.
     [glued_cell_over]  glue ▹ π is the composite: ι_B ; π ≡ p_B ; in_l after up, the cell of S after the
                        map to A, and the same for C backwards
   Bty has the types of the parts of the rule that are used, over a context of 26 variables, so that they
   can be read at the arguments of the rule and at those of Core/LoopOverCover.v ([QGl], [OQl]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* The cell of a lift into a pushout in the table's usual form is the one of Core/PushMaps.v. k = 6: 0-4 A B C j k, 5 X, 6 f; 7 X′, 8 f′, 9 h, 10 h_f *)
Definition E7 := Brep.take 7 SH. Definition A6 := match lookup SH 6 with Some A => A | None => star end.
Definition Nc7 := ncx n_st n_cell Kernel.bare_same Kernel.multimap 5 SH 7.
Definition us6 (src tgt : Sub name) (hm hc : nat -> Tm name) := usual_cell n_st n_cell Kernel.bare_same Kernel.multimap 5 SH 6 A6 src tgt hm hc.
Definition US := us6 (list_sub (Row 0 7)) (list_sub (Row 0 5 ++ [v 7; v 8])) (fun _ => v 9) (fun _ => v 10).
Definition UR : eq_ (K := name) := usr (Row 0 5) [v 5; v 6] [v 7; v 8] [v 9; v 10] 0.
Definition CU := eqv (eq_ty UR) US (pf UR).
Definition on7 := ones 5 SH 7. 
Definition US1 := sub_ US (Row 0 7 ++ [v 5; v 6] ++ on7). Definition UR1 := sub_ (pf UR) (Row 0 7 ++ [v 5; v 6] ++ on7).
Definition o6 := eqv (ob 1 5) (comp (v 1) (v 5) (v 6) (v 5) (unit_ star (v 5))) (v 6).
Definition argn (t : Tm name) i := match t with former _ _ s | coh _ _ s => sub_lookup s i | _ => t end.
Definition F1u := argn US1 5. Definition bu := argn US1 6. Definition w1u := argn F1u (match F1u with former _ _ s => pred (sub_len s) | _ => 0 end).
Definition ix7 := match F1u with former _ ix _ => ix | _ => d_nil end.
Definition kFu := kn_beta 5 ix7 (Row 0 7 ++ [w1u]).
Definition p1u := argn US1 3.
Definition sw := argn w1u 6.
Definition swg := match sw with former h d _ => former h d (list_sub [v 0; v 1; v 2]) | t => t end.
Definition oo2 := comp (v 0) (v 1) (v 2) (v 1) (unit_ star (v 1)).
Definition U1D : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) oo2; eqv (eqv (ob 0 1) (v 3) oo2) (v 5) (trans_eq n_cell (v 0) (v 1) (v 3) (v 2) oo2 (v 4) swg)].
Definition u1c : Tm name := under U1D (eqv (ob 0 1) oo2 (v 2)) (back_eq n_cell (v 0) (v 1) oo2 (v 3) (v 2) (v 5) (v 4)) (pf (one_r (mpv 0 1 2))) [v 1; v 5; v 6; p1u; bu; F1u; kFu].
Definition o6e t := eqn (v 1) (v 5) (comp (v 1) (v 5) (v 6) (v 5) (unit_ star (v 5))) (v 6) t.
Definition ubase := ctr u1c (csy (o6e UR1) (one_r (mpv 1 5 6)) (uf1 6)) (o6e US1) (one_r (mpv 1 5 6)) (o6e UR1).
Definition uall := former (n_st (mk_st s_nat true 5 0)) (d_ctx E7 [] (d_ty CU d_nil)) (list_sub (Row 0 11 ++ [ubase])).
(* The glued cell of a family over S = B ⊔_A C lies over the cell of S. Over the arity of the rule at ≡ *)
Definition gg := G t_eqv.
Definition Gc := g_ctx gg.
Definition oS := g_base gg. Definition oE := g_total gg. Definition opi := mp oE oS (g_map gg).
Definition oU := pull n_st (v 5) (v 1) (v 6) (v 0) (v 3).
Definition oup := mp oU (v 5) (p_up n_st (v 5) (v 1) (v 6) (v 0) (v 3)). Definition odn := mp oU (v 0) (p_down n_st (v 5) (v 1) (v 6) (v 0) (v 3)).
Definition oleg := mp oU (v 13) (Desc.leg n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 13) (v 14) (v 21)).
Definition oiB := mp (v 1) oS (in_l n_st (v 0) (v 1) (v 2) (v 3) (v 4)). Definition oiC := mp (v 2) oS (in_r n_st (v 0) (v 1) (v 2) (v 3) (v 4)).
Definition opB := mpv 5 1 6. Definition opC := mpv 13 2 14. Definition oj := mpv 0 1 3. Definition okk := mpv 0 2 4.
Definition ochi : eq_ (K := name) := eqn (v 0) oS (tm (cmp oj oiB)) (tm (cmp okk oiC)) (glue n_st (v 0) (v 1) (v 2) (v 3) (v 4)).
Definition oTC := total_cell n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 13) (v 14) (v 21) (v 22).
Definition oLO := leg_over n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 13) (v 14) (v 21) (v 22).
Definition oth0 : eq_ (K := name) := eqn oU (v 1) (tm (cmp oup opB)) (tm (cmp odn oj)) (p_cell n_st (v 5) (v 1) (v 6) (v 0) (v 3)).
Definition oth1 : eq_ (K := name) := eqn oU (v 2) (tm (cmp oleg opC)) (tm (cmp odn okk)) oLO.
Definition ops := [oU; v 5; v 13; tm oup; tm oleg]. Definition osg := [oS; tm (cmp opB oiB); tm (cmp opC oiC); oTC].
Definition oTCe : eq_ (K := name) := eqn oU oS (tm (cmp oup (cmp opB oiB))) (tm (cmp oleg (cmp opC oiC))) oTC.
Definition olk i : eq_ (K := name) := lkS ops osg i.
Definition oni : eq_ (K := name) := nicef ops (upsS ops) osg (lcS ops osg) olk.
Definition btG' : Tm name := last_arg (pc_map (g_left gg)).
Definition bt_uf := sub_ uall ([oU; v 5; v 13; tm oup; tm oleg] ++ [oE; nt (upsS ops) 1; oS; tm (cmp opB oiB); g_map gg; nt (lcS ops osg) 1]).
Definition obB : eq_ (K := name) := let u := olk 0 in eqn (from u) (to u) (lhs u) (rhs u) btG'.
Definition obC : eq_ (K := name) := olk 1.
Definition ogl : eq_ (K := name) := PushMaps.ce ops (upsS ops).
Definition oA0 : eq_ (K := name) := sidf ops (upsS ops) osg (lcS ops osg) olk 0. Definition oA1 : eq_ (K := name) := sidf ops (upsS ops) osg (lcS ops osg) olk 1.
Definition ogp : eq_ (K := name) := post_ ogl opi.
Definition oIB := mp (v 5) oE (nt (upsS ops) 1). Definition oIC := mp (v 13) oE (nt (upsS ops) 2).
Definition ofB := cmp opB oiB. Definition ofC := cmp opC oiC.
(* the seven steps *)
Definition e1_ : eq_ (K := name) := assoc oup opB oiB. Definition e2_ : eq_ (K := name) := post_ oth0 oiB. Definition e3_ : eq_ (K := name) := assoc odn oj oiB. Definition e4_ : eq_ (K := name) := pre_ odn ochi.
Definition e5_ : eq_ (K := name) := assoc odn okk oiC. Definition e6_ : eq_ (K := name) := post_ oth1 oiC. Definition e7_ : eq_ (K := name) := assoc oleg opC oiC.
Definition kC := n_cell.
Definition as3 (f g h : map_ (K := name)) := assoc3 kC (dom f) (cod_ f) (tm f) (cod_ g) (tm g) (cod_ h) (tm h).
Definition cc (f g h : map_ (K := name)) := (tm (cmp (cmp f g) h), tm (cmp f (cmp g h))).
Definition q1_ := back2 kC oU oS (lhs e1_) (rhs e1_) (as3 oup opB oiB).
Definition q2_ := after kC oU (v 1) (tm (cmp oup opB)) (tm (cmp odn oj)) (pf oth0) oS (tm oiB).
Definition q3_ := as3 odn oj oiB.
Definition q4_ := before kC oU (v 0) (tm odn) oS (tm (cmp oj oiB)) (tm (cmp okk oiC)) (pf ochi).
Definition q5_ := back2 kC oU oS (lhs e5_) (rhs e5_) (as3 odn okk oiC).
Definition q6_ := after kC oU (v 2) (tm (cmp odn okk)) (tm (cmp oleg opC)) (back2 kC oU (v 2) (tm (cmp oleg opC)) (tm (cmp odn okk)) (pf oth1)) oS (tm oiC).
Definition q7_ := as3 oleg opC oiC.
Definition chn (f0 f1 f2 f3 f4 f5 f6 f7 q1 q2 q3 q4 q5 q6 q7 : Tm name) a b := chain kC a b f0 f1 q1 [(f2, q2); (f3, q3); (f4, q4); (f5, q5); (f6, q6); (f7, q7)].
Definition Q4 : list (Ty name) := [star; star; star; star; ob 0 1; ob 1 2; ob 2 3].
Definition q4a (f g h : map_ (K := name)) := [dom f; cod_ f; cod_ g; cod_ h; tm f; tm g; tm h].
Definition g4 : eq_ (K := name) := assoc (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 6).
Definition t_as (f g h : map_ (K := name)) : Tm name := under Q4 (eq_ty g4) (as3 (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 6)) (pf g4) (q4a f g h).
Definition t_bas (f g h : map_ (K := name)) : Tm name := under Q4 (eq_ty (turn g4)) (back2 kC (v 0) (v 3) (lhs g4) (rhs g4) (as3 (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 6))) (pf (turn g4)) (q4a f g h).
Definition Q5 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); star; ob 1 5].
Definition q5e : eq_ (K := name) := eqn (v 0) (v 1) (v 2) (v 3) (v 4).
Definition t_af (e : eq_ (K := name)) (h : map_ (K := name)) : Tm name := under Q5 (eq_ty (post_ q5e (mpv 1 5 6))) (after kC (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (pf (post_ q5e (mpv 1 5 6))) [from e; to e; lhs e; rhs e; pf e; cod_ h; tm h].
Definition t_baf (e : eq_ (K := name)) (h : map_ (K := name)) : Tm name := under Q5 (eq_ty (turn (post_ q5e (mpv 1 5 6)))) (after kC (v 0) (v 1) (v 3) (v 2) (back2 kC (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (pf (turn (post_ q5e (mpv 1 5 6)))) [from e; to e; lhs e; rhs e; pf e; cod_ h; tm h].
Definition Q6 : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)].
Definition q6e : eq_ (K := name) := pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6)).
Definition t_be (h : map_ (K := name)) (e : eq_ (K := name)) : Tm name := under Q6 (eq_ty q6e) (before kC (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)) (pf q6e) [dom h; from e; to e; tm h; lhs e; rhs e; pf e].
Definition eqx (e : eq_ (K := name)) t : eq_ (K := name) := eqn (from e) (to e) (lhs e) (rhs e) t.
Definition tcv : Tm name := calc [(0, false, e1_); (1, true, e2_); (2, true, e3_); (3, true, e4_); (4, false, e5_); (5, false, e6_); (6, true, e7_)]
  [(0, 1, eqx (turn e1_) q1_, (fun g s => turn (g 0)), t_bas oup opB oiB); (1, 2, eqx e2_ q2_, (fun g s => g 1), t_af oth0 oiB); (2, 3, eqx e3_ q3_, (fun g s => g 2), t_as odn oj oiB); (3, 4, eqx e4_ q4_, (fun g s => g 3), t_be odn ochi);
   (4, 5, eqx (turn e5_) q5_, (fun g s => turn (g 4)), t_bas odn okk oiC); (5, 6, eqx (turn e6_) q6_, (fun g s => turn (g 5)), t_baf oth1 oiC); (6, 7, eqx e7_ q7_, (fun g s => g 6), t_as oleg opC oiC)]
  (fun g s => eqn (v 0) (v 1) (lhs (s 0)) (rhs (s 6)) (chn (lhs (s 0)) (rhs (s 0)) (rhs (s 1)) (rhs (s 2)) (rhs (s 3)) (rhs (s 4)) (rhs (s 5)) (rhs (s 6)) (pf (s 0)) (pf (s 1)) (pf (s 2)) (pf (s 3)) (pf (s 4)) (pf (s 5)) (pf (s 6)) (v 0) (v 1)))
  (fun g s => path (turn (g 0)) [g 1; g 2; g 3; turn (g 4); turn (g 5); g 6]).
Definition TCn : eq_ (K := name) := path (turn e1_) [e2_; e3_; e4_; turn e5_; turn e6_; e7_].
(* the glued cell over S *)
Definition ov1 : Tm name := calc [(0, true, oA0); (0, true, ogp); (2, true, oA1)]
  [(1, 3, oni, (fun g s => path (turn (g 0)) [g 1; g 2]), cvp ogp oA0 oA1); (1, 3, oTCe, (fun g s => s 0), csy oni oTCe (lkcS ops osg)); (1, 3, TCn, (fun g s => s 1), csy oTCe TCn tcv)]
  (fun g s => g 1) (fun g s => path (g 0) [s 2; turn (g 2)]).
Definition olB : eq_ (K := name) := eqn (v 5) oS (tm (cmp (mp (v 5) oE (nt (upsS ops) 1)) opi)) (tm (cmp opB oiB)) btG.
Definition ooa0 : eq_ (K := name) := path (assoc oup (mp (v 5) oE (nt (upsS ops) 1)) opi) [pre_ oup olB].
Definition olCc : eq_ (K := name) := eqn (v 13) oS (tm (cmp (mp (v 13) oE (nt (upsS ops) 2)) opi)) (tm (cmp opC oiC)) (pf (olk 1)).
Definition ooa1 : eq_ (K := name) := path (assoc oleg (mp (v 13) oE (nt (upsS ops) 2)) opi) [pre_ oleg olCc].
Definition ov2 : Tm name := calc [(0, true, assoc oup (mp (v 5) oE (nt (upsS ops) 1)) opi); (1, true, pre_ oup olB); (2, true, TCn); (3, false, oA1)]
  [(1, 2, pre_ oup (olk 0), (fun g s => g 1), pr2 oup (olk 0) olB (csy olB (olk 0) bt_uf)); (0, 4, ogp, (fun g s => path (path (g 0) [s 0]) [g 2; turn (g 3)]), ov1)]
  (fun g s => s 1) (fun g s => path (path (g 0) [g 1]) [g 2; turn (g 3)]).
Definition G2 : eq_ (K := name) := path ooa0 [TCn; turn ooa1].
(* the parts of the gluing rule, and their types over the variables 0 EB, 1 EC, 2 B, 3 C, 4 U, 5 up, 6 leg, 7 E, 8 ι_B, 9 ι_C, 10 glue, 11 A, 12 S, 13 j, 14 k, 15 dn, 16 dB, 17 dC, 18 b, 19 b′, 20 π, 21 22 θ, 23 χ, 24 25 the cells of π *)
Definition bup := mpv 4 0 5. Definition blg := mpv 4 1 6. Definition biB := mpv 0 7 8. Definition biC := mpv 1 7 9. Definition bj := mpv 11 2 13. Definition bk := mpv 11 3 14. Definition bdn := mpv 4 11 15.
Definition bdB := mpv 0 2 16. Definition bdC := mpv 1 3 17. Definition bb := mpv 2 12 18. Definition bb' := mpv 3 12 19. Definition bpi := mpv 7 12 20.
Definition bgl : eq_ (K := name) := eqn (v 4) (v 7) (tm (cmp bup biB)) (tm (cmp blg biC)) (v 10).
Definition bth : eq_ (K := name) := eqn (v 4) (v 2) (tm (cmp bup bdB)) (tm (cmp bdn bj)) (v 21). Definition bth' : eq_ (K := name) := eqn (v 4) (v 3) (tm (cmp blg bdC)) (tm (cmp bdn bk)) (v 22).
Definition bchi : eq_ (K := name) := eqn (v 11) (v 12) (tm (cmp bj bb)) (tm (cmp bk bb')) (v 23).
Definition bbB : eq_ (K := name) := eqn (v 0) (v 12) (tm (cmp biB bpi)) (tm (cmp bdB bb)) (v 24). Definition bbC : eq_ (K := name) := eqn (v 1) (v 12) (tm (cmp biC bpi)) (tm (cmp bdC bb')) (v 25).
Definition bTC := path (turn (assoc bup bdB bb)) [post_ bth bb; assoc bdn bj bb; pre_ bdn bchi; turn (assoc bdn bk bb'); turn (post_ bth' bb'); assoc blg bdC bb'].
Definition bH2 := eqt (post_ bgl bpi) (path (path (assoc bup biB bpi) [pre_ bup bbB]) [bTC; turn (path (assoc blg biC bpi) [pre_ blg bbC])]).
Definition Bty : list (Ty name) := [ob 4 0; ob 4 1; ob 0 7; ob 1 7; eq_ty bgl; ob 4 11; ob 0 2; ob 1 3; ob 2 12; ob 3 12; ob 7 12; eq_ty bth; eq_ty bth'; eq_ty bchi; eq_ty bbB; eq_ty bbC; bH2].
Definition QGl := [v 5; v 13; v 1; v 2; oU; tm oup; tm oleg; oE; nt (upsS ops) 1; nt (upsS ops) 2; pf ogl; v 0; oS; v 3; v 4; tm odn; v 6; v 14; tm oiB; tm oiC; g_map gg; pf oth0; pf oth1; pf ochi; btG; pf olCc].
Definition OQl := [v 0; v 0; top_; top_; v 2; v 3; v 4; v 15; v 16; v 17; v 18; v 26; v 27; v 28; v 28; v 31; v 32; v 33; v 34; v 35; v 36; v 39; v 40; v 41; v 42; v 43].
Theorem glued_cell_over : ok_ctx name T Gc * ok_tm name T Gc ov2 (subst_ty bH2 (list_sub QGl)).
Proof. split; [exact (fst (fst (fst (gluing_ok t_eqv))))|apply ctm_sound; vmc]. Qed.
Print Assumptions glued_cell_over.
