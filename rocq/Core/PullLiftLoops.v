(* Composition with a loop, on lifts into a pullback.

     [PFs]            h ; [e′, x′, c′] ≡ [e, x, c] from e ≡ h ; e′ and x ≡ h ; x′ over the cells c, c′
     [Lam], [yfuse]   for L : i ≡ i′ the map i*E → i′*E, and [e, x, c] followed by it is [e, x, c·(x ◃ L)]
     [suc_then_lift]  over the context LK: for g = [ι ; t, d, c] and s with u : s ; ι ≡ ι, if the cell
                      ι ; π ≡ d ; β changes by a loop L : β ≡ β along s, then s ; g ≡ g ; (compose with L)
   The hypothesis of the last (entry 15 of LK) is proved for the universal cover in Core/LoopOverCover.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* h ; [e′, x′, c′] ≡ [e, x, c] from e ≡ h ; e′, x ≡ h ; x′ and c in solved form. Entries: 0-4 E S p X i; 5-8 W e x c; 9-12 W′ e′ x′ c′; 13 h; 14 15 the two cells; 16 the solved form *)
Definition Fh := mpv 5 9 13. Definition Fp := mpv 0 1 2. Definition Fi := mpv 3 1 4. Definition Fe' := mpv 9 0 10. Definition Fx' := mpv 9 3 11.
Definition Fc : eq_ (K := name) := eqn (v 5) (v 1) (comp (v 5) (v 0) (v 6) (v 1) (v 2)) (comp (v 5) (v 3) (v 7) (v 1) (v 4)) (v 8).
Definition Fc' : eq_ (K := name) := eqn (v 9) (v 1) (tm (cmp Fe' Fp)) (tm (cmp Fx' Fi)) (v 12).
Definition Fsol : eq_ (K := name) := path (post_ UE Fp) [assoc Fh Fe' Fp; pre_ Fh Fc'; turn (assoc Fh Fx' Fi); turn (post_ UX Fi)].
Definition Ms : list (Ty name) := Mg1 ++ [eqv (eq_ty Fc) (pf Fc) (pf Fsol)].
Definition FA : eq_ (K := name) := side (v 0) (v 1) (v 2) Fh UE Fe'. Definition FB : eq_ (K := name) := side (v 3) (v 1) (v 4) Fh UX Fx'.
Definition Fni : eq_ (K := name) := eqn (v 5) (v 1) (rhs FA) (rhs FB) (nice (Row 0 5) (Row 5 4) FA FB).
Definition sdq (e h e' p u : Tm name) (o : list (Tm name)) := (* side ≡ (u ▹ p) · assoc, [W; W'; E; S; h; e'; p; e; u] *)
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 0 2; eqv (ob 0 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5))] (eqv (ob 0 3) (comp (v 0) (v 2) (v 7) (v 3) (v 6)) (comp (v 0) (v 1) (v 4) (v 3) (comp (v 1) (v 2) (v 5) (v 3) (v 6))))
   (pf (side (v 2) (v 3) (v 6) (mpv 0 1 4) (eqn (v 0) (v 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 8)) (mpv 1 2 5)))
   (pf (path (post_ (eqn (v 0) (v 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 8)) (mpv 2 3 6)) [assoc (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 6)])) (o ++ [h; e'; p; e; u]).
Definition buw : Tm name := under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)] (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 5))) (BU (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)) (pf (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6)))) [v 5; v 9; v 1; v 13; lhs Fc'; rhs Fc'; v 12].
Definition Fev := calc [(0, true, post_ UE Fp); (1, true, assoc Fh Fe' Fp); (2, true, pre_ Fh Fc'); (3, false, assoc Fh Fx' Fi); (4, false, post_ UX Fi)]
  [(0, 2, FA, (fun g s => path (g 0) [g 1]), sdq (v 6) (v 13) (v 10) (v 2) (v 14) [v 5; v 9; v 0; v 1]); (5, 3, FB, (fun g s => path (g 4) [g 3]), sdq (v 7) (v 13) (v 11) (v 4) (v 15) [v 5; v 9; v 3; v 1]);
   (0, 5, Fc, (fun g s => path (g 0) [g 1; g 2; turn (g 3); turn (g 4)]), v 16); (2, 3, buq Fh Fc', (fun g s => g 2), buw)]
  (fun g s => path (turn (s 0)) [s 2; s 1]) (fun g s => s 3).
Definition FKK := ctr (cvp Fc FA FB) Fev Fni (path (turn FA) [Fc; FB]) (buq Fh Fc').
Definition PFs := sub_ (pf PF_) (Row 0 16 ++ [FKK]).
(* Composition with L : i ≡ i′ as a map i*E → i′*E, after a lift. 0-4 E S p X i; 5-8 W e x c; 9 i′; 10 L *)
Definition LY : list (Ty name) := Mg0 ++ [ob 3 1; eqv (ob 3 1) (v 4) (v 9)].
Definition ypF := [v 0; v 1; v 2; v 3; v 9]. Definition yPs := Row 0 5. Definition ysg := Row 5 4.
Definition Yo := Uo 5 PS yPs. Definition yup := mp Yo (v 0) (gn 5 PS yPs 6). Definition ydn := mp Yo (v 3) (gn 5 PS yPs 7). Definition ycl : eq_ (K := name) := eqn Yo (v 1) (tm (cmp yup Fp)) (tm (cmp ydn Fi)) (gn 5 PS yPs 8).
Definition Fi' := mpv 3 1 9. Definition yL : eq_ (K := name) := eqn (v 3) (v 1) (v 4) (v 9) (v 10). Definition Fe := mpv 5 0 6. Definition Fx := mpv 5 3 7.
Definition ycM : eq_ (K := name) := path ycl [pre_ ydn yL]. Definition yta := [Yo; tm yup; tm ydn; pf ycM].
Definition yh := mp (v 5) Yo (lft 5 PS yPs ysg).
Definition ycs : eq_ (K := name) := path Fc [pre_ Fx yL].
Definition yU6 : eq_ (K := name) := lk 5 PS yPs ysg 6 (v 0). Definition yU7 : eq_ (K := name) := lk 5 PS yPs ysg 7 (v 3).
Definition yt0 := [Yo; tm yup; tm ydn; pf ycl].
Definition ya : eq_ (K := name) := se yPs ysg yt0 (tm yh) yU6. Definition yb : eq_ (K := name) := sx yPs ysg yt0 (tm yh) yU7.
Definition yAG := lift_agree yPs ysg.
(* [W; W'; E; S; h; e'; p; e; u]: u ▹ p ≡ side · assoc⁻¹ *)
Definition sdr (e h e' p u : Tm name) (o : list (Tm name)) : Tm name :=
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 0 2; eqv (ob 0 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5))] (eqv (ob 0 3) (comp (v 0) (v 2) (v 7) (v 3) (v 6)) (comp (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 3) (v 6)))
   (pf (post_ (eqn (v 0) (v 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 8)) (mpv 2 3 6)))
   (pf (path (side (v 2) (v 3) (v 6) (mpv 0 1 4) (eqn (v 0) (v 2) (v 7) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 8)) (mpv 1 2 5)) [turn (assoc (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 6))])) (o ++ [h; e'; p; e; u]).
(* [W; P; X; S; h; d; i; i'; L; x; u]: h ◃ (d ◃ L) through x *)
Definition lpD : list (Ty name) := [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eqv (ob 2 3) (v 6) (v 7); ob 0 2; eqv (ob 0 2) (v 9) (comp (v 0) (v 1) (v 4) (v 2) (v 5))].
Definition lpu : eq_ (K := name) := eqn (v 0) (v 2) (v 9) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 10). Definition lpL : eq_ (K := name) := eqn (v 2) (v 3) (v 6) (v 7) (v 8).
Definition lp1 : eq_ (K := name) := pre_ (mpv 0 1 4) (pre_ (mpv 1 2 5) lpL).
Definition lp2 : eq_ (K := name) := path (turn (side (v 2) (v 3) (v 6) (mpv 0 1 4) lpu (mpv 1 2 5))) [pre_ (mpv 0 2 9) lpL; post_ lpu (mpv 2 3 7); assoc (mpv 0 1 4) (mpv 1 2 5) (mpv 2 3 7)].
Definition lpt : Tm name := under lpD (eq_ty lp1) (pf lp1) (pf lp2) [v 5; Yo; v 3; v 1; tm yh; tm ydn; v 4; v 9; v 10; v 7; pf yU7].
Definition two_p (h : map_ (K := name)) (e1 e2 : eq_ (K := name)) : Tm name := under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); ob 1 2; eqv (ob 1 2) (v 5) (v 7)]
   (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 7))) (pf (pre_ (mpv 0 1 3) (path (eqn (v 1) (v 2) (v 4) (v 5) (v 6)) [eqn (v 1) (v 2) (v 5) (v 7) (v 8)])))
   (pf (path (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))) [pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 5) (v 7) (v 8))])) [dom h; cod_ h; to e1; tm h; lhs e1; rhs e1; pf e1; rhs e2; pf e2].
Definition ybu : Tm name := under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)] (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 5))) (pf (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6)))) (BU (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)) [v 5; Yo; v 1; tm yh; lhs ycl; rhs ycl; pf ycl].
Definition ypre : eq_ (K := name) := pre_ yh ycM.
Definition yevR : eq_ (K := name) := path (post_ yU6 Fp) [assoc yh yup Fp; ypre; turn (assoc yh ydn Fi'); turn (post_ yU7 Fi')].
Definition yev : Tm name := calc [(0, true, Fc); (1, true, yb); (2, false, buq yh ycl); (3, false, assoc yh yup Fp); (1, true, pre_ Fx yL); (5, true, post_ yU7 Fi'); (6, true, assoc yh ydn Fi')]
  [(0, 3, ya, (fun g s => path (g 0) [g 1; turn (g 2)]), yAG); (0, 4, post_ yU6 Fp, (fun g s => path (s 0) [turn (g 3)]), sdr (v 6) (tm yh) (tm yup) (v 2) (pf yU6) [v 5; Yo; v 0; v 1]);
   (2, 7, pre_ yh (pre_ ydn yL), (fun g s => path (turn (g 1)) [g 4; g 5; g 6]), lpt); (3, 2, pre_ yh ycl, (fun g s => g 2), ybu); (3, 7, ypre, (fun g s => path (s 3) [s 2]), two_p yh ycl (pre_ ydn yL))]
  (fun g s => path (g 0) [g 4]) (fun g s => path (s 1) [g 3; s 4; turn (g 6); turn (g 5)]).
Definition yfa := ypF ++ [v 5; v 6; v 7; pf ycs] ++ yta ++ [tm yh; pf yU6; pf yU7; yev].
Definition yfuse := sub_ PFs yfa.
Definition Lam := lft 5 PS ypF yta. Definition ysig := lft 5 PS ypF [v 5; v 6; v 7; pf ycs].
(* s ; g ≡ g ; Λ for g = [ι ; t, d, c] with c from κ : t ; β ≡ π and bt : ι ; π ≡ d ; β.
   0 Z, 1 E, 2 T, 3 S, 4 s : Z → Z, 5 ι : Z → E, 6 t : E → T, 7 β : T → S, 8 π : E → S, 9 κ, 10 d : Z → T, 11 bt, 12 u : s ; ι ≡ ι, 13 L : β ≡ β, 14 ux : d ≡ s ; d, 15 the value of bt after s *)
Definition ks := mpv 0 0 4. Definition ki := mpv 0 1 5. Definition kt := mpv 1 2 6. Definition kb := mpv 2 3 7. Definition kp := mpv 1 3 8. Definition kd := mpv 0 2 10.
Definition kk : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp kt kb)) (v 8) (v 9). Definition kbt : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp ki kp)) (tm (cmp kd kb)) (v 11).
Definition ku_ : eq_ (K := name) := eqn (v 0) (v 1) (tm (cmp ks ki)) (v 5) (v 12). Definition kL : eq_ (K := name) := eqn (v 2) (v 3) (v 7) (v 7) (v 13). Definition kux : eq_ (K := name) := eqn (v 0) (v 2) (v 10) (tm (cmp ks kd)) (v 14).
Definition kc : eq_ (K := name) := path (assoc ki kt kb) [pre_ ki kk; kbt].
Definition kue : eq_ (K := name) := path (turn (post_ ku_ kt)) [assoc ks ki kt].
Definition ksb : eq_ (K := name) := pre_ ks kbt.
Definition kKP : eq_ (K := name) := path (turn (assoc ks ki kp)) [post_ ku_ kp; kbt; pre_ kd kL; post_ kux kb; assoc ks kd kb].
Definition LK : list (Ty name) := [star; star; star; star; ob 0 0; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eq_ty kk; ob 0 2; eq_ty kbt; eq_ty ku_; eq_ty kL; eq_ty kux; eqv (eq_ty ksb) (pf ksb) (pf kKP)].
Definition kD : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eqv (ob 2 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9); ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 11)].
Definition kn1 : eq_ (K := name) := let s := mpv 0 1 5 in let i := mpv 1 2 6 in let t := mpv 2 3 7 in let b := mpv 3 4 8 in let u := eqn (v 0) (v 2) (tm (cmp s i)) (v 11) (v 12) in post_ (path (turn (post_ u t)) [assoc s i t]) b.
Definition kn2 : eq_ (K := name) := let s := mpv 0 1 5 in let i := mpv 1 2 6 in let i' := mpv 0 2 11 in let t := mpv 2 3 7 in let b := mpv 3 4 8 in let p := mpv 2 4 9 in let u := eqn (v 0) (v 2) (tm (cmp s i)) (v 11) (v 12) in let k := eqn (v 2) (v 4) (tm (cmp t b)) (v 9) (v 10) in
  path (assoc i' t b) [pre_ i' k; turn (post_ u p); assoc s i p; turn (pre_ s (pre_ i k)); turn (pre_ s (assoc i t b)); turn (assoc s (cmp i t) b)].
Definition kn : Tm name := under kD (eq_ty kn1) (pf kn1) (pf kn2) [v 0; v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8; v 9; v 5; v 12].
Definition three_p (h : map_ (K := name)) (e1 e2 e3 : eq_ (K := name)) : Tm name :=
  under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); ob 1 2; eqv (ob 1 2) (v 5) (v 7); ob 1 2; eqv (ob 1 2) (v 7) (v 9)] (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 9)))
   (pf (pre_ (mpv 0 1 3) (path (eqn (v 1) (v 2) (v 4) (v 5) (v 6)) [eqn (v 1) (v 2) (v 5) (v 7) (v 8); eqn (v 1) (v 2) (v 7) (v 9) (v 10)])))
   (pf (path (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))) [pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 5) (v 7) (v 8)); pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 7) (v 9) (v 10))]))
   [dom h; cod_ h; to e1; tm h; lhs e1; rhs e1; pf e1; rhs e2; pf e2; rhs e3; pf e3].
Definition kLHS : eq_ (K := name) := path kc [pre_ kd kL].
Definition kRHS : eq_ (K := name) := path (post_ kue kb) [assoc ks (cmp ki kt) kb; pre_ ks kc; turn (assoc ks kd kb); turn (post_ kux kb)].
Definition kev : Tm name := calc [(0, true, assoc ki kt kb); (1, true, pre_ ki kk); (2, true, kbt); (3, true, pre_ kd kL); (4, true, post_ kux kb); (5, true, assoc ks kd kb); (2, false, post_ ku_ kp); (7, true, assoc ks ki kp);
   (8, false, pre_ ks (pre_ ki kk)); (9, false, pre_ ks (assoc ki kt kb)); (10, false, assoc ks (cmp ki kt) kb)]
  [(8, 6, ksb, (fun g s => path (turn (g 7)) [g 6; g 2; g 3; g 4; g 5]), v 15); (10, 6, pre_ ks kc, (fun g s => path (g 9) [g 8; s 0]), three_p ks (assoc ki kt kb) (pre_ ki kk) kbt);
   (0, 11, post_ kue kb, (fun g s => path (g 0) [g 1; turn (g 6); g 7; turn (g 8); turn (g 9); turn (g 10)]), kn); (0, 3, kc, (fun g s => path (g 0) [g 1; g 2]), rfl2 kc)]
  (fun g s => path (s 3) [g 3]) (fun g s => path (s 2) [g 10; s 1; turn (g 5); turn (g 4)]).
(* s ; g ≡ g ; Λ over LK *)
Definition gP_ := [v 2; v 3; v 7; v 2; v 7]. Definition gsig := [v 0; tm (cmp ki kt); v 10; pf kc].
Definition gG := lft 5 PS gP_ gsig. Definition gPO := plb (v 2) (v 3) (v 7) (v 2) (v 7).
Definition gYa := gP_ ++ gsig ++ [v 7; v 13]. Definition gLam := sub_ Lam gYa.
Definition gMa := gP_ ++ [v 0; tm (cmp ki kt); v 10; pf kLHS] ++ gsig ++ [v 4; pf kue; v 14; kev].
Definition gpf := sub_ PFs gMa. Definition gyf := sub_ yfuse gYa.
Definition gG' := lft 5 PS gP_ [v 0; tm (cmp ki kt); v 10; pf kLHS].
Definition gsuc : Tm name := pf (path (eqn (v 0) gPO (comp (v 0) (v 0) (v 4) gPO gG) gG' gpf) [turn (eqn (v 0) gPO (comp (v 0) gPO gG gPO gLam) gG' gyf)]).
Theorem suc_then_lift : ok_ctx name T (ctx_of LK) * ok_tm name T (ctx_of LK) gsuc (eqv (hom (v 0) gPO) (comp (v 0) (v 0) (v 4) gPO gG) (comp (v 0) gPO gG gPO gLam)).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Print Assumptions suc_then_lift.
