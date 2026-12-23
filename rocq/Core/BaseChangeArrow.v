(* The map of base change along equal maps from equal objects.

   For E, S, X, i : X → S, p : E → S, w : E ≡ F and q : |w|⁻¹ ; p ≡ p′, Core/CircleLoops.v has a cell
   i*(E, p) ≡ i*(F, p′), by induction on w and then on q. Here its arrow is computed.
     [base_change_arrow]  the arrow is the lift [up ; |w|, down, c·κ], with κ : |w| ; p′ ≡ p made from q
     [lift_then_map]      a lift [e, x, c] into E ×_S X followed by such a map, for any t : E → F and
                          κ : t ; p′ ≡ p, is the lift [e ; t, x, assoc · (e ◃ κ) · c] *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* 1. What the arrow of cong_p does. Over Pp and P = pl p with its maps up, down and cell *)
Definition P4 := pl (v 4).
Definition uP := p_up n_st (v 0) (v 1) (v 4) (v 2) (v 3). Definition dP := p_down n_st (v 0) (v 1) (v 4) (v 2) (v 3). Definition cP := p_cell n_st (v 0) (v 1) (v 4) (v 2) (v 3).
Definition LU := last_unit n_st n_cell Kernel.bare_same Kernel.multimap 5 PS [v 0; v 1; v 4; v 2; v 3].
Definition muP := mp P4 (v 0) uP. Definition mdP := mp P4 (v 2) dP. Definition mi := mpv 2 1 3. Definition mpp k := mpv 0 1 k.
Definition ecP := eqn P4 (v 1) (tm (cmp muP (mpp 4))) (tm (cmp mdP mi)) cP.
(* congruence of the lift in its cell: [E; S; X; i; p; W; e; x; c] *)
Definition Lc : Ctx name := ctx_of [star; star; star; ob 2 1; ob 0 1; star; ob 5 0; ob 5 2; eqv (ob 5 1) (comp (v 5) (v 0) (v 6) (v 1) (v 4)) (comp (v 5) (v 2) (v 7) (v 1) (v 3))].
Definition Lct := eqv (ob 5 1) (comp (v 5) (v 0) (v 6) (v 1) (v 4)) (comp (v 5) (v 2) (v 7) (v 1) (v 3)).
Definition lf c := pair_ n_st (v 0) (v 1) (v 4) (v 2) (v 3) (v 5) (v 6) (v 7) c.
Definition Ccg := eqv (hom (v 5) P4) (lf (v 8)) (lf (v 9)).
Definition cg s c' r := InductionEvery.J n_cell Lc Lct (v 8) Ccg s (subst_tm (refl_ n_cell (hom (v 5) P4) (lf (v 8))) s) c' r.
(* the explicit map *)
Definition ex p' q := pair_ n_st (v 0) (v 1) p' (v 2) (v 3) P4 uP dP (pf (path (turn (pre_ muP (eqn (v 0) (v 1) (v 4) p' q))) [ecP])).
Definition ids5 : Sub name := list_sub (Row 0 5).
Definition Cex := eqv (hom P4 (pl (v 5))) (arO P4 (pl (v 5)) (cong_p ids5 (v 5) (v 6))) (ex (v 5) (v 6)).
Definition rp := refl_ n_cell (ob 0 1) (v 4).
Definition cong_ar a b x y r := under [star; star; eqv star (v 0) (v 1); eqv star (v 0) (v 1); eqv (eqv star (v 0) (v 1)) (v 2) (v 3)] (ob 0 1) (arO (v 0) (v 1) (v 2)) (arO (v 0) (v 1) (v 3)) [a; b; x; y; r].
Definition Jc := InductionEvery.J_comp n_cell Pp (ob 0 1) (v 4) Cq ids5 (refl_ n_cell star P4).
Definition cr0 := (* turn (up ◃ refl) · cl ≡ cl *)
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] in
  let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in
  let r := pre_ muP (eqn (v 0) (v 1) (v 4) (v 4) rp) in
  let rr := under [star; star; ob 0 1; star; ob 1 3] (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 4))) (pf (pre_ (mpv 0 1 2) (eqn (v 1) (v 3) (v 4) (v 4) (refl_ n_cell (ob 1 3) (v 4))))) (refl_ n_cell (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4))) [P4; v 0; uP; v 1; v 4] in
  let f := lhs ecP in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 2); eqv (eqv (ob 0 1) (v 2) (v 2)) (v 5) (refl_ n_cell (ob 0 1) (v 2))] (eqv (ob 0 1) (v 2) (v 3)) (pf (path (turn (e 2 2 5)) [e 2 3 4])) (v 4)
   [P4; v 1; f; rhs ecP; cP; pf r; rr].
Definition arr1 a := under [star] (ob 0 0) (arO (v 0) (v 0) (refl_ n_cell star (v 0))) (unit_ star (v 0)) [a].
Definition LT c := pair_ n_st (v 0) (v 1) (v 4) (v 2) (v 3) P4 uP dP c.
Definition eb := let P := P4 in let H a b x := eqn P P a b x in let jr := cong_p ids5 (v 4) rp in let rf := refl_ n_cell star P in
  let c0 := pf (path (turn (pre_ muP (eqn (v 0) (v 1) (v 4) (v 4) rp))) [ecP]) in
  path (H (arO P P jr) (arO P P rf) (cong_ar P P jr rf Jc)) [H (arO P P rf) (unit_ star P) (arr1 P); turn (H (LT cP) (unit_ star P) LU); turn (H (LT c0) (LT cP) (cg (list_sub (Row 0 5 ++ [P; uP; dP; c0])) cP cr0))].
(* congruence of the lift in e: [e, x, c] ≡ [e′, x, (ε ▹ p)⁻¹ · c] *)
Definition Lce := eqv (ob 5 1) (comp (v 5) (v 0) (v 6) (v 1) (v 4)) (comp (v 5) (v 2) (v 7) (v 1) (v 3)).
Definition lfe e c := pair_ n_st (v 0) (v 1) (v 4) (v 2) (v 3) (v 5) e (v 7) c.
Definition rgt := comp (v 5) (v 2) (v 7) (v 1) (v 3).
Definition ecL := eqn (v 5) (v 1) (comp (v 5) (v 0) (v 6) (v 1) (v 4)) rgt (v 8).
Definition ceps (e' q : Tm name) := pf (path (turn (post_ (eqn (v 5) (v 0) (v 6) e' q) (mpp 4))) [ecL]).
Definition Cce := eqv (hom (v 5) P4) (lfe (v 6) (v 8)) (lfe (v 9) (ceps (v 9) (v 10))).
Definition ge0 := under [star; star; ob 0 1; star; ob 1 3; ob 0 3; eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5)] (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5)) (v 6)
   (pf (path (turn (post_ (eqn (v 0) (v 1) (v 2) (v 2) (refl_ n_cell (ob 0 1) (v 2))) (mpv 1 3 4))) [eqn (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)])) [v 5; v 0; v 6; v 1; v 4; rgt; v 8].
Definition ge1 := cg (list_sub (Row 0 9)) (ceps (v 6) (refl_ n_cell (ob 5 0) (v 6))) ge0.
Definition ce s e' q := InductionEvery.J n_cell Lc (ob 5 0) (v 6) Cce s (subst_tm ge1 s) e' q.
(* the map over t : E → F with κ : t ; p′ ≡ p *)
Definition Mx F p' t k := let u := cmp muP (mp (v 0) F t) in pair_ n_st F (v 1) p' (v 2) (v 3) P4 (tm u) dP (pf (path (assoc muP (mp (v 0) F t) (mp F (v 1) p')) [pre_ muP (eqn (v 0) (v 1) (tm (cmp (mp (v 0) F t) (mp F (v 1) p'))) (v 4) k); ecP])).
Definition aw b w := arO (v 0) b w.
Definition k0 b w := under [star; star; star; ob 0 1; eqv star (v 0) (v 2)] (ob 0 1) (comp (v 0) (v 2) (arO (v 0) (v 2) (v 4)) (v 1) (comp (v 2) (v 0) (arO (v 2) (v 0) (symO (v 0) (v 2) (v 4))) (v 1) (v 3))) (v 3) [v 0; v 1; b; v 4; w].
Definition mvv b w := move_p ids5 b w.
Definition pbk b w := plb b (v 1) (back_p b w) (v 2) (v 3).
Definition Cmv := eqv (hom P4 (pbk (v 5) (v 6))) (arO P4 (pbk (v 5) (v 6)) (mvv (v 5) (v 6))) (Mx (v 5) (back_p (v 5) (v 6)) (aw (v 5) (v 6)) (k0 (v 5) (v 6))).
(* its value at refl *)
Definition Jm := InductionEvery.J_comp n_cell Pp star (v 0) Cp ids5 dp.
Definition bp := back_p (v 0) refO.
Definition tr0 := cong_p ids5 bp (pf at1).
Definition ca p' q := InductionEvery.J n_cell Pp (ob 0 1) (v 4) Cex ids5 (pf eb) p' q.
Definition e1r := comp P4 (v 0) uP (v 0) (aw (v 0) refO).
Definition q1r := under [star; star; ob 0 1] (ob 0 1) (v 2) (comp (v 0) (v 1) (v 2) (v 1) (arO (v 1) (v 1) (refl_ n_cell star (v 1)))) [P4; v 0; uP].
Definition c1r := pf (path (turn (pre_ muP (eqn (v 0) (v 1) (v 4) bp (pf at1)))) [ecP]).
Definition s1r := [v 0; v 1; v 2; v 3; bp; P4; uP; dP; c1r].
Definition M1c := pf (let t := aw (v 0) refO in path (assoc muP (mp (v 0) (v 0) t) (mp (v 0) (v 1) bp)) [pre_ muP (eqn (v 0) (v 1) (tm (cmp (mp (v 0) (v 0) t) (mp (v 0) (v 1) bp))) (v 4) (k0 (v 0) refO)); ecP]).
Definition c2r := sub_ (ceps (v 9) (v 10)) (s1r ++ [e1r; q1r]).
(* the two cells agree: over [P; E; S; u; p; g; c : u ; p ≡ g] *)
Definition Dg : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5)].
Definition gu := mpv 0 1 3. Definition gp := mpv 1 2 4. Definition gc := eqn (v 0) (v 2) (tm (cmp gu gp)) (v 5) (v 6). Definition grO := refl_ n_cell star (v 1).
Definition gt_ := arO (v 1) (v 1) grO. Definition gsy := arO (v 1) (v 1) (symO (v 1) (v 1) grO). Definition gb := comp (v 1) (v 1) gsy (v 2) (v 4). Definition mgb := mp (v 1) (v 2) gb. Definition mgt := mp (v 1) (v 1) gt_.
Definition gat1 : eq_ (K := name) := path (turn (one_l gp)) [post_ (eqn (v 1) (v 1) (unit_ star (v 1)) gsy (under [star] (ob 0 0) (unit_ star (v 0)) (arO (v 0) (v 0) (symO (v 0) (v 0) (refl_ n_cell star (v 0)))) [v 1])) gp].
Definition gk0 : Tm name := under [star; star; star; ob 0 1; eqv star (v 0) (v 2)] (ob 0 1) (comp (v 0) (v 2) (arO (v 0) (v 2) (v 4)) (v 1) (comp (v 2) (v 0) (arO (v 2) (v 0) (symO (v 0) (v 2) (v 4))) (v 1) (v 3))) (v 3) [v 1; v 2; v 1; v 4; grO].
Definition gq : Tm name := under [star; star; ob 0 1] (ob 0 1) (v 2) (comp (v 0) (v 1) (v 2) (v 1) (arO (v 1) (v 1) (refl_ n_cell star (v 1)))) [v 0; v 1; v 3].
Definition gc1 : eq_ (K := name) := path (turn (pre_ gu (eqn (v 1) (v 2) (v 4) gb (pf gat1)))) [gc].
Definition gL : eq_ (K := name) := path (turn (post_ (eqn (v 0) (v 1) (v 3) (comp (v 0) (v 1) (v 3) (v 1) gt_) gq) mgb)) [gc1].
Definition gR_ : eq_ (K := name) := path (assoc gu mgt mgb) [pre_ gu (eqn (v 1) (v 2) (tm (cmp mgt mgb)) (v 4) gk0); gc].
Definition g2_ : Tm name := under Dg (eq_ty gL) (pf gL) (pf gR_) [P4; v 0; v 1; uP; v 4; rhs ecP; cP].
Definition emv := let P := P4 in let Q := pl bp in let H x := eqn P Q x in
  let pr e c := pair_ n_st (v 0) (v 1) bp (v 2) (v 3) P e dP c in
  path (H (arO P Q (mvv (v 0) refO)) (arO P Q dp) (cong_ar P Q (mvv (v 0) refO) dp Jm))
   [H (arO P Q dp) (ex bp (pf at1)) (ca bp (pf at1)); H (ex bp (pf at1)) (pr e1r c2r) (ce (list_sub s1r) e1r q1r); H (pr e1r c2r) (pr e1r M1c) (cg (list_sub [v 0; v 1; v 2; v 3; bp; P; e1r; dP; c2r]) M1c g2_)].
Definition ma b w := InductionEvery.J n_cell Pp star (v 0) Cmv ids5 (pf emv) b w.
Definition P3 : Ctx name := extend (extend Pp star) (eqv star (v 0) (v 5)).
Definition B3 : Ty name := ob 5 1. Definition a3 := back_p (v 5) (v 6). Definition Q3 := pbk (v 5) (v 6).
Definition s3 := list_sub [v 5; v 1; v 2; v 3; a3].
Definition cg3 p' q := cong_p s3 p' q.
Definition tr a b c x y := under [star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2)] star (v 0) (v 2) [a; b; c; x; y].
Definition pl3 p' := plb (v 5) (v 1) p' (v 2) (v 3).
Definition m3 := mvv (v 5) (v 6). Definition t3 := aw (v 5) (v 6).
Definition kq p' q := pf (path (turn (pre_ (mp (v 0) (v 5) t3) (eqn (v 5) (v 1) a3 p' q))) [eqn (v 0) (v 1) (comp (v 0) (v 5) t3 (v 1) a3) (v 4) (k0 (v 5) (v 6))]).
Definition C3 := eqv (hom P4 (pl3 (v 7))) (arO P4 (pl3 (v 7)) (tr P4 Q3 (pl3 (v 7)) m3 (cg3 (v 7) (v 8)))) (Mx (v 5) (v 7) t3 (kq (v 7) (v 8))).
Definition rf3 := refl_ n_cell B3 a3.
Definition Jq := InductionEvery.J_comp n_cell Pp (ob 0 1) (v 4) Cq s3 (refl_ n_cell star Q3).
Definition trr := under [star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 1); eqv (eqv star (v 1) (v 1)) (v 3) (refl_ n_cell star (v 1))] (eqv star (v 0) (v 1)) (under [star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2)] star (v 0) (v 2) [v 0; v 1; v 1; v 2; v 3]) (v 2) [P4; Q3; m3; cg3 a3 rf3; Jq].
(* over [P; E; S; F; u; t; b; p; k : t ; b ≡ p; g; c : u ; p ≡ g] *)
Definition D11 : list (Ty name) := [star; star; star; star; ob 0 1; ob 1 3; ob 3 2; ob 1 2; eqv (ob 1 2) (comp (v 1) (v 3) (v 5) (v 2) (v 6)) (v 7); ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 7)) (v 9)].
Definition f11 (k : eq_ (K := name)) : eq_ (K := name) := path (assoc (mpv 0 1 4) (mpv 1 3 5) (mpv 3 2 6)) [pre_ (mpv 0 1 4) k; eqn (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 7)) (v 9) (v 10)].
Definition k11 : eq_ (K := name) := eqn (v 1) (v 2) (comp (v 1) (v 3) (v 5) (v 2) (v 6)) (v 7) (v 8).
Definition k11' : eq_ (K := name) := path (turn (pre_ (mpv 1 3 5) (eqn (v 3) (v 2) (v 6) (v 6) (refl_ n_cell (ob 3 2) (v 6))))) [k11].
Definition g3_ : Tm name := under D11 (eq_ty (f11 k11)) (pf (f11 k11)) (pf (f11 k11')) [P4; v 0; v 1; v 5; uP; t3; a3; v 4; k0 (v 5) (v 6); rhs ecP; cP].
Definition Mc p' k := pf (path (assoc muP (mp (v 0) (v 5) t3) (mp (v 5) (v 1) p')) [pre_ muP (eqn (v 0) (v 1) (comp (v 0) (v 5) t3 (v 1) p') (v 4) k); ecP]).
Definition eu3 := tm (cmp muP (mp (v 0) (v 5) t3)).
Definition e3r := let H x := eqn P4 Q3 x in let M k := Mx (v 5) a3 t3 k in let T0 := tr P4 Q3 Q3 m3 (cg3 a3 rf3) in
  path (H (arO P4 Q3 T0) (arO P4 Q3 m3) (cong_ar P4 Q3 T0 m3 trr)) [H (arO P4 Q3 m3) (M (k0 (v 5) (v 6))) (ma (v 5) (v 6));
    H (M (k0 (v 5) (v 6))) (M (kq a3 rf3)) (cg (list_sub [v 5; v 1; v 2; v 3; a3; P4; eu3; dP; Mc a3 (k0 (v 5) (v 6))]) (Mc a3 (kq a3 rf3)) g3_)].
(* 3. A lift followed by the map over t is the lift with e ; t. [E; S; X; i; p; F; p′; t; k : t ; p′ ≡ p; W; e; x; c] *)
Definition LX : list (Ty name) := [star; star; star; ob 2 1; ob 0 1; star; ob 5 1; ob 0 5; eqv (ob 0 1) (comp (v 0) (v 5) (v 7) (v 1) (v 6)) (v 4); star; ob 9 0; ob 9 2; eqv (ob 9 1) (comp (v 9) (v 0) (v 10) (v 1) (v 4)) (comp (v 9) (v 2) (v 11) (v 1) (v 3))].
Definition xps := [v 0; v 1; v 4; v 2; v 3]. Definition xpF := [v 5; v 1; v 6; v 2; v 3]. Definition xsg := [v 9; v 10; v 11; v 12].
Definition xh := mp (v 9) P4 (lft 5 PS xps xsg).
Definition xt := mpv 0 5 7. Definition xp' := mpv 5 1 6. Definition xe := mpv 9 0 10. Definition xx := mpv 9 2 11.
Definition xk : eq_ (K := name) := eqn (v 0) (v 1) (tm (cmp xt xp')) (v 4) (v 8).
Definition xc : eq_ (K := name) := eqn (v 9) (v 1) (tm (cmp xe (mpp 4))) (tm (cmp xx mi)) (v 12).
Definition xMc : eq_ (K := name) := path (assoc muP xt xp') [pre_ muP xk; ecP].
Definition xcs : eq_ (K := name) := path (assoc xe xt xp') [pre_ xe xk; xc].
Definition xta := [P4; tm (cmp muP xt); dP; pf xMc]. Definition xsg' := [v 9; tm (cmp xe xt); v 11; pf xcs].
Definition U6 : eq_ (K := name) := lk 5 PS xps xsg 6 (v 0). Definition U7 : eq_ (K := name) := lk 5 PS xps xsg 7 (v 2).
Definition xue : eq_ (K := name) := path (post_ U6 xt) [assoc xh muP xt].
Definition xta0 := [P4; uP; dP; cP].
Definition xa : eq_ (K := name) := se xps xsg xta0 (tm xh) U6. Definition xb : eq_ (K := name) := sx xps xsg xta0 (tm xh) U7. Definition xq := buq xh ecP.
Definition xA : eq_ (K := name) := se xpF xsg' xta (tm xh) xue. Definition xB : eq_ (K := name) := sx xpF xsg' xta (tm xh) U7. Definition xM := buq xh xMc.
Definition xAG := lift_agree xps xsg.
(* A in terms of a: [W; P; E; F; S; h; u; t; p′; p; k; e; ue] *)
Definition Dn : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eqv (ob 2 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9); ob 0 2; eqv (ob 0 2) (v 11) (comp (v 0) (v 1) (v 5) (v 2) (v 6))].
Definition nh := mpv 0 1 5. Definition nu := mpv 1 2 6. Definition nt_ := mpv 2 3 7. Definition np' := mpv 3 4 8. Definition nk : eq_ (K := name) := eqn (v 2) (v 4) (tm (cmp nt_ np')) (v 9) (v 10).
Definition nU : eq_ (K := name) := eqn (v 0) (v 2) (v 11) (tm (cmp nh nu)) (v 12). Definition nue : eq_ (K := name) := path (post_ nU nt_) [assoc nh nu nt_].
Definition nA : eq_ (K := name) := side (v 3) (v 4) (v 8) nh nue (cmp nu nt_). Definition na_ : eq_ (K := name) := side (v 2) (v 4) (v 9) nh nU nu.
Definition nR : eq_ (K := name) := path (assoc (mpv 0 2 11) nt_ np') [pre_ (mpv 0 2 11) nk; na_; turn (pre_ nh (pre_ nu nk)); turn (pre_ nh (assoc nu nt_ np'))].
Definition natA : Tm name := under Dn (eq_ty nA) (pf nA) (pf nR) [v 9; P4; v 0; v 5; v 1; tm xh; uP; v 7; v 6; v 4; v 8; v 10; pf U6].
Definition cvp (c a b : eq_ (K := name)) := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7)] (eqv (ob 0 1) (v 5) (v 7))
  (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (pf (path (turn (eqn (v 0) (v 1) (v 2) (v 5) (v 6))) [eqn (v 0) (v 1) (v 2) (v 3) (v 4); eqn (v 0) (v 1) (v 3) (v 7) (v 8)])) [from c; to c; lhs c; rhs c; pf c; rhs a; pf a; rhs b; pf b].
Definition xni : eq_ (K := name) := eqn (v 9) (v 1) (rhs xA) (rhs xB) (nice xpF xsg' xA xB).
Definition rfl2 (e : eq_ (K := name)) := refl_ n_cell (eq_ty e) (pf e).
Definition buP (h : map_ (K := name)) (e1 e2 e3 : eq_ (K := name)) := (* h ◃ (e1 · e2 · e3) *)
  under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); ob 1 2; eqv (ob 1 2) (v 5) (v 7); ob 1 2; eqv (ob 1 2) (v 7) (v 9)] (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 9)))
   (BU (v 0) (v 1) (v 3) (v 2) (v 4) (v 9) (pf (path (eqn (v 1) (v 2) (v 4) (v 5) (v 6)) [eqn (v 1) (v 2) (v 5) (v 7) (v 8); eqn (v 1) (v 2) (v 7) (v 9) (v 10)])))
   (pf (path (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))) [pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 5) (v 7) (v 8)); eqn (v 0) (v 2) (comp (v 0) (v 1) (v 3) (v 2) (v 7)) (comp (v 0) (v 1) (v 3) (v 2) (v 9)) (BU (v 0) (v 1) (v 3) (v 2) (v 7) (v 9) (v 10))]))
   [dom h; cod_ h; to e1; tm h; lhs e1; rhs e1; pf e1; rhs e2; pf e2; rhs e3; pf e3].
Definition xs3 := buP xh (assoc muP xt xp') (pre_ muP xk) ecP.
Definition xev := calc [(0, true, xc); (1, true, xb); (2, false, xq); (0, false, pre_ xe xk); (4, false, assoc xe xt xp'); (3, false, pre_ xh (pre_ muP xk)); (6, false, pre_ xh (assoc muP xt xp'))]
  [(0, 3, xa, (fun g s => path (g 0) [g 1; turn (g 2)]), xAG); (7, 2, xM, (fun g s => path (g 6) [g 5; g 2]), xs3); (5, 7, xA, (fun g s => path (g 4) [g 3; s 0; turn (g 5); turn (g 6)]), natA); (5, 1, xcs, (fun g s => path (g 4) [g 3; g 0]), rfl2 xcs)]
  (fun g s => path (turn (s 2)) [s 3; g 1]) (fun g s => s 1).
Definition xKK := ctr (cvp xcs xA xB) xev xni (path (turn xA) [xcs; xB]) xM.
Definition xfa := xpF ++ xsg' ++ xta ++ [tm xh; pf xue; pf U7; xKK].
Definition xfuse := sub_ (pf PF_) xfa.
Definition lxF := lft 5 PS xpF xta. Definition lxs := lft 5 PS xpF xsg'.
(* 4. The theorems *)
Lemma Cq_dp : ok_tm name T Pp (pf eb) (at_refl n_cell Pp (ob 0 1) (v 4) Cex). Proof. apply ctm_sound. vmc. Qed.
Lemma mv_dp : ok_tm name T Pp (pf emv) (at_refl n_cell Pp star (v 0) Cmv). Proof. apply ctm_sound. vmc. Qed.
Lemma P3_ok : ok_ctx name T P3. Proof. apply closed_sound. vmc. Qed.
Lemma P3_dp : ok_tm name T P3 (pf e3r) (at_refl n_cell P3 B3 a3 C3). Proof. apply ctm_sound. vmc. Qed.
Definition P5b : Ctx name := extend (extend P3 B3) (eqv B3 a3 (v 7)).
Definition moved_cell := tr P4 Q3 (pl3 (v 7)) m3 (cg3 (v 7) (v 8)).
Definition moved_map := Mx (v 5) (v 7) t3 (kq (v 7) (v 8)).
Definition bca := InductionEvery.J n_cell P3 B3 a3 C3 (list_sub (Row 0 7)) (pf e3r) (v 7) (v 8).
Lemma P5b_ok : ok_ctx name T P5b. Proof. apply closed_sound. vmc. Qed.
Theorem base_change_arrow : ok_tm name T P5b bca (eqv (hom P4 (pl3 (v 7))) (arO P4 (pl3 (v 7)) moved_cell) moved_map).
Proof.
  assert (s : ok_sub name T P5b (list_sub (Row 0 7)) P3) by (apply (args_sound P5b P3 [] (Row 0 7)); [vmc|discriminate]).
  assert (d : ok_tm name T P5b (pf e3r) (subst_ty (at_refl n_cell P3 B3 a3 C3) (list_sub (Row 0 7)))) by (apply ctm_sound; vmc).
  refine (ok_as _ _ _ _ (ind_rule P3 B3 a3 C3 P3_ok _ _ eq_refl _ eq_refl eq_refl P5b _ _ _ _ s d _ _) _); [tyv|apply ctm_sound; vmc|tyv|apply ctm_sound; vmc|apply ctm_sound; vmc|vmc].
Qed.
Lemma LX_ok : ok_ctx name T (ctx_of LX). Proof. apply closed_sound. vmc. Qed.
Theorem lift_then_map : ok_tm name T (ctx_of LX) xfuse (eqv (hom (v 9) (plb (v 5) (v 1) (v 6) (v 2) (v 3))) (comp (v 9) P4 (tm xh) (plb (v 5) (v 1) (v 6) (v 2) (v 3)) lxF) lxs).
Proof. apply ctm_sound. vmc. Qed.
Print Assumptions base_change_arrow. Print Assumptions lift_then_map.
