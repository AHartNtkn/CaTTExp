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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues.
From CaTTExp Require Import Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.AgreeAlong Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
(* What [σ] ; h ≡ [τ] is along the arrow of the cylinder, as an equation of ladders *)
Definition nT := arr (ob 0 5) (io 7) (jo 7). Definition nX := cd_ (v 0) (v 5) (io 6) (jo 6) (iw_ 6) (io 7) (v 9) (jo 7) (v 11).
Definition Dn1 : list (Ty name) := Die ++ [eqv nT nX (iw_ 7); eqv (eqv nT nX (iw_ 7)) (ie_ (vs 0 13)) (v 13)].
Definition ne := eqn (v 1) (v 5) (v 6) (v 7) (v 8). Definition nli := liv (vaw 0 1 2 3 4) ne.
Definition nr_ := lde (v 0) (v 5) (iw_ 6) (iw_ 7) (eqn (v 0) (v 5) (io 6) (io 7) (v 9)) (eqn (v 0) (v 5) (jo 6) (jo 7) (v 11)) (v 13).
Definition n1_ := under Dn1 (lty nli) (lw nli) (ltr nli nr_ (v 10) (v 12)).
(* the composite in QQ is a composite of ladders *)
Definition g3L := lde (v 0) (v 1) (v 4) (v 21) (eqn (v 0) (v 1) (v 2) (v 17) (pth3 2 5 11 17 6 12 18)) (eqn (v 0) (v 1) (v 3) (v 19) (pth3 3 7 13 19 8 14 20)) (g3 (vs 0 23)).
Definition g3R := lpl (map (le (chain 3)) [0; 1; 2]).
Definition n2_ l := lrel D3 [] [] [] g3L g3R l.
(* its first and last step, over Dq *)
Definition dqi := vaw 0 1 2 3 4. Definition dqr := mpv 1 5 6. Definition dqh := mpv 5 13 14.
Definition dql := lde (v 0) (v 5) (ai (wh dqi dqr)) (v 9) (eqn (v 0) (v 5) (tm (cmp (mpv 0 1 2) dqr)) (v 7) (v 10)) (eqn (v 0) (v 5) (tm (cmp (mpv 0 1 3) dqr)) (v 8) (v 11)) (v 12).
Definition dqa := aw (v 0) (v 5) (v 7) (v 8) (v 9).
Definition dqK := lde (v 0) (v 13) (ai (wh dqa dqh)) (v 18) (eqn (v 0) (v 13) (tm (cmp (mpv 0 5 7) dqh)) (v 16) (v 22)) (eqn (v 0) (v 13) (tm (cmp (mpv 0 5 8) dqh)) (v 17) (v 23)) (v 24).
Definition dql' := lde (v 0) (v 13) (ai (wh dqi (mpv 1 13 15))) (v 18) (eqn (v 0) (v 13) (tm (cmp (mpv 0 1 2) (mpv 1 13 15))) (v 16) (v 19)) (eqn (v 0) (v 13) (tm (cmp (mpv 0 1 3) (mpv 1 13 15))) (v 17) (v 20)) (v 21).
Definition lhx i := thn (turn (assoc (mpv 0 1 (2 + i)) dqr dqh)) (post_ (eqn (v 0) (v 5) (tm (cmp (mpv 0 1 (2 + i)) dqr)) (v (7 + i)) (v (10 + i))) dqh).
Definition dq1 := lde (v 0) (v 13) (ai (wh dqi (cmp dqr dqh))) (ai (wh dqa dqh)) (lhx 0) (lhx 1) Z1.
Definition dq1R := lthn (ltrn (las dqi dqr dqh)) (lpo dql dqh).
Definition n3_ l := lrel (firstn 15 Dq) [] [] [] dq1 dq1R l.
Definition dq3 := lde (v 0) (v 13) (v 18) (ai (wh dqi (mpv 1 13 15))) (turn (ls dql')) (turn (lt_ dql')) z33.
Definition n4_ l := lrel Dq [] [] [] dq3 (ltrn dql') l.
Definition dqR := lpath (ltrn (las dqi dqr dqh)) [lpo dql dqh; dqK; ltrn dql'].
Lemma Dn1_ok : ok_ctx name T (ctx_of Dn1). Proof. apply closed_sound. vmc. Qed.
(* At [σ] ; h ≡ [τ], over MY *)
Definition yW := v 0. Definition yC := cyl_ PY. Definition yi := aw yW yC (nt (upy PY) 1) (nt (upy PY) 2) (nt (upy PY) 3).
Definition yh := mpv 1 5 9. Definition yr := rmy PY s5. Definition yr' := rmy PY t6.
Definition yl i := ly_ PY s5 i. Definition yl' i := ly_ PY t6 i. Definition yR i := aRy PY s5 t6 (v 9) i (uyv i).
Definition ylE := lde yW (v 1) (ai (wh yi yr)) (v 4) (yl 0) (yl 1) (lcyc PY s5). Definition ylT := lde yW (v 5) (ai (wh yi yr')) (v 8) (yl' 0) (yl' 1) (lcyc PY t6).
Definition ya := aw yW (v 1) (v 2) (v 3) (v 4).
Definition yK := lde yW (v 5) (ai (wh ya yh)) (v 8) (uyv 0) (uyv 1) (v 12).
Definition yQ := subst_tm QQ (list_sub (usA qa)).
Definition yn := lde yW (v 5) (ai (wh yi (cmp yr yh))) (ai (wh yi yr')) (yR 0) (yR 1) yQ.
Definition yf := liv yi YF.
Definition g0a := usA (fun p s t h u K => aGa p s t h u K 0). Definition g1a := usA (fun p s t h u K => aGa p s t h u K 1). Definition gIa := usA aGI.
Lemma g0a_ok : ok_tm name T MY g0a (lsa yf yn). Proof. apply ctm_sound. vmc. Qed.
Lemma g1a_ok : ok_tm name T MY g1a (lsb yf yn). Proof. apply ctm_sound. vmc. Qed.
Definition an a b q i := [yW; yC; nt (upy PY) 1; nt (upy PY) 2; nt (upy PY) 3; v 5; lhs YF; rhs YF; pf YF; pf (yR 0); a; pf (yR 1); b; q; i].
Lemma yQ_ok : ok_tm name T MY yQ (lty yn). Proof. apply ctm_sound. vmc. Qed.
(* generic in the two cells a, b and the cell over them *)
Definition MYa := extend (extend MY (lsa yf yn)) (lsb yf yn).
Definition tyI a b := typ (ctx_of Dn1) 14 (an a b yQ (v 0)).
Lemma an_ok a b i : ok_tm name T MY a (lsa yf yn) -> ok_tm name T MY b (lsb yf yn) -> ok_tm name T MY i (tyI a b) -> ok_sub name T MY (list_sub (an a b yQ i)) (ctx_of Dn1).
Proof.
  intros da db di. apply (args_known _ _ [10; 12; 14]); [vmc|].
  assert (e0 : same_ty (lsa yf yn) (typ (ctx_of Dn1) 10 (an a b yQ i)) = true) by vmc. assert (e1 : same_ty (lsb yf yn) (typ (ctx_of Dn1) 12 (an a b yQ i)) = true) by vmc.
  exact (ok_as _ _ _ _ da e0, (ok_as _ _ _ _ db e1, (di, tt))).
Qed.
Lemma gIa_ok : ok_tm name T MY gIa (tyI g0a g1a). Proof. refine (ok_as _ _ _ _ cyl_fuse_in _). vmc. Qed.
Definition yq1 : trip := (g0a, g1a, sub_ (n1_ (vs 0 15)) (an g0a g1a yQ gIa)).
Lemma n1_ok : ok_tm name T (ctx_of Dn1) (n1_ (vs 0 15)) (lsw nli nr_ (v 10) (v 12)). Proof. apply ctm_sound. vmc. Qed.
Lemma yq1_ok : tok MY yf yn yq1.
Proof. refine (g0a_ok, g1a_ok, _). refine (put _ _ _ _ _ _ Dn1_ok (an_ok _ _ _ g0a_ok g1a_ok gIa_ok) n1_ok _). vmc. Qed.
(* the equation of ladders for [σ] ; h ≡ [τ] *)
Definition uar_ := usA qa.
Definition yd1 := lde yW (v 5) (ai (wh yi (cmp yr yh))) (ai (wh ya yh)) (thn (turn (assoc (lgy PY 0) yr yh)) (post_ (yl 0) yh)) (thn (turn (assoc (lgy PY 1) yr yh)) (post_ (yl 1) yh)) (sub_ Z1 uar_).
Definition yd3 := lde yW (v 5) (v 8) (ai (wh yi yr')) (turn (yl' 0)) (turn (yl' 1)) (sub_ z33 uar_).
Definition y1 := ltrn (las yi yr yh). Definition y2 := lpo ylE yh. Definition y4 := ltrn ylT.
Definition g3la := match QQ with former _ _ s | coh _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [sub_ t uar_] end) s | _ => [] end.
Definition ye2 := n2_ g3la. Definition ye3 := n3_ uar_. Definition ye4 := n4_ uar_.
Definition yR3 := lpath yd1 [yK; yd3].

Lemma ye2_ok : tok MY yn yR3 ye2. Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma ye3_ok : tok MY yd1 (lthn y1 y2) ye3. Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma ye4_ok : tok MY yd3 y4 ye4. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition yes := [(0, y1); (1, y2); (2, yK); (3, y4)].
Definition yss q0 q1 q2 q3 := [mk 0 2 yd1 (fun g s => lthn (g 0) (g 1)) q0; mk 3 4 yd3 (fun g s => g 3) q1; mk 0 4 yn (fun g s => lpath (s 0) [g 2; s 1]) q2; mk 0 4 yf (fun g s => s 2) q3].
Definition cyl_ladder' q0 q1 q2 q3 := stp yes (yss q0 q1 q2 q3) (fun g s => s 3) (fun g s => lpath (g 0) [g 1; g 2; g 3]).
Definition yR4 := lpath y1 [y2; yK; y4].
Lemma cyl_ladder'_ok q0 q1 q2 q3 : tok MY yd1 (lthn y1 y2) q0 -> tok MY yd3 y4 q1 -> tok MY yn yR3 q2 -> tok MY yf yn q3 -> tok MY yf yR4 (cyl_ladder' q0 q1 q2 q3).
Proof. destruct q0 as [[? ?] ?], q1 as [[? ?] ?], q2 as [[? ?] ?], q3 as [[? ?] ?]. intros h0 h1 h2 h3. unfold cyl_ladder'. apply stp_ok'; [vmr|vmr|knownv (h0, (h1, (h2, (h3, tt))))|vmr|vmr|vmr]. Qed.
Definition cyl_ladder := cyl_ladder' ye3 ye4 ye2 yq1.
Theorem cyl_ladder_ok : tok MY yf yR4 cyl_ladder. Proof. exact (cyl_ladder'_ok _ _ _ _ ye3_ok ye4_ok ye2_ok yq1_ok). Qed.
