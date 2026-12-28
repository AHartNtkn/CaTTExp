(* Maps out of the object D with two parallel arrows on W, and when two of them are equal. *)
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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.PointIsLift Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A.
Definition zyi a := aw (v 0) (cyd PY) (nt (upd PY) 1) (nt (upd PY) 2) (nt (upd PY) (3 + a)).
Definition zyh := mpv 1 6 11. Definition zyr := rmd PY s6. Definition zyr' := rmd PY t7.
Definition zyl i := ld_ PY s6 i. Definition zyl' i := ld_ PY t7 i. Definition zyR i := aRd PY s6 t7 (v 11) i (udv i).
Definition zylE a := lde (v 0) (v 1) (ai (wh (zyi a) zyr)) (v (4 + a)) (zyl 0) (zyl 1) (lcdc a PY s6). Definition zylT a := lde (v 0) (v 6) (ai (wh (zyi a) zyr')) (v (9 + a)) (zyl' 0) (zyl' 1) (lcdc a PY t7).
Definition zya a := aw (v 0) (v 1) (v 2) (v 3) (v (4 + a)).
Definition zyK a := lde (v 0) (v 6) (ai (wh (zya a) zyh)) (v (9 + a)) (udv 0) (udv 1) (v (14 + a)).
Definition uarD a := uDA (fun p s t h u K => qad a p s t h u (K a)).
Definition zyQ a := subst_tm QQ (list_sub (uarD a)).
Definition zyn a := lde (v 0) (v 6) (ai (wh (zyi a) (cmp zyr zyh))) (ai (wh (zyi a) zyr')) (zyR 0) (zyR 1) (zyQ a).
Definition zyf a := liv (zyi a) DF.
Definition zg0a a := uDA (fun p s t h u K => dGa a p s t h u K 0). Definition zg1a a := uDA (fun p s t h u K => dGa a p s t h u K 1). Definition zgIa a := uDA (dGI a).
Definition anD a x y q i := [v 0; cyd PY; nt (upd PY) 1; nt (upd PY) 2; nt (upd PY) (3 + a); v 6; lhs DF; rhs DF; pf DF; pf (zyR 0); x; pf (zyR 1); y; q; i].
Definition tyD a x y := typ (ctx_of Dn1) 14 (anD a x y (zyQ a) (v 0)).
Definition zyd1 a := lde (v 0) (v 6) (ai (wh (zyi a) (cmp zyr zyh))) (ai (wh (zya a) zyh)) (thn (turn (assoc (lgd PY 0) zyr zyh)) (post_ (zyl 0) zyh)) (thn (turn (assoc (lgd PY 1) zyr zyh)) (post_ (zyl 1) zyh)) (sub_ Z1 (uarD a)).
Definition zyd3 a := lde (v 0) (v 6) (v (9 + a)) (ai (wh (zyi a) zyr')) (turn (zyl' 0)) (turn (zyl' 1)) (sub_ z33 (uarD a)).
Definition zy1 a := ltrn (las (zyi a) zyr zyh). Definition zy2 a := lpo (zylE a) zyh. Definition zy4 a := ltrn (zylT a).
Definition g3lD a := match QQ with former _ _ s | coh _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [sub_ t (uarD a)] end) s | _ => [] end.
Definition zye2 a := n2_ (g3lD a). Definition zye3 a := n3_ (uarD a). Definition zye4 a := n4_ (uarD a).
Definition zyR3 a := lpath (zyd1 a) [zyK a; zyd3 a].
Definition zyq1 a : trip := (zg0a a, zg1a a, sub_ (n1_ (vs 0 15)) (anD a (zg0a a) (zg1a a) (zyQ a) (zgIa a))).
Definition zyR4 a := lpath (zy1 a) [zy2 a; zyK a; zy4 a].
Definition zyes a := [(0, zy1 a); (1, zy2 a); (2, zyK a); (3, zy4 a)].
Definition zyss a q0 q1 q2 q3 := [mk 0 2 (zyd1 a) (fun g s => lthn (g 0) (g 1)) q0; mk 3 4 (zyd3 a) (fun g s => g 3) q1; mk 0 4 (zyn a) (fun g s => lpath (s 0) [g 2; s 1]) q2; mk 0 4 (zyf a) (fun g s => s 2) q3].
Definition cyd_ladder' a q0 q1 q2 q3 := stp (zyes a) (zyss a q0 q1 q2 q3) (fun g s => s 3) (fun g s => lpath (g 0) [g 1; g 2; g 3]).
Section A.
Variable a : nat. Hypothesis ha : a < 2.
Ltac two := destruct a as [|[|?]]; [| |exfalso; lia].
Lemma zyQ_ok : ok_tm name T MD (zyQ a) (lty (zyn a)). Proof. two; apply ctm_sound; vmc. Qed.
Lemma zye2_ok : tok MD (zyn a) (zyR3 a) (zye2 a). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma zye3_ok : tok MD (zyd1 a) (lthn (zy1 a) (zy2 a)) (zye3 a). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma zye4_ok : tok MD (zyd3 a) (zy4 a) (zye4 a). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma cyd_ladder'_ok q0 q1 q2 q3 : tok MD (zyd1 a) (lthn (zy1 a) (zy2 a)) q0 -> tok MD (zyd3 a) (zy4 a) q1 -> tok MD (zyn a) (zyR3 a) q2 -> tok MD (zyf a) (zyn a) q3 -> tok MD (zyf a) (zyR4 a) (cyd_ladder' a q0 q1 q2 q3).
Proof. destruct q0 as [[? ?] ?], q1 as [[? ?] ?], q2 as [[? ?] ?], q3 as [[? ?] ?]. intros h0 h1 h2 h3. unfold cyd_ladder'. two; (apply stp_ok'; [vmr|vmr|knownv (h0, (h1, (h2, (h3, tt))))|vmr|vmr|vmr]). Qed.
Lemma anD_ok x y i : ok_tm name T MD x (lsa (zyf a) (zyn a)) -> ok_tm name T MD y (lsb (zyf a) (zyn a)) -> ok_tm name T MD i (tyD a x y) -> ok_sub name T MD (list_sub (anD a x y (zyQ a) i)) (ctx_of Dn1).
Proof.
  intros da db di.
  assert (e0 : same_ty (lsa (zyf a) (zyn a)) (typ (ctx_of Dn1) 10 (anD a x y (zyQ a) i)) = true) by (two; vmc). assert (e1 : same_ty (lsb (zyf a) (zyn a)) (typ (ctx_of Dn1) 12 (anD a x y (zyQ a) i)) = true) by (two; vmc).
  apply (args_known _ _ [10; 12; 14]); [two; vmc|]. exact (ok_as _ _ _ _ da e0, (ok_as _ _ _ _ db e1, (di, tt))).
Qed.
End A.
