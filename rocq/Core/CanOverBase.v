(* The map can : L → E from the pushout L of E_B and E_C is over S.

   E_B and E_C have maps to E over ι_B and ι_C, and L has its map π to S. [can_over_base] is the cell
   can ; p ≡ π, and [can_over_base_at] computes it along the two legs. There it is the cell that the rule for
   descent uses. *)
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
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt.
(* e ▹ (g ; h) ≡ assoc⁻¹ · ((e ▹ g) ▹ h) · assoc *)
Definition pas (e : eq_ (K := name)) (g h : map_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let G := mpv 1 2 7 in let H := mpv 2 3 8 in let L := post_ E0 (cmp G H) in
  let R := path (turn (assoc (mpv 0 1 4) G H)) [post_ (post_ E0 G) H; assoc (mpv 0 1 5) G H] in
  under [star; star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 1 2; ob 2 3] (eq_ty L) (pf L) (pf R) [from e; to e; cod_ g; cod_ h; lhs e; rhs e; pf e; tm g; tm h].
(* the cells to S and to E of the glued object. 0 U, 1 E_B, 2 E_C, 3 E, 4 S, 5 B, 6 C, 7 A; 8 up, 9 e_B, 10 p, 11 p_B, 12 ι_B, 13 dn, 14 j, 15 k, 16 ι_C, 17 e_C, 18 p_C, 19 t : U → E_C, 20 lg : U → E_C *)
Definition xup := mpv 0 1 8. Definition xeB := mpv 1 3 9. Definition xp := mpv 3 4 10. Definition xpB := mpv 1 5 11. Definition xiB := mpv 5 4 12. Definition xdn := mpv 0 7 13. Definition xj := mpv 7 5 14. Definition xk := mpv 7 6 15. Definition xiC := mpv 6 4 16.
Definition xeC := mpv 2 3 17. Definition xpC := mpv 2 6 18. Definition xt := mpv 0 2 19. Definition xl := mpv 0 2 20.
Definition e_c a b f g n : eq_ (K := name) := eqn a b (tm f) (tm g) (v n).
Definition xaB := e_c (v 1) (v 4) (cmp xeB xp) (cmp xpB xiB) 21. Definition xaC := e_c (v 2) (v 4) (cmp xeC xp) (cmp xpC xiC) 22. Definition xcU := e_c (v 0) (v 5) (cmp xup xpB) (cmp xdn xj) 23. Definition xcS := e_c (v 7) (v 4) (cmp xj xiB) (cmp xk xiC) 24.
Definition xa1 := e_c (v 0) (v 3) (cmp xup xeB) (cmp xt xeC) 25. Definition xa1' := e_c (v 0) (v 6) (cmp xdn xk) (cmp xt xpC) 26. Definition xa2 := e_c (v 0) (v 2) xt xl 27. Definition xlo := e_c (v 0) (v 6) (cmp xl xpC) (cmp xdn xk) 28.
Definition xtc := path (assoc xup xeB xp) [pre_ xup xaB; turn (assoc xup xpB xiB); post_ xcU xiB; assoc xdn xj xiB; pre_ xdn xcS; turn (assoc xdn xk xiC)].
Definition xq1 := path (post_ xa1 xp) [assoc xt xeC xp; pre_ xt xaC; turn (assoc xt xpC xiC); turn (post_ xa1' xiC)].
Definition xq2 := path (turn xa1') [turn xlo].
Definition KAl : list (Ty name) := [star; star; star; star; star; star; star; star; ob 0 1; ob 1 3; ob 3 4; ob 1 5; ob 5 4; ob 0 7; ob 7 5; ob 7 6; ob 6 4; ob 2 3; ob 2 6; ob 0 2; ob 0 2; eq_ty xaB; eq_ty xaC; eq_ty xcU; eq_ty xcS; eq_ty xa1; eq_ty xa1'; eq_ty xa2; eq_ty xlo; eqt_ xtc xq1; eqt_ (post_ xa2 xpC) xq2].
Definition xcc := path xa1 [post_ xa2 xeC].
Definition xni_ := path (turn (pre_ xup xaB)) [turn (assoc xup xeB xp); post_ xcc xp; assoc xl xeC xp; pre_ xl xaC].
Definition xtt := path (turn (assoc xup xpB xiB)) [post_ xcU xiB; assoc xdn xj xiB; pre_ xdn xcS; turn (assoc xdn xk xiC); post_ (turn xlo) xiC; assoc xl xpC xiC].
Definition mv5 (x a b c d t : eq_ (K := name)) (q : Tm name) : Tm name := let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); ob 0 1; eqv (ob 0 1) (v 9) (v 7); ob 0 1; eqv (ob 0 1) (v 11) (v 9); eqv (ob 0 1) (v 2) (v 11);
      eqv (eqv (ob 0 1) (v 2) (v 11)) (v 13) (pf (path (e 2 3 4) [e 3 5 6; e 5 7 8; turn (e 9 7 10); turn (e 11 9 12)]))]
    (eqv (ob 0 1) (v 2) (v 3)) (v 4) (pf (path (e 2 11 13) [e 11 9 12; e 9 7 10; turn (e 5 7 8); turn (e 3 5 6)]))
   [from x; to x; lhs x; rhs x; pf x; rhs a; pf a; rhs b; pf b; lhs c; pf c; lhs d; pf d; pf t; q].
Definition kat : Tm name := calc [(0, false, assoc xup xpB xiB); (1, true, post_ xcU xiB); (2, true, assoc xdn xj xiB); (3, true, pre_ xdn xcS); (4, false, assoc xdn xk xiC); (5, true, post_ (turn xlo) xiC); (6, true, assoc xl xpC xiC);
     (0, false, pre_ xup xaB); (8, false, assoc xup xeB xp); (5, true, post_ xa1' xiC); (10, true, assoc xt xpC xiC); (11, false, pre_ xt xaC); (12, false, assoc xt xeC xp); (7, false, pre_ xl xaC); (14, false, assoc xl xeC xp)]
  [(9, 5, xtc, (fun g s => path (g 8) [g 7; turn (g 0); g 1; g 2; g 3; turn (g 4)]), rfl2 xtc);
   (9, 13, post_ xa1 xp, (fun g s => path (s 0) [g 9; g 10; turn (g 11); turn (g 12)]), mv5 (post_ xa1 xp) (assoc xt xeC xp) (pre_ xt xaC) (assoc xt xpC xiC) (post_ xa1' xiC) xtc (v 29));
   (10, 5, post_ (turn xa1') xiC, (fun g s => turn (g 9)), pstT xa1' xiC);
   (10, 6, post_ xq2 xiC, (fun g s => path (s 2) [g 5]), postN [turn xa1'; turn xlo] xiC);
   (10, 6, post_ (post_ xa2 xpC) xiC, (fun g s => s 3), po2 (post_ xa2 xpC) xq2 (v 30) xiC);
   (11, 7, post_ xa2 (cmp xpC xiC), (fun g s => path (turn (g 10)) [s 4; g 6]), pas xa2 xpC xiC);
   (12, 14, post_ xa2 (cmp xeC xp), (fun g s => path (g 11) [s 5; turn (g 13)]), inter' xa2 xaC);
   (13, 15, post_ (post_ xa2 xeC) xp, (fun g s => path (g 12) [s 6; turn (g 14)]), popo xa2 xeC xp);
   (9, 15, post_ xcc xp, (fun g s => path (s 1) [s 7]), postN [xa1; post_ xa2 xeC] xp)]
  (fun g s => path (turn (g 7)) [turn (g 8); s 8; g 14; g 13]) (fun g s => path (turn (g 0)) [g 1; g 2; g 3; turn (g 4); g 5; g 6]).
(* the condition of push_fuse, over KAl *)
Definition ygp := [v 0; v 1; v 2; v 8; v 20]. Definition ykE := [v 3; v 9; v 17; pf xcc]. Definition ykS := [v 4; tm (cmp xpB xiB); tm (cmp xpC xiC); pf xtt].
Definition yus i := if Nat.eqb i 0 then xaB else xaC.
Definition ynn := nicef ygp ykE ykS [v 10] yus. Definition yns i := sidf ygp ykE ykS [v 10] yus i.
Definition ynt : Tm name := let c := post_ xcc xp in
  calc [(0, false, pre_ xup xaB); (1, false, assoc xup xeB xp); (2, true, c); (3, true, assoc xl xeC xp); (4, true, pre_ xl xaC)]
   [(2, 0, yns 0, (fun g s => path (g 1) [g 0]), rfl2 (yns 0)); (3, 5, yns 1, (fun g s => path (g 3) [g 4]), rfl2 (yns 1)); (0, 5, ynn, (fun g s => path (turn (s 0)) [g 2; s 1]), cvp c (yns 0) (yns 1))]
   (fun g s => s 2) (fun g s => path (turn (g 0)) [turn (g 1); g 2; g 3; g 4]).
Definition yKK := ctr ynt kat ynn xni_ xtt.
Definition yms := ygp ++ ykE ++ ykS ++ [v 10; v 21; v 22; yKK].
(* can ; p ≡ π *)
Definition ykc : eq_ (K := name) := eqn (push_ ygp) (v 4) (tm (cmp (recm ygp ykE) xp)) (recS ygp ykS) (sub_ (pf SFv) yms).
(* along the leg of E_B: leg ◃ (can ; p ≡ π) *)
Definition yl i := lgS ygp i.
Definition yat i := sub_ (PFt i) yms.
(* the cell of E_B → ι_B*L computed from can is the one of the rule *)
Definition yay i := let e := if Nat.eqb i 0 then xeB else xeC in let l := yl i in let c := mp (push_ ygp) (v 3) (recS ygp ykE) in
  path (turn (pre_ l ykc)) [turn (assoc l c xp); turn (post_ (turn (lkS ygp ykE i)) xp); yus i].
Definition yct i : Tm name := let l := yl i in let c := recm ygp ykE in let a := lkS ygp ykE i in
  calc [(0, true, lkS ygp ykS i); (1, false, yus i); (2, false, post_ a xp); (3, true, assoc l c xp)]
   [(4, 0, pre_ l ykc, (fun g s => path (turn (g 3)) [g 2; g 1; turn (g 0)]), yat i); (2, 3, post_ (turn a) xp, (fun g s => turn (g 2)), pstT a xp)]
   (fun g s => path (turn (s 0)) [turn (g 3); turn (s 1); g 1]) (fun g s => g 0).
Definition KA := ctx_of KAl.
Theorem KA_ok : ok_ctx name T KA. Proof. apply closed_sound. vmc. Qed.
Lemma yms_ok : ok_sub name T KA (list_sub yms) MS. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Theorem can_over_base : ok_tm name T KA (pf ykc) (eq_ty ykc). Proof. apply ctm_sound. vmc. Qed.
Theorem can_over_base_at : (ok_tm name T KA (yct 0) (eqt_ (yay 0) (lkS ygp ykS 0)) * ok_tm name T KA (yct 1) (eqt_ (yay 1) (lkS ygp ykS 1)))%type. Proof. split; apply ctm_sound; vmc. Qed.
Print Assumptions can_over_base. Print Assumptions can_over_base_at.
