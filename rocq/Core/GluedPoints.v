(* Maps on the pieces of a family over a glued base, as points of a last structure.

   Let S = B ⊔_A C, let p : E → S have the data of Fib(S), and let m : F → E. Over the pieces let there
   be f_B : E_{ι_B} → F and f_C : E_{ι_C} → F with f ; m ≡ up, and f_A over A with
   f_A ≡ b_j ; f_B and f_A ≡ b_k ; f_C that agree with the three cells to E (the context Kf).
   These are points of the structure Π of Core/PointLifts.v over ι_B, ι_C and j ; ι_B. This file has
   their lifts β, γ, a₀ ([lifts_ok]), and j ; β ≡ a₀ ≡ k ; γ with what these cells are over S
   ([rKK_ok]: along j and k, from [point_fuse] and [point_fuse_at]). The context kkD says what is
   used of them, and kkS says that j ; β ≡ k ; γ lies over the cell of S. Core/GluedSections.v draws
   the conclusion: a section E → F. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.OverIdentity Core.Retraction Core.PointMorphisms Core.PullLifts Core.PointTransport Core.PointLifts Core.PushMaps Core.FamilySections.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. The context: A, B, C, j, k, E, p, F, m, α, o; f_B, f_C, q_B, q_C; f_A, q_A and the two agreements; the rest of the data of Fib(S) *)
Definition gs := [v 5; Sp; v 6; v 7; v 8; v 9; v 10].
Definition xA := comp kA kB (v 3) Sp iB.
Definition glu : eq_ := eqn kA Sp xA (comp kA kC (v 4) Sp iC) (nt uS 3).
Definition hxB := raw_op 7 Psig 8 gs [kA; xA] [kB; iB] [v 3] Sp (rfl kA Sp xA).
Definition hxC := raw_op 7 Psig 8 gs [kA; xA] [kC; iC] [v 4] Sp glu.
Definition l_B := gs ++ [kA; xA; kB; iB; v 3; hxB]. Definition l_C := gs ++ [kA; xA; kC; iC; v 4; hxC].
Definition bmB := sm (bm g13) l_B. Definition bmC := sm (bm g13) l_C.
Definition lkB := se_ lkb l_B. Definition lkC := se_ lkb l_C.
Definition ExS W x := sub_ (Ex (v 7) (v 8)) (gs ++ [W; x]).
Definition mF := mp (v 7) (v 5) (v 8).
Definition fmS W x f := mp (ExS W x) (v 7) f. Definition qeS W x f q := eqn (ExS W x) (v 5) (tm (cmp (fmS W x f) mF)) (sub_ (tm (upm (v 7) (v 8))) (gs ++ [W; x])) q.
Definition K10 : Ctx name := ctx_of [star; star; star; ob 0 1; ob 0 2; star; hom (v 5) Sp; star; ob 7 5; hom (TT (v 5) Sp (v 6)) (v 5); subst_ty (match lookup Psig 6 with Some A => A | None => star end) (list_sub [v 5; Sp; v 6; v 7; v 8; v 9])].
Definition fB := fmS kB iB (v 11). Definition fC := fmS kC iC (v 12).
Definition qB := qeS kB iB (v 11) (v 13). Definition qC := qeS kC iC (v 12) (v 14).
Definition K14 := fold_left (@extend name) [hom (ExS kB iB) (v 7); hom (ExS kC iC) (v 7); eq_ty qB; eq_ty qC] K10.
Definition s_qA := qeS kA xA (v 15) (v 16).
Definition s_pB := eqn (ExS kA xA) (v 7) (v 15) (tm (cmp bmB fB)) (v 17). Definition s_pC := eqn (ExS kA xA) (v 7) (v 15) (tm (cmp bmC fC)) (v 19).
Definition omty lkx bmx (fx : map_ (K := name)) qx px := eqv (eq_ty lkx) (pf lkx) (pf (path (turn s_qA) [post_ px mF; assoc bmx fx mF; pre_ bmx qx])).
Definition K20 := fold_left (@extend name) [hom (ExS kA xA) (v 7); eq_ty s_qA; eq_ty s_pB; omty lkB bmB fB qB s_pB; eq_ty s_pC; omty lkC bmC fC qC s_pC] K14.
Definition fibt i := match lookup (fib n_st n_cell) i with Some A => subst_ty A (list_sub (firstn i [Sp; v 5; v 6; v 9; v 10; v 21; v 22; v 23; v 24])) | None => star end.
Definition Kf := fold_left (@extend name) [fibt 5; fibt 6; fibt 7; fibt 8] K20.
(* the squares along j and k of Core/PointTransport.v, as entries 25 to 28 *)
Definition Kg := fold_left (@extend name) [typ M3 13 l_B; typ M3 14 (l_B ++ [v 25]); typ M3 13 l_C; typ M3 14 (l_C ++ [v 27])] Kf.
Definition p_B := l_B ++ [v 25; v 26; v 15; v 11; v 16; v 13; v 17; v 18]. Definition p_C := l_C ++ [v 27; v 28; v 15; v 12; v 16; v 14; v 19; v 20].
(* 2. The three points, and their lifts *)
Definition sgA := map (fun t => sub_ t (gs ++ [kA; xA; v 15; v 16])) pt.
Definition sgB := map (fun t => sub_ t (gs ++ [kB; iB; v 11; v 13])) pt.
Definition sgC := map (fun t => sub_ t (gs ++ [kC; iC; v 12; v 14])) pt.
Definition PiS := sub_ PP gs. Definition gQ := gPi gs.
Definition beta_ := lft 7 Psig gs sgB. Definition gam_ := lft 7 Psig gs sgC. Definition a0_ := lft 7 Psig gs sgA.
Definition us8 sg ta hs := usual_op 7 Psig 8 gs sg ta hs Sp.
Definition lkk sg := lk 7 Psig gs sg 8 Sp.
Definition FB := sub_ FU p_B. Definition FC := sub_ FU p_C. Definition FBx := sub_ FA p_B. Definition FCx := sub_ FA p_C.
(* 3. j ; β ≡ a₀ ≡ k ; γ lies over the cell of S. A, B, C, S, Π, j, k, β, γ, x, ι_B, ι_C, the cell of S, ι_B ≡ β ; x, ι_C ≡ γ ; x, a₀, …, and the two cells with what they are after x *)
Definition kj := mpv 0 1 5. Definition kk := mpv 0 2 6. Definition kb := mpv 1 4 7. Definition kg := mpv 2 4 8. Definition kx := mpv 4 3 9.
Definition kiB := mpv 1 3 10. Definition kiC := mpv 2 3 11. Definition ka := mpv 0 4 15.
Definition kji := tm (cmp kj kiB). Definition kki := tm (cmp kk kiC).
Definition kG := eqvv 0 3 kji kki 12. Definition klb := eqvv 1 3 (v 10) (tm (cmp kb kx)) 13. Definition klg := eqvv 2 3 (v 11) (tm (cmp kg kx)) 14.
Definition kl0 := eqvv 0 3 kji (tm (cmp ka kx)) 16.
Definition kFB := eqvv 0 4 (tm (cmp kj kb)) (v 15) 17. Definition kFC := eqvv 0 4 (tm (cmp kk kg)) (v 15) 18.
Definition kuB := eqvv 0 3 kji kji 19. Definition kuC := eqvv 0 3 kji kki 21. Definition kref := rfl (v 0) (v 3) kji.
Definition ksB u := path (assoc kj kb kx) [pre_ kj (turn klb); turn u; kl0]. Definition ksC u := path (assoc kk kg kx) [pre_ kk (turn klg); turn u; kl0].
Definition kkD : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 0 2; ob 1 4; ob 2 4; ob 4 3; ob 1 3; ob 2 3; eq_ty kG; eq_ty klb; eq_ty klg; ob 0 4; eq_ty kl0; eq_ty kFB; eq_ty kFC;
    eq_ty kuB; eqv (eq_ty kuB) (pf kuB) (pf kref); eq_ty kuC; eqv (eq_ty kuC) (pf kuC) (pf kG);
    eqv (eq_ty (ksB kuB)) (pf (post_ kFB kx)) (pf (ksB kuB)); eqv (eq_ty (ksC kuC)) (pf (post_ kFC kx)) (pf (ksC kuC))].
Definition kap := path kFB [turn kFC].
Definition kkN := nicef [v 0; v 1; v 2; v 5; v 6] [v 4; v 7; v 8; pf kap] [v 3; v 10; v 11; v 12] [v 9] (fun i => if Nat.eqb i 0 then turn klb else turn klg).
(* u′ ≡ u in M · u′⁻¹ · Q *)
Definition chg (M u' u Q : eq_ (K := name)) r := let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 4); ob 0 1; eqv (ob 0 1) (v 3) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 4 8) [turn (e 3 4 i); e 3 9 10]) in
  under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [from u; to u; lhs M; lhs u; rhs u; pf u'; pf u; r; pf M; rhs Q; pf Q].
Definition cvc (c c' a b : eq_ (K := name)) r := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); ob 0 1; eqv (ob 0 1) (v 2) (v 7); ob 0 1; eqv (ob 0 1) (v 3) (v 9)] (eqv (ob 0 1) (v 7) (v 9))
  (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) (v 9) (v 10)) (cv (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) (v 10)) [from c; to c; lhs c; rhs c; pf c; pf c'; r; rhs a; pf a; rhs b; pf b].
Definition cve (c a b : eq_ (K := name)) := eqn (from c) (to c) (rhs a) (rhs b) (cv (from c) (to c) (lhs c) (rhs c) (pf c) (rhs a) (pf a) (rhs b) (pf b)).
Definition kA1 := assoc kj kb kx. Definition kP1 := pre_ kj (turn klb). Definition kA2 := assoc kk kg kx. Definition kP2 := pre_ kk (turn klg).
Definition kpa := path kA1 [kP1]. Definition kpb := path kA2 [kP2].
Definition kc := post_ kap kx. Definition kc1 := path (post_ kFB kx) [turn (post_ kFC kx)]. Definition kc2 := path (ksB kref) [turn (ksC kG)].
Definition kqB := ctr (v 23) (chg kpa kuB kref kl0 (v 20)) (post_ kFB kx) (ksB kuB) (ksB kref).
Definition kqC := ctr (v 24) (chg kpb kuC kG kl0 (v 22)) (post_ kFC kx) (ksC kuC) (ksC kG).
Definition kr := ctr (postpath kFB kFC kx) (cong2 (post_ kFB kx) (ksB kref) (post_ kFC kx) (ksC kG) kqB kqC) kc kc1 kc2.
Definition kF (g : list (eq_ (K := name))) := cve (path (path (ne g 0) [ne g 1; turn (rfl (from (ne g 2)) (to (ne g 2)) (lhs (ne g 2))); ne g 5]) [turn (path (ne g 4) [ne g 3; turn (ne g 2); ne g 5])]) (path (ne g 0) [ne g 1]) (path (ne g 4) [ne g 3]).
Definition kfin := rebrk1 [(true, kA1); (true, kP1); (true, kG); (false, kP2); (false, kA2)] 2 kl0 kF (fun g => ne g 2).
Definition kkS := ctr (cvc kc kc2 kpa kpb kr) kfin kkN (cve kc2 kpa kpb) kG.
Definition rKK := [kA; kB; kC; Sp; PiS; v 3; v 4; beta_; gam_; gQ 8; iB; iC; pf glu; pf (lkk sgB); pf (lkk sgC); a0_; pf (lkk sgA); FB; FC;
  pf (us8 sgA sgB [v 3; hxB]); uo 7 Psig 8 gs sgA sgB [v 3; hxB] Sp (rfl kA Sp xA); pf (us8 sgA sgC [v 4; hxC]); uo 7 Psig 8 gs sgA sgC [v 4; hxC] Sp glu; FBx; FCx].
Lemma Kf_ok : ok_ctx name T Kf. Proof. apply closed_sound. vmc. Qed.
Lemma Kg_ok : ok_ctx name T Kg. Proof. apply closed_sound. vmc. Qed.
Lemma p_B_ok : ok_sub name T Kg (list_sub p_B) M3. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma p_C_ok : ok_sub name T Kg (list_sub p_C) M3. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma kkD_ok : ok_ctx name T (ctx_of kkD). Proof. apply closed_sound. vmc. Qed.
(* the lift of a point and its cell over S, at the generic point *)
Definition pg := Row 7 4.
Definition lft_ty := hom (v 7) PP. Definition lkg := lk 7 Psig gP pg 8 (v 1).
Lemma point_lift : (ok_tm name T Psig (lft 7 Psig gP pg) lft_ty * ok_tm name T Psig (pf lkg) (eq_ty lkg))%type. Proof. split; apply ctm_sound; vmc. Qed.
Lemma sgA_ok : ok_sub name T Kg (list_sub (gs ++ sgA)) Psig. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma sgB_ok : ok_sub name T Kg (list_sub (gs ++ sgB)) Psig. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma sgC_ok : ok_sub name T Kg (list_sub (gs ++ sgC)) Psig. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma to_point sg W x : ok_sub name T Kg (list_sub (gs ++ sg)) Psig -> same_tm (sub_ (lft 7 Psig gP pg) (gs ++ sg)) (lft 7 Psig gs sg) = true -> same_tm (sub_ (pf lkg) (gs ++ sg)) (pf (lkk sg)) = true ->
  same_ty (subst_ty lft_ty (list_sub (gs ++ sg))) (hom W PiS) = true -> same_ty (subst_ty (eq_ty lkg) (list_sub (gs ++ sg))) (eqv (hom W Sp) x (comp W PiS (lft 7 Psig gs sg) Sp (gQ 8))) = true ->
  (ok_tm name T Kg (lft 7 Psig gs sg) (hom W PiS) * ok_tm name T Kg (pf (lkk sg)) (eqv (hom W Sp) x (comp W PiS (lft 7 Psig gs sg) Sp (gQ 8))))%type.
Proof.
  intros o a b c d. apply same_tm_eq in a, b. destruct point_lift as [l k]. split.
  - rewrite <- a. exact (put _ _ _ _ _ _ Psig_ok o l c).
  - rewrite <- b. exact (put _ _ _ _ _ _ Psig_ok o k d).
Qed.
Lemma lifts_ok :
  (ok_tm name T Kg a0_ (hom kA PiS) * ok_tm name T Kg (pf (lkk sgA)) (eqv (hom kA Sp) xA (comp kA PiS a0_ Sp (gQ 8))) *
   (ok_tm name T Kg beta_ (hom kB PiS) * ok_tm name T Kg (pf (lkk sgB)) (eqv (hom kB Sp) iB (comp kB PiS beta_ Sp (gQ 8)))) *
   (ok_tm name T Kg gam_ (hom kC PiS) * ok_tm name T Kg (pf (lkk sgC)) (eqv (hom kC Sp) iC (comp kC PiS gam_ Sp (gQ 8)))))%type.
Proof. split; [split|]; [apply (to_point sgA _ _ sgA_ok)|apply (to_point sgB _ _ sgB_ok)|apply (to_point sgC _ _ sgC_ok)]; vmc. Qed.
Lemma rKK_ok : ok_sub name T Kg (list_sub rKK) (ctx_of kkD).
Proof.
  destruct lifts_ok as [[[a a'] [b b']] [c c']].
  apply (args_known _ _ [7; 8; 13; 14; 15; 16; 17; 18; 23; 24]); [vmc|]. refine (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, tt)))))))))).
  - refine (ok_as _ _ _ _ b _). vmc.
  - refine (ok_as _ _ _ _ c _). vmc.
  - refine (ok_as _ _ _ _ b' _). vmc.
  - refine (ok_as _ _ _ _ c' _). vmc.
  - refine (ok_as _ _ _ _ a _). vmc.
  - refine (ok_as _ _ _ _ a' _). vmc.
  - refine (put _ _ _ _ _ _ M3_ok p_B_ok point_fuse _). vmc.
  - refine (put _ _ _ _ _ _ M3_ok p_C_ok point_fuse _). vmc.
  - refine (put _ _ _ _ _ _ M3_ok p_B_ok point_fuse_at _). vmc.
  - refine (put _ _ _ _ _ _ M3_ok p_C_ok point_fuse_at _). vmc.
Qed.

Print Assumptions lifts_ok. Print Assumptions rKK_ok.
