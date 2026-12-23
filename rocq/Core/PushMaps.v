(* Maps out of a pushout, and a section over it.

   Let S = B ⊔_A C with j : A → B, k : A → C, ι_B, ι_C and the cell j ; ι_B ≡ k ; ι_C. For cones σ, τ
   with targets X, X′, a map h : X → X′ and cells f ; h ≡ f′, g ; h ≡ g′ that agree over A:
     [push_fuse]     [σ] ; h ≡ [τ]     (SFv)
     [push_section]  for x : P → S, points β, γ over ι_B, ι_C and j ; β ≡ k ; γ over the cell of S,
                     the map Φ : S → P of the cone has Φ ; x ≡ 1     (sig_) *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. A, B, C, j, k; X, f : B → X, g : C → X, c : j ; f ≡ k ; g *)
Definition SH := push_sig (K := name).
Definition srcF k := if Nat.eqb k 6 then v 1 else v 2.
(* the operation at k : F → X : from the raw component to σ_k ; h ≡ τ_k and back *)
Definition F_ k (ps sg ta hs : list (Tm name)) : eq_ := let F := nt ps (k - 5) in let m := k - 5 in let E0 := Brep.take k SH in let on := map (fun t => subst_tm t (list_sub (ps ++ sg))) (ones 5 SH k) in
  let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in let x := mp F (nt sg 0) (nt sg m) in
  eqn F (nt ta 0) (along n_st 5 E0 (into_tau 5 E0 (srcF k) 5) (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m)) (tm (cmp x h))
    (carried n_st n_cell 5 E0 (srcF k) 5 (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (nt sg m) on).
Definition uf_ k ps sg ta hs : eq_ := let F := nt ps (k - 5) in let c := F_ k ps sg ta hs in path (turn c) [eqn F (nt ta 0) (lhs c) (nt ta (k - 5)) (nt hs (k - 5))].
Definition rawf k ps sg ta hs (u : eq_) : Tm name := pf (path (F_ k ps sg ta hs) [u]).
(* the cell: j ; f_τ ≡ k ; g_τ from c ▹ h; σ with c at 8, τ 9–11, h 12–14 *)
Section RawF.
Context (ps sg ta hs : list (Tm name)).
Let A := nt ps 0. Let X := nt sg 0. Let X' := nt ta 0. Let h := mp X X' (nt hs 0).
Definition legf i := mp A (nt ps (S i)) (nt ps (3 + i)). (* j, k *)
Definition xf i := mp (nt ps (S i)) X (nt sg (S i)). Definition ce := eqn A X (tm (cmp (legf 0) (xf 0))) (tm (cmp (legf 1) (xf 1))) (nt sg 3).
Definition sidf (us : nat -> eq_ (K := name)) i : eq_ := path (assoc (legf i) (xf i) h) [pre_ (legf i) (us i)].
Definition nicef us : eq_ := let c := post_ ce h in let a := sidf us 0 in let b := sidf us 1 in
  eqn A X' (rhs a) (rhs b) (cv A X' (lhs c) (rhs c) (pf c) (rhs a) (pf a) (rhs b) (pf b)).
End RawF.
Definition usr ps sg ta hs i := uf_ (6 + i) ps sg ta hs.
Definition Cf := let n := nicef (Row 0 5) (Row 5 4) (Row 9 3) (Row 12 3) (usr (Row 0 5) (Row 5 4) (Row 9 3) (Row 12 3)) in eqv (raw_t 5 SH 8) (raw_c 5 SH 8) (pf n).
Definition onS := ones 5 SH 8. Definition onS9 := Row 0 9 ++ Row 5 3 ++ onS.
(* the usual cell at 1: x ; 1 ≡ x *)
Definition F_beta k := let E0 := Brep.take k SH in let q := 5 in let n := k in let m := k - 5 in
  former (n_st (mk_st s_nat_beta true 5 0)) (d_ctx E0 [] (d_ctx (extend E0 (arr star (srcF k) (v 5))) [] (d_sub (ids n) (d_ty (carried_C n_st 5 E0 (srcF k) 5) d_nil)))).
Definition uf1 k := let sg := Row 5 4 in let F := srcF k in let x := v k in let E0 := Brep.take k SH in let c := F_ k (Row 0 5) sg sg onS in let o := nt onS (k - 5) in
  let base := then_one n_cell F (v 5) (along n_st 5 E0 (into_tau 5 E0 F 5) (Row 0 k) (Row 5 (k - 5)) (ones 5 SH k) x) x (along_one n_st 5 E0 (into_tau 5 E0 F 5) (Row 0 k) x) in
  let x1 := comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1)) in let th := then_one n_cell (v 0) (v 1) (v 3) (v 2) (v 4) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 2); eqv (ob 0 1) (v 3) x1; eqv (eqv (ob 0 1) (v 3) x1) (v 5) th] (eqv (ob 0 1) x1 (v 2))
    (pf (path (turn (eqn (v 0) (v 1) (v 3) x1 (v 5))) [eqn (v 0) (v 1) (v 3) (v 2) (v 4)])) (pf (one_r (mpv 0 1 2)))
    [F; v 5; x; lhs c; o; pf c; F_beta k (list_sub (Row 0 k ++ [x; base]))].
Definition sidf1 A B j X f u hu := let D := [star; star; ob 0 1; star; ob 1 3; eqv (ob 1 3) (comp (v 1) (v 3) (v 4) (v 3) (one_ (v 3))) (v 4)] in let h := id_ (v 3) in let u' := eqn (v 1) (v 3) (comp (v 1) (v 3) (v 4) (v 3) (one_ (v 3))) (v 4) (v 5) in
  let jf := cmp (mpv 0 1 2) (mpv 1 3 4) in
  under (D ++ [eqv (eq_ty u') (v 5) (pf (one_r (mpv 1 3 4)))]) (eq_ty (one_r jf)) (pf (path (assoc (mpv 0 1 2) (mpv 1 3 4) h) [pre_ (mpv 0 1 2) u'])) (pf (one_r jf)) [A; B; j; X; f; u; hu].
Definition Dn1 : list (Ty name) := let o i := comp (v 0) (v 1) (v i) (v 1) (one_ (v 1)) in [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (o 2) (v 2); eqv (eqv (ob 0 1) (o 2) (v 2)) (v 5) (pf (one_r (mpv 0 1 2)));
  eqv (ob 0 1) (o 3) (v 3); eqv (eqv (ob 0 1) (o 3) (v 3)) (v 7) (pf (one_r (mpv 0 1 3)))].
Definition nic1 s := let o i := comp (v 0) (v 1) (v i) (v 1) (one_ (v 1)) in
  under Dn1 (eqv (ob 0 1) (v 2) (v 3)) (v 4) (cv (v 0) (v 1) (o 2) (o 3) (pf (post_ (eqvv 0 1 (v 2) (v 3) 4) (id_ (v 1)))) (v 2) (v 5) (v 3) (v 7)) s.
Definition Cf1 := subst_ty Cf (list_sub onS9).
Definition AS8 := match lookup SH 8 with Some A => A | None => star end.
Definition us1f := usr (Row 0 5) (Row 5 4) (Row 5 4) onS.
Definition ceS := ce (Row 0 5) (Row 5 4).
Definition baseS := let a := sidf (Row 0 5) (Row 5 4) (Row 5 4) onS us1f 0 in let b := sidf (Row 0 5) (Row 5 4) (Row 5 4) onS us1f 1 in
  let nb := kn_beta 5 (raw_head 5 SH 8 AS8) (Row 0 8 ++ [v 8]) in
  let n := nicef (Row 0 5) (Row 5 4) (Row 5 4) onS us1f in
  ctr nb (nic1 [v 0; v 5; lhs ceS; rhs ceS; v 8; pf a; sidf1 (v 0) (v 1) (v 3) (v 5) (v 6) (pf (us1f 0)) (uf1 6); pf b; sidf1 (v 0) (v 2) (v 4) (v 5) (v 7) (pf (us1f 1)) (uf1 7)])
    (eqn (v 0) (v 5) (lhs ceS) (rhs ceS) (lhs_of Cf1)) ceS n.
Definition RSg := former (n_st (mk_st s_nat true 5 0)) (over_frame (Brep.take 8 SH) AS8 Cf) (list_sub (Row 0 9 ++ Row 9 6 ++ [baseS])).
(* [σ] ; h ≡ [τ] *)
Definition push_ ps := at_head n_st s_form true 5 5 (sig_ix SH) (list_sub ps).
Definition recS ps sg := at_head n_st s_lift true 5 5 (sig_ix SH) (list_sub (ps ++ sg)).
Definition recm ps sg := mp (push_ ps) (nt sg 0) (recS ps sg).
Definition fusC := eqv (hom (push_ (Row 0 5)) (v 9)) (tm (cmp (recm (Row 0 5) (Row 5 4)) (mpv 5 9 13))) (recS (Row 0 5) (Row 9 4)).
Definition fus_ ps sg ta hs := eqn (push_ ps) (nt ta 0) (tm (cmp (recm ps sg) (mp (nt sg 0) (nt ta 0) (nt hs 0)))) (recS ps ta)
  (subst_tm (former (n_st (mk_st s_nat true 5 0)) (d_ctx SH [] (d_ty fusC d_nil)) (list_sub (Row 0 17 ++ [pf (one_r (recm (Row 0 5) (Row 5 4)))]))) (list_sub (ps ++ sg ++ ta ++ hs))).
(* the universal structure, the cells of a lift, and [υ] ≡ 1 *)
Definition upsS ps := map (fun j => at_head n_st (if Nat.eqb j 5 then s_form else s_gen) true 5 j (sig_ix SH) (list_sub ps)) (seq 5 4).
Definition lcS ps sg := map (fun j => at_head n_st (if Nat.eqb j 5 then s_lift else s_lift_cell) true 5 j (sig_ix SH) (list_sub (ps ++ sg))) (seq 5 4).
Definition lkS ps sg i := usr ps (upsS ps) sg (lcS ps sg) i.
Definition uniS ps := usual_unit_at n_st n_cell Kernel.bare_same Kernel.multimap true 5 5 (sig_ix SH) (list_sub ps).
(* the cell of a lift, in the usual form: nicef at the cells lkS is c *)
Definition lkcS ps sg := let us := lkS ps sg in let n := nicef ps (upsS ps) sg (lcS ps sg) us in let raw := subst_tm (lhs_of Cf) (list_sub (ps ++ upsS ps ++ firstn 3 sg ++ firstn 3 (lcS ps sg))) in
  let k y := eqn (from n) (to n) (lhs n) (rhs n) y in ctr (csy (k raw) n (subst_tm RSg (list_sub (ps ++ upsS ps ++ firstn 3 sg ++ firstn 3 (lcS ps sg))))) (nt (lcS ps sg) 3) n (k raw) (k (nt sg 3)).
Section PushMor.
Context (ps sg ta : list (Tm name)) (h : Tm name) (us : nat -> eq_ (K := name)) (KK : Tm name).
Definition hf := rawf 6 ps sg ta [h] (us 0). Definition hg := rawf 7 ps sg ta [h; hf] (us 1).
Definition hs3f := [h; hf; hg].
Definition u2f := usr ps sg ta hs3f.
Definition uof i := let c := F_ (6 + i) ps sg ta hs3f in let u := us i in
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 2); eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 3)) (pf (path (turn (eqvv 0 1 (v 4) (v 2) 5)) [path (eqvv 0 1 (v 4) (v 2) 5) [eqvv 0 1 (v 2) (v 3) 6]])) (v 6)
   [from u; to u; lhs u; rhs u; lhs c; pf c; pf u].
(* sidf as a function of the cell *)
Definition sidfc i := let A := nt ps 0 in let l := legf ps i in let x := xf ps sg i in let X := nt sg 0 in let X' := nt ta 0 in
  let D : list (Ty name) := [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 7); eqv (ob 1 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 7); eqv (eqv (ob 1 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 7)) (v 8) (v 9)] in
  let S i := path (assoc (mpv 0 1 2) (mpv 1 3 4) (mpv 3 5 6)) [pre_ (mpv 0 1 2) (eqvv 1 5 (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 7) i)] in
  under D (eq_ty (S 8)) (pf (S 8)) (pf (S 9)) [A; cod_ l; tm l; X; tm x; X'; h; nt ta (Datatypes.S i); pf (u2f i); pf (us i); uof i].
Definition hcf := let c := post_ (ce ps sg) (mp (nt sg 0) (nt ta 0) h) in let n1 := nicef ps sg ta hs3f u2f in let n2 := nicef ps sg ta hs3f us in let a := sidf ps sg ta hs3f in
  let k y := eqn (from n1) (to n1) (lhs n1) (rhs n1) y in let ar := list_sub (ps ++ sg ++ firstn 3 ta ++ hs3f) in
  let nn' := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (eqv (ob 0 1) (v 5) (v 7))
     (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
     [from c; to c; lhs c; rhs c; pf c; rhs (a us 0); pf (a us 0); rhs (a us 1); pf (a us 1); pf (a u2f 0); sidfc 0; pf (a u2f 1); sidfc 1] in
  let raw := subst_tm (lhs_of Cf) ar in ctr (subst_tm RSg ar) (ctr nn' KK n1 n2 (k (nt ta 3))) (k raw) n1 (k (nt ta 3)).
Definition Sfuse := fus_ ps sg ta (hs3f ++ [hcf]).
End PushMor.
Definition usv i := if Nat.eqb i 0 then eqn (v 1) (v 9) (comp (v 1) (v 5) (v 6) (v 9) (v 13)) (v 10) (v 14) else eqn (v 2) (v 9) (comp (v 2) (v 5) (v 7) (v 9) (v 13)) (v 11) (v 15).
Definition MS := let n := nicef (Row 0 5) (Row 5 4) (Row 9 4) [v 13] usv in fold_left (@extend name) [ob 5 9; eq_ty (usv 0); eq_ty (usv 1); eqv (eq_ty n) (pf n) (v 12)]
  (fold_left (@extend name) (map (fun i => match lookup SH (5 + i) with Some A => subst_ty A (list_sub (Row 0 5 ++ Row 9 4)) | None => star end) (seq 0 4)) SH).
Definition SFv := Sfuse (Row 0 5) (Row 5 4) (Row 9 4) (v 13) usv (v 16).
(* 2. The section *)
Definition ps_ := Row 0 5.
Definition Sp := push_ ps_. Definition uS := upsS ps_.
Definition iB := nt uS 1. Definition iC := nt uS 2.
Definition kA := v 0. Definition kB := v 1. Definition kC := v 2.
Definition Gs0 : Ctx name := ctx_of [star; star; star; ob 0 1; ob 0 2; star; ob 1 5; ob 2 5; hom (v 5) Sp].
Definition xm8 := mp (v 5) Sp (v 8).
Definition ub8 := eqn kB Sp iB (tm (cmp (mpv 1 5 6) xm8)) (v 9). Definition uc8 := eqn kC Sp iC (tm (cmp (mpv 2 5 7) xm8)) (v 10).
Definition kap8 := eqv (ob 0 5) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) (comp (v 0) (v 2) (v 4) (v 5) (v 7)).
Definition us9 := fun i => if Nat.eqb i 0 then turn ub8 else turn uc8.
Definition sg8 := [v 5; v 6; v 7; v 11].
Definition ni8 := nicef ps_ sg8 uS [v 8] us9.
Definition Gs := fold_left (@extend name) [eq_ty ub8; eq_ty uc8; kap8; eqv (eq_ty ni8) (pf ni8) (nt uS 3)] Gs0.
Definition Phi := recS ps_ sg8.
Definition Phx := cmp (recm ps_ sg8) xm8.
Definition sig1 := Sfuse ps_ sg8 uS (v 8) us9 (v 12).
Definition un1 := eqn Sp Sp (recS ps_ uS) (unit_ star Sp) (uniS ps_).
Definition sig_ := path sig1 [un1].
Theorem push_fuse : (ok_ctx name T MS * good MS SFv)%type.
Proof. split; [apply closed_sound|apply good_sound]; vmc. Qed.
Theorem push_section : (ok_ctx name T Gs * ok_tm name T Gs Phi (hom Sp (v 5)) * ok_tm name T Gs (pf sig_) (eqv (hom Sp Sp) (tm Phx) (unit_ star Sp)))%type.
Proof. repeat split; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.

Print Assumptions push_fuse. Print Assumptions push_section.
