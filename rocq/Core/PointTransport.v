(* The transport of a fibration along a varying point of the base, and the base change.

   Let p : E → S have a transport α : E ↓ S → E with o : α ; p ≡ cod. For x : W → S there are E ↓ x,
   S(x) : E ↓ x → E ↓ S, the transport S(x) ; α : E ↓ x → E, the base change E_x, and the comparison
   r_x : E ↓ x → E_x with r_x ; up ≡ S(x) ; α and r_x ; down ≡ cod. For h : W → W′ and
   h_x : x ≡ h ; x′ there are S(h) : E ↓ x → E ↓ x′ and b_h : E_x → E_x′.
     [transport_natural]   S(x) ; α ≡ S(h) ; S(x′) ; α and cod ; h ≡ S(h) ; cod, over S   (TR, CD, ZN)
     [square]              r_x ; b_h ≡ S(h) ; r_x′, and what this cell is after up   (SQt, SUt)
   The context M2 has E, S, p, F, m : F → E, α, o, then W, x, W′, x′, h, h_x. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Definition Cx E S p W x := ext_head n_st true E S p W x.
Definition cxg E S p W x i := at_head n_st s_gen false 5 i (sig_ix (ext_sig (K := name) true)) (list_sub [E; S; p; W; x]).
Definition cpr E S p W x := cxg E S p W x 6. Definition ccd E S p W x := cxg E S p W x 7. Definition cun E S p W x := cxg E S p W x 8.
Definition into_T E S p V y b r := last_lift n_st 3 comma_sig [E; S; p] [V; y; b; r].
Definition Sx E S p W x := into_T E S p (Cx E S p W x) (cpr E S p W x) (comp (Cx E S p W x) W (ccd E S p W x) S x) (cun E S p W x).
Definition TT E S p := comma n_st E S p.
Definition tr E S p W x al := let C := Cx E S p W x in comp C (TT E S p) (Sx E S p W x) E al.
(* E, S, p, F, m, α, o : α ; p ≡ cod; then W, x : W → S, e : E ↓ x → F, u : e ; m ≡ S(x) ; α *)
Definition Psig : Ctx name := ctx_of [star; star; ob 0 1; star; ob 3 0; hom (TT (v 0) (v 1) (v 2)) (v 0);
  (let T := TT (v 0) (v 1) (v 2) in eqv (hom T (v 1)) (comp T (v 0) (v 5) (v 1) (v 2)) (cod n_st (v 0) (v 1) (v 2)));
  star; ob 7 1; hom (Cx (v 0) (v 1) (v 2) (v 7) (v 8)) (v 3);
  eqv (hom (Cx (v 0) (v 1) (v 2) (v 7) (v 8)) (v 0)) (comp (Cx (v 0) (v 1) (v 2) (v 7) (v 8)) (v 3) (v 9) (v 0) (v 4)) (tr (v 0) (v 1) (v 2) (v 7) (v 8) (v 5))].
Definition gP := Row 0 7.
Definition Pall g := last_all n_st 7 Psig g.
Definition PP := nth 0 (Pall gP) (v 0).
Definition E2 := Brep.take 9 Psig.
Definition M2 := ncx n_st n_cell Kernel.bare_same Kernel.multimap 7 E2 9.
Definition nat2 (C : Ty name) (l : list (Tm name)) := former (n_st (mk_st s_nat true 7 0)) (d_ctx E2 [] (d_ty C d_nil)) (list_sub l).
Definition bet2 (C : Ty name) (l : list (Tm name)) := former (n_st (mk_st s_nat_beta true 7 0)) (d_ctx E2 [] (d_ty C d_nil)) (list_sub l).
Definition CX W x := Cx (v 0) (v 1) (v 2) W x.
Definition ccod W x := ccd (v 0) (v 1) (v 2) W x. Definition trx W x := tr (v 0) (v 1) (v 2) W x (v 5).
Definition ShC := hom (CX (v 7) (v 8)) (CX (v 9) (v 10)).
Definition one_ a : Tm name := unit_ star a.
Definition Sh (l : list (Tm name)) := nat2 ShC (l ++ [one_ (CX (nt l 7) (nt l 8))]).
Definition g13 := Row 0 13. Definition on2 := Row 0 9 ++ [v 7; v 8] ++ ones 7 E2 9.
Definition S1b := bet2 ShC (Row 0 9 ++ [one_ (CX (v 7) (v 8))]).
Definition cx1 := CX (v 7) (v 8). Definition cx2 := CX (v 9) (v 10).
(* 1. S(h), and the transport and cod along it. f ≡ S(1) ; f *)
Definition after1 (A B s1 b f : Tm name) := under [star; star; ob 0 0; eqv (ob 0 0) (v 2) (one_ (v 0)); ob 0 1] (ob 0 1) (v 4) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) [A; B; s1; b; f].
Definition TRC := eqv (hom cx1 (v 0)) (trx (v 7) (v 8)) (comp cx1 cx2 (Sh g13) (v 0) (trx (v 9) (v 10))).
Definition trb := after1 cx1 (v 0) (Sh on2) S1b (trx (v 7) (v 8)).
Definition TR l := nat2 TRC (l ++ [subst_tm trb (list_sub (firstn 9 l))]).
(* cod_x ; h ≡ S(h) ; cod_x′ *)
Definition CDC := eqv (hom cx1 (v 9)) (comp cx1 (v 7) (ccod (v 7) (v 8)) (v 9) (v 11)) (comp cx1 cx2 (Sh g13) (v 9) (ccod (v 9) (v 10))).
Definition cdb := under [star; star; ob 0 0; eqv (ob 0 0) (v 2) (one_ (v 0)); ob 0 1] (ob 0 1) (comp (v 0) (v 1) (v 4) (v 1) (one_ (v 1))) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) [cx1; v 7; Sh on2; S1b; ccod (v 7) (v 8)].
Definition CD l := nat2 CDC (l ++ [subst_tm cdb (list_sub (firstn 9 l))]).
(* 2. The transport lies over x: S(x) ; α ; p ≡ cod_x ; x, natural in (W, x) *)
Definition T3 := TT (v 0) (v 1) (v 2). Definition ps3 := Row 0 3.
Definition argx W x := let C := CX W x in [C; cpr (v 0) (v 1) (v 2) W x; comp C W (ccod W x) (v 1) x; cun (v 0) (v 1) (v 2) W x].
Definition Sxm W x := mp (CX W x) T3 (Sx (v 0) (v 1) (v 2) W x).
Definition trm W x := mp (CX W x) (v 0) (trx W x). Definition pm := mp (v 0) (v 1) (v 2).
Definition codm W x := mp (CX W x) W (ccod W x). Definition xm W x := mp W (v 1) x.
Definition oeq := eqn T3 (v 1) (comp T3 (v 0) (v 5) (v 1) (v 2)) (cod n_st (v 0) (v 1) (v 2)) (v 6).
Definition zx W x : eq_ := path (assoc (Sxm W x) (mp T3 (v 0) (v 5)) pm) [pre_ (Sxm W x) oeq; turn (lk 3 comma_sig ps3 (argx W x) 5 (v 1))].
Definition TRm l := eqn cx1 (v 0) (trx (v 7) (v 8)) (comp cx1 cx2 (Sh l) (v 0) (trx (nt l 9) (nt l 10))) (TR l).
Section Zn.
Context (l : list (Tm name)). (* 13 entries: params, W, x, W', x', h, hx *)
Let W := nt l 7. Let x := nt l 8. Let W' := nt l 9. Let x' := nt l 10. Let h := nt l 11.
Let C := CX W x. Let C' := CX W' x'.
Definition Shm := mp C C' (Sh l).
Definition xh : eq_ := usual_op 7 Psig 8 (Row 0 7) [W; x] [W'; x'] (skipn 11 l) (v 1).
Definition za : eq_ := side (v 0) (v 1) (v 2) Shm (eqn C (v 0) (trx W x) (comp C C' (Sh l) (v 0) (trx W' x')) (TR l)) (trm W' x').
Definition cde : eq_ := eqn C W' (comp C W (ccod W x) W' h) (comp C C' (Sh l) W' (ccod W' x')) (CD l).
Definition zb : eq_ := path (pre_ (codm W x) xh) [turn (assoc (codm W x) (mp W W' h) (xm W' x')); post_ cde (xm W' x'); assoc Shm (codm W' x') (xm W' x')].
Definition ZNC := let z := zx W x in let z' := zx W' x' in
  eqv (eqv (hom C (v 1)) (rhs za) (rhs zb)) (cv C (v 1) (lhs z) (rhs z) (pf z) (rhs za) (pf za) (rhs zb) (pf zb)) (BU C C' (Sh l) (v 1) (lhs z') (rhs z') (pf z')).
End Zn.
Definition s1f A B f := comp A A (v 2) B f.
Definition aft A B f := after1 A B (v 2) (v 3) f. (* over W, –, s1, s1 ≡ 1 *)
Definition Dq (l : list (Ty name)) : list (Ty name) := [star; star; ob 0 0; eqv (ob 0 0) (v 2) (one_ (v 0))] ++ l.
Definition sty f := eqv (ob 0 1) f (s1f (v 0) (v 1) f).
Definition Dz := Dq [ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); sty (v 4); eqv (sty (v 4)) (v 7) (aft (v 0) (v 1) (v 4)); sty (v 5); eqv (sty (v 5)) (v 9) (aft (v 0) (v 1) (v 5))].
Definition zgen s := under Dz (eqv (ob 0 1) (s1f (v 0) (v 1) (v 4)) (s1f (v 0) (v 1) (v 5))) (cv (v 0) (v 1) (v 4) (v 5) (v 6) (s1f (v 0) (v 1) (v 4)) (v 7) (s1f (v 0) (v 1) (v 5)) (v 9)) (BU (v 0) (v 0) (v 2) (v 1) (v 4) (v 5) (v 6)) s.
(* W, E, s1, sb, e, S, p, u : e ≡ s1 ; e *)
Definition ha s := let D := Dq [ob 0 1; star; ob 1 5; sty (v 4); eqv (sty (v 4)) (v 7) (aft (v 0) (v 1) (v 4))] in let ep := comp (v 0) (v 1) (v 4) (v 5) (v 6) in
  under D (eqv (ob 0 5) ep (s1f (v 0) (v 5) ep)) (pf (side (v 1) (v 5) (v 6) (mp (v 0) (v 0) (v 2)) (eqn (v 0) (v 1) (v 4) (s1f (v 0) (v 1) (v 4)) (v 7)) (mp (v 0) (v 1) (v 4)))) (aft (v 0) (v 5) ep) s.
(* C, W, s1, sb, c, S, x, u : x ≡ 1 ; x, k : c ; 1 ≡ s1 ; c *)
Definition hb := let D := Dq [ob 0 1; star; ob 1 5; eqv (ob 1 5) (v 6) (opP (v 1) (mp (v 1) (v 5) (v 6))); eqv (eqv (ob 1 5) (v 6) (opP (v 1) (mp (v 1) (v 5) (v 6)))) (v 7) (pf (turn (one_l (mp (v 1) (v 5) (v 6)))));
     eqv (ob 0 1) (comp (v 0) (v 1) (v 4) (v 1) (one_ (v 1))) (s1f (v 0) (v 1) (v 4));
     eqv (eqv (ob 0 1) (comp (v 0) (v 1) (v 4) (v 1) (one_ (v 1))) (s1f (v 0) (v 1) (v 4))) (v 9) (under [star; star; ob 0 0; eqv (ob 0 0) (v 2) (one_ (v 0)); ob 0 1] (ob 0 1) (comp (v 0) (v 1) (v 4) (v 1) (one_ (v 1))) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) (Row 0 5))] in
  let c := mp (v 0) (v 1) (v 4) in let x := mp (v 1) (v 5) (v 6) in let s := mp (v 0) (v 0) (v 2) in let cx := comp (v 0) (v 1) (v 4) (v 5) (v 6) in fun args =>
  under D (eqv (ob 0 5) cx (s1f (v 0) (v 5) cx)) (pf (path (pre_ c (eqn (v 1) (v 5) (v 6) (opP (v 1) x) (v 7))) [turn (assoc c (id_ (v 1)) x); post_ (eqn (v 0) (v 1) (comp (v 0) (v 1) (v 4) (v 1) (one_ (v 1))) (s1f (v 0) (v 1) (v 4)) (v 9)) x; assoc s c x])) (aft (v 0) (v 5) cx) args.
Definition s13 := on2.
Definition znb := let z := zx (v 7) (v 8) in let s := Sh s13 in
  zgen [cx1; v 1; s; S1b; lhs z; rhs z; pf z; pf (za s13); ha [cx1; v 0; s; S1b; trx (v 7) (v 8); v 1; v 2; TR s13; bet2 TRC (Row 0 9 ++ [trb])];
   pf (zb s13); hb [cx1; v 7; s; S1b; ccod (v 7) (v 8); v 1; v 8; pf (xh s13); usual_one 7 Psig 8 (Row 0 7) [v 7; v 8] (v 1); CD s13; bet2 CDC (Row 0 9 ++ [cdb])] ].
Definition ZN l := nat2 (ZNC g13) (l ++ [subst_tm znb (list_sub (firstn 9 l))]).
(* 3. r_x : E ↓ x → E_x, for the base change E_x, and b_h : E_x → E_x′; r_x ; b_h ≡ S(h) ; r_x′ *)
Definition ps5 W x := [v 0; v 1; v 2; W; x].
Definition Ex W x := Uo 5 PS (ps5 W x).
Definition upm W x := mp (Ex W x) (v 0) (gen5 (ps5 W x) 6). Definition dnm W x := mp (Ex W x) W (gen5 (ps5 W x) 7).
Definition pcell W x := ceqc (ps5 W x) (last_all n_st 5 PS (ps5 W x)).
Definition ra W x := [CX W x; trx W x; ccod W x; pf (zx W x)].
Definition rm W x := mp (CX W x) (Ex W x) (lft 5 PS (ps5 W x) (ra W x)).
Definition r_up W x := lk 5 PS (ps5 W x) (ra W x) 6 (v 0). Definition r_dn W x := lk 5 PS (ps5 W x) (ra W x) 7 W.
Section Sq.
Context (l : list (Tm name)).
Let W := nt l 7. Let x := nt l 8. Let W' := nt l 9. Let x' := nt l 10. Let hm := mp W W' (nt l 11).
Let ps := ps5 W' x'.
Definition ba := [Ex W x; tm (upm W x); tm (cmp (dnm W x) hm); pf (path (pcell W x) [pre_ (dnm W x) (xh l); turn (assoc (dnm W x) hm (xm W' x'))])].
Definition bm := mp (Ex W x) (Ex W' x') (lft 5 PS ps ba).
Definition mid_a := [CX W x; trx W x; tm (cmp (codm W x) hm); pf (path (zx W x) [pre_ (codm W x) (xh l); turn (assoc (codm W x) hm (xm W' x'))])].
Definition ux1 := path (post_ (r_dn W x) hm) [assoc (rm W x) (dnm W x) hm].
Definition a1 := se ps mid_a ba (tm (rm W x)) (r_up W x). Definition b1 := sx ps mid_a ba (tm (rm W x)) ux1. Definition q1 := buq (rm W x) (ceqc ps ba).
Definition a2 := se ps mid_a (ra W' x') (Sh l) (TRm l). Definition b2 := sx ps mid_a (ra W' x') (Sh l) (cde l). Definition q2 := buq (Shm l) (zx W' x').
End Sq.
Definition Dq1 : list (Ty name) := [star; star; star; ob 0 2; ob 2 1; star; ob 2 5; ob 5 1; eqv (ob 2 1) (v 4) (comp (v 2) (v 5) (v 6) (v 1) (v 7)); star; ob 5 9; ob 9 1; eqv (ob 5 1) (v 7) (comp (v 5) (v 9) (v 10) (v 1) (v 11));
  ob 0 5; eqv (ob 0 5) (v 13) (comp (v 0) (v 2) (v 3) (v 5) (v 6)); ob 0 1; eqv (ob 0 1) (v 15) (comp (v 0) (v 5) (v 13) (v 1) (v 7))].
Definition q1f := let r := mpv 0 2 3 in let d := mpv 2 5 6 in let x := mpv 5 1 7 in let h := mpv 5 9 10 in let x' := mpv 9 1 11 in let c := mpv 0 5 13 in
  let pc := eqvv 2 1 (v 4) (tm (cmp d x)) 8 in let xh := eqvv 5 1 (v 7) (tm (cmp h x')) 12 in let ud := eqvv 0 5 (v 13) (tm (cmp r d)) 14 in let zx := eqvv 0 1 (v 15) (tm (cmp c x)) 16 in
  (path zx [path (post_ ud x) [assoc r d x]; turn (buq r pc)],
   path (path zx [pre_ c xh; turn (assoc c h x')]) [path (post_ (path (post_ ud h) [assoc r d h]) x') [assoc r (cmp d h) x']; turn (buq r (path pc [pre_ d xh; turn (assoc d h x')]))]).
Definition agree1 l := let W := nt l 7 in let x := nt l 8 in let W' := nt l 9 in let x' := nt l 10 in let ps := ps5 W' x' in
  let A := lift_agree (ps5 W x) (ra W x) in let q := pcell W x in
  let c := under Dq1 (eq_ty (fst q1f)) (pf (fst q1f)) (pf (snd q1f)) [CX W x; v 1; Ex W x; tm (rm W x); lhs q; W; tm (dnm W x); x; pf q; W'; nt l 11; x'; pf (xh l); ccod W x; pf (r_dn W x); lhs (zx W x); pf (zx W x)] in
  let a := a1 l in let m := subst_tm (pf (fst q1f)) (list_sub [CX W x; v 1; Ex W x; tm (rm W x); lhs q; W; tm (dnm W x); x; pf q; W'; nt l 11; x'; pf (xh l); ccod W x; pf (r_dn W x); lhs (zx W x); pf (zx W x)]) in
  let k y := eqn (from a) (to a) (lhs a) (rhs a) y in
  unsolve (l4 (ceqc ps (mid_a l)) a (b1 l) (q1 l) ++ [ctr A c a (k m) (k (solved (ceqc ps (mid_a l)) a (b1 l) (q1 l)))]).
(* a chain of cells between maps C → S, bracketed in two ways *)
Definition Dch : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); ob 0 1; eqv (ob 0 1) (v 7) (v 9); ob 0 1; eqv (ob 0 1) (v 9) (v 11); ob 0 1; eqv (ob 0 1) (v 13) (v 11)].
Definition rebr (e1 e2 e3 e4 e5 q : eq_ (K := name)) := let E i j k := eqvv 0 1 (v i) (v j) k in
  let f1 := E 2 3 4 in let f2 := E 3 5 6 in let f3 := E 5 7 8 in let f4 := E 7 9 10 in let f5 := E 9 11 12 in let g := E 13 11 14 in
  under Dch (eqv (ob 0 1) (v 2) (v 13)) (pf (path f1 [path f2 [f3; f4; f5]; turn g])) (pf (path (path f1 [f2; f3]) [path f4 [f5]; turn g]))
   [from e1; to e1; lhs e1; rhs e1; pf e1; rhs e2; pf e2; rhs e3; pf e3; rhs e4; pf e4; rhs e5; pf e5; lhs q; pf q].
Definition agree2 l := let W := nt l 7 in let x := nt l 8 in let W' := nt l 9 in let x' := nt l 10 in let ps := ps5 W' x' in let hm := mp W W' (nt l 11) in
  let c := ceqc ps (mid_a l) in let a := a2 l in let A := solve (l4 (zx W x) (za l) (zb l) (q2 l) ++ [ZN l]) in
  let e2 := pre_ (codm W x) (xh l) in let e3 := turn (assoc (codm W x) hm (xm W' x')) in let e4 := post_ (cde l) (xm W' x') in let e5 := assoc (Shm l) (codm W' x') (xm W' x') in
  let k y := eqn (from a) (to a) (lhs a) (rhs a) y in
  unsolve (l4 c a (b2 l) (q2 l) ++ [ctr A (rebr (zx W x) e2 e3 e4 e5 (q2 l)) a (k (solved (zx W x) (za l) (zb l) (q2 l))) (k (solved c a (b2 l) (q2 l)))]).

(* fused cells as entries 13–16 *)
Definition ups := upm (v 9) (v 10).
Definition psx := ps5 (v 9) (v 10).
Definition Lmid := lft 5 PS psx (mid_a g13).
Definition T1 := eqv (hom cx1 (Ex (v 9) (v 10))) (tm (cmp (rm (v 7) (v 8)) (bm g13))) Lmid.
Definition T2 := eqv (hom cx1 (Ex (v 9) (v 10))) (tm (cmp (Shm g13) (rm (v 9) (v 10)))) Lmid.
Definition fv1 := eqn cx1 (Ex (v 9) (v 10)) (tm (cmp (rm (v 7) (v 8)) (bm g13))) Lmid (v 13).
Definition fv2 := eqn cx1 (Ex (v 9) (v 10)) (tm (cmp (Shm g13) (rm (v 9) (v 10)))) Lmid (v 14).
Definition fub1 := pf_at' psx (mid_a g13) (ba g13) (tm (rm (v 7) (v 8))) (r_up (v 7) (v 8)) 6.
Definition fub2 := pf_at' psx (mid_a g13) (ra (v 9) (v 10)) (Sh g13) (TRm g13) 6.
Definition U1 := let e := post_ fv1 ups in eqv (eq_ty e) (pf e) (pf fub1).
Definition U2 := let e := post_ fv2 ups in eqv (eq_ty e) (pf e) (pf fub2).
Definition M2a := extend (extend (extend (extend M2 T1) T2) U1) U2.
Definition SQv := path fv1 [turn fv2].
Definition lkb := lk 5 PS psx (ba g13) 6 (v 0).
Definition sqf := path (assoc (rm (v 7) (v 8)) (bm g13) ups) [pre_ (rm (v 7) (v 8)) (turn lkb); turn (r_up (v 7) (v 8)); TRm g13; turn (pre_ (Shm g13) (turn (r_up (v 9) (v 10)))); turn (assoc (Shm g13) (rm (v 9) (v 10)) ups)].
Definition last_ es L := rebrk1 es 3 L (fun g => path (path (path (ne g 0) [ne g 1]) [turn (ne g 2); ne g 6]) [turn (path (path (ne g 5) [ne g 4]) [turn (ne g 3); ne g 6])])
  (fun g => path (ne g 0) [ne g 1; turn (ne g 2); ne g 3; turn (ne g 4); turn (ne g 5)]).
Definition SUv := let p1 := post_ fv1 ups in let p2 := post_ fv2 ups in let r1 := rm (v 7) (v 8) in let r2 := rm (v 9) (v 10) in let L := lk 5 PS psx (mid_a g13) 6 (v 0) in
  let es := [(true, assoc r1 (bm g13) ups); (true, pre_ r1 (turn lkb)); (false, r_up (v 7) (v 8)); (true, TRm g13); (false, pre_ (Shm g13) (turn (r_up (v 9) (v 10)))); (false, assoc (Shm g13) r2 ups)] in
  let c := path p1 [turn p2] in let c' := path fub1 [turn fub2] in
  ctr (postpath fv1 fv2 ups) (ctr (cong2 p1 fub1 p2 fub2 (v 15) (v 16)) (last_ es L) c c' sqf) (post_ SQv ups) c sqf.
(* 4. The two lifts at x′ that SQv compares, from Core/PullLifts.v *)
Definition g_ps := ps5 (v 9) (v 10).
Definition am1 := g_ps ++ mid_a g13 ++ ba g13 ++ [tm (rm (v 7) (v 8)); pf (r_up (v 7) (v 8)); pf (ux1 g13); agree1 g13].
Definition am2 := g_ps ++ mid_a g13 ++ ra (v 9) (v 10) ++ [Sh g13; pf (TRm g13); pf (cde g13); agree2 g13].
Definition f1t := sub_ (pf PF_) am1. Definition f2t := sub_ (pf PF_) am2.
Definition aM2a := g13 ++ [f1t; f2t; sub_ PAt am1; sub_ PAt am2].
Definition SQt := sub_ (pf SQv) aM2a. Definition SUt := sub_ SUv aM2a.
Lemma M2_ok : ok_ctx name T M2. Proof. apply closed_sound. vmc. Qed.
Theorem transport_natural : (good M2 (TRm g13) * good M2 (cde g13) * ok_tm name T M2 (ZN g13) (ZNC g13))%type.
Proof. repeat split; try apply good_sound; try apply ctm_sound; vmc. Qed.
Lemma M2a_ok : ok_ctx name T M2a. Proof. apply closed_sound. vmc. Qed.
Lemma am1_ok : ok_sub name T M2 (list_sub am1) (ctx_of Mg). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma am2_ok : ok_sub name T M2 (list_sub am2) (ctx_of Mg). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma aM2a_ok : ok_sub name T M2 (list_sub aM2a) M2a.
Proof.
  apply (args_known _ _ [13; 14; 15; 16]); [vmc|]. refine (_, (_, (_, (_, tt)))).
  - refine (put _ _ _ _ _ _ Mg_ok am1_ok pull_fuse _). vmc.
  - refine (put _ _ _ _ _ _ Mg_ok am2_ok pull_fuse _). vmc.
  - refine (put _ _ _ _ _ _ Mg_ok am1_ok (fst pull_fuse_at) _). vmc.
  - refine (put _ _ _ _ _ _ Mg_ok am2_ok (fst pull_fuse_at) _). vmc.
Qed.
(* r_x ; b_h ≡ S(h) ; r_x′ as an entry, and its effect after up *)
Definition SQ_ty := eqv (hom cx1 (Ex (v 9) (v 10))) (tm (cmp (rm (v 7) (v 8)) (bm g13))) (tm (cmp (Shm g13) (rm (v 9) (v 10)))).
Definition SQ_ (t : Tm name) := eqn cx1 (Ex (v 9) (v 10)) (tm (cmp (rm (v 7) (v 8)) (bm g13))) (tm (cmp (Shm g13) (rm (v 9) (v 10)))) t.
Definition SU_ty t := let e := post_ (SQ_ t) ups in eqv (eq_ty e) (pf e) (pf sqf).
Theorem square : (ok_tm name T M2 SQt SQ_ty * ok_tm name T M2 SUt (SU_ty SQt))%type.
Proof.
  assert (a : ok_tm name T M2a (pf SQv) SQ_ty) by (apply ctm_sound; vmc).
  assert (b : ok_tm name T M2a SUv (SU_ty (pf SQv))) by (apply ctm_sound; vmc).
  split; [refine (put _ _ _ _ _ _ M2a_ok aM2a_ok a _)|refine (put _ _ _ _ _ _ M2a_ok aM2a_ok b _)]; vmc.
Qed.

Print Assumptions transport_natural. Print Assumptions square.
