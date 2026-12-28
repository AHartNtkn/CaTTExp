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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* what [σ] ; h ≡ [τ] is along i. *)
(* e : F ≡ G and i : s → t give (i ▹ F, carried along s ◃ e and t ◃ e) ≡ i ▹ G; given what s ◃ e and t ◃ e are.
   0 W, 1 V, 2 s, 3 t, 4 i, 5 X, 6 F, 7 G, 8 e, 9 : s ◃ e ≡ 9, 11 : t ◃ e ≡ 11 *)
Definition io k := comp (v 0) (v 1) (v 2) (v 5) (v k). Definition jo k := comp (v 0) (v 1) (v 3) (v 5) (v k).
Definition iw_ k := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v k).
Definition Die : list (Ty name) := let e := eqn (v 1) (v 5) (v 6) (v 7) (v 8) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 1 5; eqv (ob 1 5) (v 6) (v 7);
  eqv (ob 0 5) (io 6) (io 7); eqv (eqv (ob 0 5) (io 6) (io 7)) (pf (pre_ (mpv 0 1 2) e)) (v 9); eqv (ob 0 5) (jo 6) (jo 7); eqv (eqv (ob 0 5) (jo 6) (jo 7)) (pf (pre_ (mpv 0 1 3) e)) (v 11)].
Definition ie_ l := under Die (arr (ob 0 5) (io 7) (jo 7)) (cd_ (v 0) (v 5) (io 6) (jo 6) (iw_ 6) (io 7) (v 9) (jo 7) (v 11)) (iw_ 7) l.
Eval vm_compute in (ctm (ctx_of Die) (ie_ (vs 0 13)) (eqv (arr (ob 0 5) (io 7) (jo 7)) (cd_ (v 0) (v 5) (io 6) (jo 6) (iw_ 6) (io 7) (v 9) (jo 7) (v 11)) (iw_ 7))).
(* The other side, from the cells of the two lifts. 0 W, 1 V, 2 s, 3 t, 4 i, 5 X, 6 r, 7 8 9 the structure on X, 10 11 12 the cells of r;
   13 X′, 14 h, 15 r′, 16 17 18 the structure on X′, 19 20 21 the cells of r′; 22 23 24 those of h *)
Definition ci a b x a' b' p q := cd_ (v 0) (v x) a b p a' q b'.
Section Qi.
Let sF k X := comp (v 0) (v 1) (v 2) (v X) (v k). Let tF k X := comp (v 0) (v 1) (v 3) (v X) (v k). Let iF k X := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v X) (v k).
Let sh k := comp (v 0) (v 5) (v k) (v 13) (v 14).
Definition Dq : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 0 5; ob 0 5; cl 0 5 7 8; eqv (ob 0 5) (sF 6 5) (v 7); eqv (ob 0 5) (tF 6 5) (v 8);
  eqv (cl 0 5 7 8) (cd_ (v 0) (v 5) (sF 6 5) (tF 6 5) (iF 6 5) (v 7) (v 10) (v 8) (v 11)) (v 9);
  star; ob 5 13; ob 1 13; ob 0 13; ob 0 13; cl 0 13 16 17; eqv (ob 0 13) (sF 15 13) (v 16); eqv (ob 0 13) (tF 15 13) (v 17);
  eqv (cl 0 13 16 17) (cd_ (v 0) (v 13) (sF 15 13) (tF 15 13) (iF 15 13) (v 16) (v 19) (v 17) (v 20)) (v 18);
  eqv (ob 0 13) (sh 7) (v 16); eqv (ob 0 13) (sh 8) (v 17); eqv (cl 0 13 16 17) (cd_ (v 0) (v 13) (sh 7) (sh 8) (whisker (v 0) (v 5) (v 7) (v 8) (v 9) (v 13) (v 14)) (v 16) (v 22) (v 17) (v 23)) (v 18)].
Let rh := comp (v 1) (v 5) (v 6) (v 13) (v 14).
Let ps_ g u l l' := pf (path (turn (assoc (mpv 0 1 g) (mpv 1 5 6) (mpv 5 13 14))) [post_ (eqn (v 0) (v 5) (comp (v 0) (v 1) (v g) (v 5) (v 6)) (v (5 + g)) (v l)) (mpv 5 13 14); eqn (v 0) (v 13) (sh (5 + g)) (v (14 + g)) (v u); turn (eqn (v 0) (v 13) (comp (v 0) (v 1) (v g) (v 13) (v 15)) (v (14 + g)) (v l'))]).
Definition Lq := cd_ (v 0) (v 13) (comp (v 0) (v 1) (v 2) (v 13) rh) (comp (v 0) (v 1) (v 3) (v 13) rh) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 13) rh) (sF 15 13) (ps_ 2 22 10 19) (tF 15 13) (ps_ 3 23 11 20).
Definition Bq := arr (ob 0 13) (sF 15 13) (tF 15 13).
Definition Rq := iF 15 13.
End Qi.
Eval vm_compute in (match ctx_of Dq with extend _ _ => ctm (ctx_of Dq) (v 0) star | _ => false end).
Eval vm_compute in (ctm (ctx_of Dq) Lq Bq).
Definition D3 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] ++
  flat_map (fun '(f, g, c, n) => [ob 0 1; eqv (ob 0 1) (v f) (v n); ob 0 1; eqv (ob 0 1) (v g) (v (n + 2)); cl 0 1 n (n + 2); eqv (cl 0 1 n (n + 2)) (cd_ (v 0) (v 1) (v f) (v g) (v c) (v n) (v (n + 1)) (v (n + 2)) (v (n + 3))) (v (n + 4))])
    [(2, 3, 4, 5); (5, 7, 9, 11); (11, 13, 15, 17)].
Definition pth3 f a b c p q r := pf (path (eqn (v 0) (v 1) (v f) (v a) (v p)) [eqn (v 0) (v 1) (v a) (v b) (v q); eqn (v 0) (v 1) (v b) (v c) (v r)]).
Definition g3 l := under D3 (cl 0 1 17 19) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 17) (pth3 2 5 11 17 6 12 18) (v 19) (pth3 3 7 13 19 8 14 20)) (v 21) l.
Eval vm_compute in (ctm (ctx_of D3) (g3 (vs 0 23)) (eqv (cl 0 1 17 19) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 17) (pth3 2 5 11 17 6 12 18) (v 19) (pth3 3 7 13 19 8 14 20)) (v 21))).
Section Q3.
Let rm := mpv 1 5 6. Let hm := mpv 5 13 14. Let r' := mpv 1 13 15.
Let wS g := cmp (mpv 0 1 g) (cmp rm hm).
Let e1 g l := path (turn (assoc (mpv 0 1 g) rm hm)) [post_ (eqn (v 0) (v 5) (tm (cmp (mpv 0 1 g) rm)) (v (5 + g)) (v l)) hm].
Let xh k := tm (cmp (mpv 0 5 k) hm).
Let ih := whisker (v 0) (v 5) (v 7) (v 8) (v 9) (v 13) (v 14).
Let iF k X := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v X) k.
Let rh := tm (cmp rm hm).
Let sr g := tm (cmp (mpv 0 1 g) r').
Let t g l := turn (eqn (v 0) (v 13) (sr g) (v (14 + g)) (v l)).
(* step 1: over 0-14 *)
Definition B1 := arr (ob 0 13) (xh 7) (xh 8).
Definition z1l := cd_ (v 0) (v 13) (tm (wS 2)) (tm (wS 3)) (iF rh 13) (xh 7) (pf (e1 2 10)) (xh 8) (pf (e1 3 11)).
Definition Z1 := under (firstn 15 Dq) B1 z1l ih (vs 0 15).
(* step 3 *)
Definition z3l := cd_ (v 0) (v 13) (v 16) (v 17) (v 18) (sr 2) (pf (t 2 19)) (sr 3) (pf (t 3 20)).
Definition D33 : list (Ty name) := let r k := comp (v 0) (v 1) (v k) (v 5) (v 6) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 0 5; ob 0 5; cl 0 5 7 8; eqv (ob 0 5) (r 2) (v 7); eqv (ob 0 5) (r 3) (v 8);
  eqv (cl 0 5 7 8) (cd_ (v 0) (v 5) (r 2) (r 3) (iF (v 6) 5) (v 7) (v 10) (v 8) (v 11)) (v 9)].
Definition z33 := let r k := comp (v 0) (v 1) (v k) (v 5) (v 6) in let t g := turn (eqn (v 0) (v 5) (r g) (v (5 + g)) (v (8 + g))) in
  under D33 (arr (ob 0 5) (r 2) (r 3)) (cd_ (v 0) (v 5) (v 7) (v 8) (v 9) (r 2) (pf (t 2)) (r 3) (pf (t 3))) (iF (v 6) 5) [v 0; v 1; v 2; v 3; v 4; v 13; v 15; v 16; v 17; v 18; v 19; v 20; v 21].
Definition QQ := g3 [v 0; v 13; tm (wS 2); tm (wS 3); iF rh 13; xh 7; pf (e1 2 10); xh 8; pf (e1 3 11); ih; Z1; v 16; v 22; v 17; v 23; v 18; v 24; sr 2; pf (t 2 19); sr 3; pf (t 3 20); iF (v 15) 13; z33].
End Q3.
Eval vm_compute in (ctm (ctx_of Dq) Z1 (eqv B1 z1l (whisker (v 0) (v 5) (v 7) (v 8) (v 9) (v 13) (v 14))), ctm (ctx_of Dq) z33 (eqv Bq z3l Rq)).
Lemma QQ_ok : ok_tm name T (ctx_of Dq) QQ (eqv Bq Lq Rq). Proof. apply ctm_sound. vmc. Qed.
(* the statement: i ▹ ([σ] ; h ≡ [τ]), read through what the cell is along s and t, is the composite of the cells *)
Definition KKr ps sg ta hs := let ar := list_sub (ps ++ sg ++ firstn 3 ta ++ firstn 3 hs) in let raw := subst_tm (lhs_of Cy) ar in let n := nicy ps sg ta (nt hs 0) (usy ps sg ta hs) in
  let W := nt ps 0 in let X := nt ta 0 in trc W X (nt ta 1) (nt ta 2) n raw (nt ta 3) (csd W X (nt ta 1) (nt ta 2) raw n (subst_tm RSy ar)) (nt hs 3).
Definition qa ps sg ta h (us : nat -> eq_ (K := name)) KK := [nt ps 0; cyl_ ps; nt (upy ps) 1; nt (upy ps) 2; nt (upy ps) 3; nt sg 0; recy ps sg; nt sg 1; nt sg 2; nt sg 3; pf (ly_ ps sg 0); pf (ly_ ps sg 1); lcyc ps sg;
   nt ta 0; h; recy ps ta; nt ta 1; nt ta 2; nt ta 3; pf (ly_ ps ta 0); pf (ly_ ps ta 1); lcyc ps ta; pf (us 0); pf (us 1); KK].
Definition iel ps sg ta h (us : nat -> eq_ (K := name)) f a0 a1 := ie_ [nt ps 0; cyl_ ps; nt (upy ps) 1; nt (upy ps) 2; nt (upy ps) 3; nt ta 0; tm (cmp (rmy ps sg) (mp (nt sg 0) (nt ta 0) h)); recy ps ta; f; pf (aRy ps sg ta h 0 (us 0)); a0; pf (aRy ps sg ta h 1 (us 1)); a1].
Definition ity ps sg ta h us KK := let q := qa ps sg ta h us KK in eqv (subst_ty Bq (list_sub q)) (subst_tm Lq (list_sub q)) (subst_tm Rq (list_sub q)).
Definition gQ ps sg ta hs := qa ps sg ta (nt hs 0) (usy ps sg ta hs) (KKr ps sg ta hs).
Definition aCi := let us := usy PY s5 t6 h6 in let K := KKr PY s5 t6 h6 in eqv (ity PY s5 t6 (v 9) us K) (iel PY s5 t6 (v 9) us (pf (fuy PY s5 t6 h6)) (aS 0) (aS 1)) (subst_tm QQ (list_sub (gQ PY s5 t6 h6))).
Definition Mgen : Ctx name := ncx n_st n_cell Kernel.bare_same Kernel.multimap 1 CY 5.
Eval vm_compute in (len Mgen).
Eval vm_compute in (ctm Mgen (KKr PY s5 t6 h6) (eqv (cl 0 5 6 7) (nicy PY s5 t6 (v 9) (usy PY s5 t6 h6)) (v 8))).
Eval vm_compute in (ctm Mgen (subst_tm QQ (list_sub (gQ PY s5 t6 h6))) (ity PY s5 t6 (v 9) (usy PY s5 t6 h6) (KKr PY s5 t6 h6))).
Eval vm_compute in (ctm Mgen (iel PY s5 t6 (v 9) (usy PY s5 t6 h6) (pf (fuy PY s5 t6 h6)) (aS 0) (aS 1)) (ity PY s5 t6 (v 9) (usy PY s5 t6 h6) (KKr PY s5 t6 h6))).
(* the base: h = 1, over generic data *)
Section BaseI.
Let one5 := unit_ star (v 5). Let h := mp (v 5) (v 5) one5.
Let sF g := comp (v 0) (v 1) (v g) (v 5) (v 6).
Let o k := comp (v 0) (v 5) (v k) (v 5) one5.
Let li := cd_ (v 0) (v 5) (sF 2) (sF 3) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (v 10) (v 8) (v 11).
Let nc := cd_ (v 0) (v 5) (o 7) (o 8) (whisker (v 0) (v 5) (v 7) (v 8) (v 9) (v 5) one5) (v 7) (v 15) (v 8) (v 17).
Definition ny0 := ny1 [v 0; v 5; v 7; v 8; v 9; v 15; v 16; v 17; v 18].
Definition bsg g f l us hus := bs_ [v 0; v 1; v 5; v g; v 6; v f; v l; v 13; v 14; v us; v hus].
Definition bst g f l us := let lk := eqn (v 0) (v 5) (sF g) (v f) (v l) in let u := eqn (v 0) (v 5) (o f) (v f) (v us) in
  let a := pre_ (mpv 0 1 g) (eqn (v 1) (v 5) (tm (cmp (mpv 1 5 6) h)) (v 6) (v 13)) in let b := path (turn (assoc (mpv 0 1 g) (mpv 1 5 6) h)) [post_ lk h; u; turn lk] in eqv (eq_ty a) (pf a) (pf b).
Definition DBl : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 0 5; ob 0 5; cl 0 5 7 8; eqv (ob 0 5) (sF 2) (v 7); eqv (ob 0 5) (sF 3) (v 8); eqv (cl 0 5 7 8) li (v 9);
  eqv (ob 1 5) (tm (cmp (mpv 1 5 6) h)) (v 6); eqv (eqv (ob 1 5) (tm (cmp (mpv 1 5 6) h)) (v 6)) (v 13) (pf (one_r (mpv 1 5 6)));
  eqv (ob 0 5) (o 7) (v 7); eqv (eqv (ob 0 5) (o 7) (v 7)) (v 15) (pf (one_r (mpv 0 5 7))); eqv (ob 0 5) (o 8) (v 8); eqv (eqv (ob 0 5) (o 8) (v 8)) (v 17) (pf (one_r (mpv 0 5 8)));
  eqv (cl 0 5 7 8) nc (v 9); eqv (eqv (cl 0 5 7 8) nc (v 9)) (v 19) (csd (v 0) (v 5) (v 7) (v 8) (v 9) nc ny0);
  bst 2 7 10 15; eqv (bst 2 7 10 15) (v 21) (bsg 2 7 10 15 16); bst 3 8 11 17; eqv (bst 3 8 11 17) (v 23) (bsg 3 8 11 17 18)].
Definition ptB g f l us := pf (path (turn (assoc (mpv 0 1 g) (mpv 1 5 6) h)) [post_ (eqn (v 0) (v 5) (sF g) (v f) (v l)) h; eqn (v 0) (v 5) (o f) (v f) (v us); turn (eqn (v 0) (v 5) (sF g) (v f) (v l))]).
Definition lhB := ie_ [v 0; v 1; v 2; v 3; v 4; v 5; tm (cmp (mpv 1 5 6) h); v 6; v 13; ptB 2 7 10 15; v 21; ptB 3 8 11 17; v 23].
Definition qB := [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8; v 9; v 10; v 11; v 12; v 5; one5; v 6; v 7; v 8; v 9; v 10; v 11; v 12; v 15; v 17; v 19].
Definition tyB := eqv (subst_ty Bq (list_sub qB)) (subst_tm Lq (list_sub qB)) (subst_tm Rq (list_sub qB)).
Definition rhB := subst_tm QQ (list_sub qB).
End BaseI.
Definition DB := ctx_of DBl.
Definition bI l := under DBl tyB lhB rhB l.
Eval vm_compute in (ctm DB (v 0) star).
Eval vm_compute in (ctm DB lhB tyB, ctm DB rhB tyB).
Eval vm_compute in (match full_contraction n_cell DB with Some (G, _, _) => Some G | None => None end).
Eval vm_compute in (ctm DB (bI (vs 0 25)) (eqv tyB lhB rhB)).
(* the base at the units *)
Definition RS1 := kn_beta 1 (over_frame (Brep.take 4 CY) A4 Cy) (Row 0 5 ++ [basey]).
Definition RSat1 := subst_tm RSy (list_sub (Row 0 5 ++ Row 1 3 ++ firstn 3 onG)).
Definition raw1 := lhs_of Cy1. Definition n1y := nicy PY s5 s5 (nt ony 0) (usy PY s5 s5 ony).
(* 0 1 objects, 2 3 maps, x y z, p : x ≡ y, q : y ≡ z, R : x ≡ z, R ≡ p · q gives R⁻¹ · p ≡ q⁻¹ *)
Definition hKl : list (Ty name) := let C := cl 0 1 2 3 in [star; star; ob 0 1; ob 0 1; C; C; C; eqv C (v 4) (v 5); eqv C (v 5) (v 6); eqv C (v 4) (v 6); eqv (eqv C (v 4) (v 6)) (v 9) (trc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))].
Definition hK_ l := let C := cl 0 1 2 3 in under hKl (eqv C (v 6) (v 5)) (trc (v 0) (v 1) (v 2) (v 3) (v 6) (v 4) (v 5) (csd (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 9)) (v 7)) (csd (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8)) l.
Definition hKK := hK_ [v 0; v 1; v 2; v 3; raw1; v 4; n1y; nby; ny1t; RSat1; RS1].
Eval vm_compute in (ctm CY RS1 (eqv Cy1 RSat1 basey)).
Definition KK1 := KKr PY s5 s5 onG.
Eval vm_compute in (ctm CY hKK (eqv (eqv (cl 0 1 2 3) n1y (v 4)) KK1 (csd (v 0) (v 1) (v 2) (v 3) (v 4) n1y ny1t))).
Definition aS1 i := subst_tm (aS i) (list_sub (Row 0 5 ++ Row 1 4 ++ onG)).
Definition aSbt i := kn_beta 1 (d_ctx CY [] (d_ty (aCy i) d_nil)) (Row 0 5 ++ [aSb i]).
Eval vm_compute in (ctm CY (aSbt 0) (eqv (aCy1 0) (aS1 0) (aSb 0))).
Definition us1 i := pf (usy PY s5 s5 onG i).
Definition bIl := [v 0; cyl_ PY; nt (upy PY) 1; nt (upy PY) 2; nt (upy PY) 3; v 1; recy PY s5; v 2; v 3; v 4; pf (ly_ PY s5 0); pf (ly_ PY s5 1); lcyc PY s5; fz1; fz2; us1 0; uy1 2; us1 1; uy1 3; KK1; hKK; aS1 0; aSbt 0; aS1 1; aSbt 1].
Definition aIb := bI bIl.
Definition aCi1 := subst_ty aCi (list_sub (Row 0 5 ++ Row 1 4 ++ onG)).
Definition aIc := ctm CY aIb aCi1.
Eval vm_compute in aIc.
Definition aI := former (n_st (mk_st s_nat true 1 0)) (d_ctx CY [] (d_ty aCi d_nil)) (list_sub (Row 0 13 ++ [aIb])).
Eval vm_compute in (ctm Mgen aI aCi).
(* The same at components us, KK given in the usual form *)
(* the cell carried along p, q does not see a change of p and q *)
Definition Dcc : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 7) (v 8);
  eqv (ob 0 1) (v 3) (v 6); eqv (ob 0 1) (v 3) (v 6); eqv (eqv (ob 0 1) (v 3) (v 6)) (v 10) (v 11)].
Definition ccg l := under Dcc (cl 0 1 5 6) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 6) (v 10)) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 6) (v 11)) l.
(* 13 14 : another reading 9 ≡ 13 of s ◃ e, and 15 16 for t ◃ e *)
Definition Dy1 : list (Ty name) := Die ++ [eqv (ob 0 5) (io 6) (io 7); eqv (eqv (ob 0 5) (io 6) (io 7)) (v 9) (v 13); eqv (ob 0 5) (jo 6) (jo 7); eqv (eqv (ob 0 5) (jo 6) (jo 7)) (v 11) (v 15)].
Definition ct3 a b f g x y z p q := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 6)] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [a; b; f; g; x; y; z; p; q].
Definition Dy1' : list (Ty name) := Die ++ [eqv (ob 0 5) (io 6) (io 7); eqv (eqv (ob 0 5) (io 6) (io 7)) (v 13) (v 9); eqv (ob 0 5) (jo 6) (jo 7); eqv (eqv (ob 0 5) (jo 6) (jo 7)) (v 15) (v 11)].
Definition ctL a b f g x y z p q := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 6) (v 5)] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [a; b; f; g; x; y; z; p; q].
Definition cg1 := ccg [v 0; v 5; io 6; jo 6; iw_ 6; io 7; jo 7; v 13; v 9; v 14; v 15; v 11; v 16].
Definition iee := ie_ [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8; v 13; ctL (v 0) (v 5) (io 6) (io 7) (pf (pre_ (mpv 0 1 2) (eqn (v 1) (v 5) (v 6) (v 7) (v 8)))) (v 9) (v 13) (v 10) (v 14);
   v 15; ctL (v 0) (v 5) (jo 6) (jo 7) (pf (pre_ (mpv 0 1 3) (eqn (v 1) (v 5) (v 6) (v 7) (v 8)))) (v 11) (v 15) (v 12) (v 16)].
Definition Tie := arr (ob 0 5) (io 7) (jo 7).
Definition cdi p q := cd_ (v 0) (v 5) (io 6) (jo 6) (iw_ 6) (io 7) (v p) (jo 7) (v q).
(* x ≡ x′ then x′ ≡ z *)
Definition trT x x' z p q := trc (v 0) (v 5) (io 7) (jo 7) x x' z p q.
Definition E1 l := under Dy1' (eqv Tie (cdi 13 15) (iw_ 7)) iee (trT (cdi 13 15) (cdi 9 11) (iw_ 7) cg1 (ie_ (vs 0 13))) l.
Eval vm_compute in (ctm (ctx_of Dy1') (E1 (vs 0 17)) (eqv (eqv Tie (cdi 13 15) (iw_ 7)) iee (trT (cdi 13 15) (cdi 9 11) (iw_ 7) cg1 (ie_ (vs 0 13))))).
(* 23 : 12 ≡ 23, 25 : 14 ≡ 25, 27 : the cell 16 moved *)
Definition nn_ l := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (cl 0 1 5 7)
     (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) l.
Definition cdz p q := cd_ (v 0) (v 1) (v 5) (v 7) (v 9) (v 11) (v p) (v 13) (v q).
Definition Dy2 : list (Ty name) := D3 ++ [eqv (ob 0 1) (v 5) (v 11); eqv (eqv (ob 0 1) (v 5) (v 11)) (v 12) (v 23); eqv (ob 0 1) (v 7) (v 13); eqv (eqv (ob 0 1) (v 7) (v 13)) (v 14) (v 25); eqv (cl 0 1 11 13) (cdz 23 25) (v 15);
   eqv (eqv (cl 0 1 11 13) (cdz 12 14) (v 15)) (v 16) (trc (v 0) (v 1) (v 11) (v 13) (cdz 12 14) (cdz 23 25) (v 15) (nn_ [v 0; v 1; v 5; v 7; v 9; v 11; v 23; v 13; v 25; v 12; v 24; v 14; v 26]) (v 27))].
Definition cp3 f a b c p q r q' qq := (* path [p; q; r] ≡ path [p; q′; r] *)
  let e x y z := eqn (v 0) (v 1) (v x) (v y) (v z) in let D := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); eqv (ob 0 1) (v 3) (v 5); eqv (eqv (ob 0 1) (v 3) (v 5)) (v 6) (v 9)] in
  under D (eqv (ob 0 1) (v 2) (v 7)) (pf (path (e 2 3 4) [e 3 5 6; e 5 7 8])) (pf (path (e 2 3 4) [e 3 5 9; e 5 7 8])) [v 0; v 1; f; a; p; b; q; c; r; q'; qq].
Definition cp0 := cp3 (v 2) (v 5) (v 11) (v 17) (v 6) (v 12) (v 18) (v 23) (v 24). Definition cp1 := cp3 (v 3) (v 7) (v 13) (v 19) (v 8) (v 14) (v 20) (v 25) (v 26).
Definition Pa q := pth3 2 5 11 17 6 q 18. Definition Pb q := pth3 3 7 13 19 8 q 20.
Definition cd3 q r := cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 17) (Pa q) (v 19) (Pb r).
Definition cg2 := ccg [v 0; v 1; v 2; v 3; v 4; v 17; v 19; Pa 12; Pa 23; cp0; Pb 14; Pb 25; cp1].
Definition g3' := g3 (map v ([0;1;2;3;4;5;6;7;8;9;10;11;23;13;25;15;27] ++ seq 17 6)).
Definition E2 l := under Dy2 (eqv (cl 0 1 17 19) (cd3 12 14) (v 21)) (g3 (vs 0 23)) (trc (v 0) (v 1) (v 17) (v 19) (cd3 12 14) (cd3 23 25) (v 21) cg2 g3') l.
Eval vm_compute in (ctm (ctx_of Dy2) g3' (eqv (cl 0 1 17 19) (cd3 23 25) (v 21)), ctm (ctx_of Dy2) cg2 (eqv (cl 0 1 17 19) (cd3 12 14) (cd3 23 25))).
Eval vm_compute in (ctm (ctx_of Dy2) (E2 (vs 0 29)) (eqv (eqv (cl 0 1 17 19) (cd3 12 14) (v 21)) (g3 (vs 0 23)) (trc (v 0) (v 1) (v 17) (v 19) (cd3 12 14) (cd3 23 25) (v 21) cg2 g3'))).
(* KK from the raw component made from it *)
Definition csp a b f g x y p := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)] (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4) [a; b; f; g; x; y; p].
Definition Dkr : list (Ty name) := let cdk p q := cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v p) (v 7) (v q) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7);
  eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8); cl 0 1 5 7; eqv (cl 0 1 5 7) (v 13) (cdk 9 11); cl 0 1 5 7; eqv (cl 0 1 5 7) (cdk 6 8) (v 15)].
Definition kr_ l := let cdk p q := cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v p) (v 7) (v q) in let W := v 0 in let X := v 1 in let s' := v 5 in let t' := v 7 in let i' := v 15 in let raw := v 13 in let n1 := cdk 9 11 in let n2 := cdk 6 8 in
  under Dkr (eqv (cl 0 1 5 7) n2 i') (v 16)
   (trc W X s' t' n2 n1 i' (nn_ [v 0; v 1; v 2; v 3; v 4; v 5; v 9; v 7; v 11; v 6; csp (v 0) (v 1) (v 2) (v 5) (v 9) (v 6) (v 10); v 8; csp (v 0) (v 1) (v 3) (v 7) (v 11) (v 8) (v 12)])
     (trc W X s' t' n1 raw i' (csd W X s' t' raw n1 (v 14)) (trc W X s' t' raw n1 i' (v 14) (trc W X s' t' n1 n2 i' (nn_ [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8; v 9; v 10; v 11; v 12]) (v 16))))) l.
Eval vm_compute in (ctm (ctx_of Dkr) (kr_ (vs 0 17)) (match kr_ (vs 0 17) with _ => star end)).
(* x ≡ c · y, y ≡ y′, w ≡ c · y′ give x ≡ w *)
Definition Djn : list (Ty name) := let C := cl 0 1 2 3 in let tt c y := trc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v c) (v y) in [star; star; ob 0 1; ob 0 1; C; C; C; eqv C (v 4) (v 5); eqv C (v 5) (v 6); eqv C (v 5) (v 6); eqv (eqv C (v 5) (v 6)) (v 8) (v 9);
  eqv C (v 4) (v 6); eqv (eqv C (v 4) (v 6)) (v 11) (tt 7 8); eqv C (v 4) (v 6); eqv (eqv C (v 4) (v 6)) (v 13) (tt 7 9)].
Definition jn_ l := under Djn (eqv (cl 0 1 2 3) (v 4) (v 6)) (v 11) (v 13) l.
Eval vm_compute in (ctm (ctx_of Djn) (jn_ (vs 0 15)) (eqv (eqv (cl 0 1 2 3) (v 4) (v 6)) (v 11) (v 13))).
Section At.
Context (ps sg ta : list (Tm name)) (h : Tm name) (us : nat -> eq_ (K := name)) (KK : Tm name).
Let hs := hs3y ps sg ta h us ++ [hcy ps sg ta h us KK].
Let W := nt ps 0. Let X := nt ta 0.
Definition rev2 i := let u := us i in csp (from u) (to u) (lhs u) (rhs u) (pf (u2y ps sg ta h us i)) (pf u) (uoy ps sg ta h us i).
(* the arguments of the generic composite in QQ, at us, and then those at the components read from the raw ones *)
Let g3a := match QQ with former _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [subst_tm t (list_sub (qa ps sg ta h us KK))] end) s | _ => [] end.
Definition krr := let u0 := us 0 in let u1 := us 1 in kr_ [W; X; lhs u0; lhs u1; iwh ps sg ta h; nt ta 1; pf u0; nt ta 2; pf u1; pf (u2y ps sg ta h us 0); uoy ps sg ta h us 0; pf (u2y ps sg ta h us 1); uoy ps sg ta h us 1;
   subst_tm (lhs_of Cy) (list_sub (ps ++ sg ++ firstn 3 ta ++ hs3y ps sg ta h us)); subst_tm RSy (list_sub (ps ++ sg ++ firstn 3 ta ++ hs3y ps sg ta h us)); nt ta 3; KK].
Definition l29 := g3a ++ [pf (u2y ps sg ta h us 0); rev2 0; pf (u2y ps sg ta h us 1); rev2 1; KKr ps sg ta hs; krr].
Definition C0 := sub_ cp0 l29. Definition C1 := sub_ cp1 l29.
Definition argsub := list_sub (ps ++ sg ++ ta ++ hs).
Let f := fuy ps sg ta hs.
Definition l17 := let F := lhs f in let G := rhs f in [W; cyl_ ps; nt (upy ps) 1; nt (upy ps) 2; nt (upy ps) 3; X; F; G; pf f; pf (aRy ps sg ta h 0 (usy ps sg ta hs 0)); subst_tm (aS 0) argsub; pf (aRy ps sg ta h 1 (usy ps sg ta hs 1)); subst_tm (aS 1) argsub;
   pf (aRy ps sg ta h 0 (us 0)); C0; pf (aRy ps sg ta h 1 (us 1)); C1].
(* what f is along s and t *)
Definition aGa i := let j := if Nat.eqb i 0 then 2 else 3 in nt (match iee with former _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [subst_tm t (list_sub l17)] end) s | _ => [] end) (if Nat.eqb i 0 then 10 else 12).
Definition aGt i := eqt_ (pre_ (lgy ps i) (Yfuse ps sg ta h us KK)) (aRy ps sg ta h i (us i)).
Definition aGI := jn_ [W; X; subst_tm (io 7) (list_sub l17); subst_tm (jo 7) (list_sub l17); sub_ (cdi 13 15) l17; sub_ (cdi 9 11) l17; sub_ (iw_ 7) l17; sub_ cg1 l17; sub_ (ie_ (vs 0 13)) l17; sub_ g3' l29; subst_tm aI argsub; sub_ iee l17; E1 l17; sub_ (g3 (vs 0 23)) l29; E2 l29].
Definition aGIt := eqv (ity ps sg ta h us KK) (iel ps sg ta h us (pf f) (aGa 0) (aGa 1)) (subst_tm QQ (list_sub (qa ps sg ta h us KK))).
End At.
Definition usA {A} (F : list (Tm name) -> list (Tm name) -> list (Tm name) -> Tm name -> (nat -> eq_ (K := name)) -> Tm name -> A) := F PY s5 t6 (v 9) uyv (v 12).
Eval vm_compute in (ctm MY (usA (fun p s t h u K => aGa p s t h u K 0)) (usA (fun p s t h u K => aGt p s t h u K 0)), ctm MY (usA (fun p s t h u K => aGa p s t h u K 1)) (usA (fun p s t h u K => aGt p s t h u K 1))).
Eval vm_compute in (ctm MY (usA krr) (eqv (eqv (cl 0 5 6 7) (nicy PY s5 t6 (v 9) uyv) (v 8)) (v 12) (match usA krr with _ => v 12 end))).
Lemma cyl_fuse_in : ok_tm name T MY (usA aGI) (usA aGIt). Proof. apply ctm_sound. vmc. Qed.
