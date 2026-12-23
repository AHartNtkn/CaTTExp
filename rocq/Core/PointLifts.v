(* The last structure over S whose points are x : W → S with a map E_x → F over E, and its lifts.

   Let p : E → S have a transport α, and m : F → E. The last structure [Psig] over S has points
   (W, x : W → S, e : E ↓ x → F, u : e ; m ≡ S(x) ; α). A map f : E_x → F with q : f ; m ≡ up gives the
   point e = r_x ; f. Let Π be the structure and [x, f] : W → Π the lift. For h : W → W′,
   h_x : x ≡ h ; x′ and φ : f ≡ b_h ; f′ that agrees with q and q′ ([omT]):
     [point_agree]     the cells e ≡ S(h) ; e′ that φ gives agree with u and u′   (Agr3)
     [point_fuse]      h ; [x′, f′] ≡ [x, f]                                      (FU)
     [point_fuse_at]   what this cell is after Π → S                              (FA)
   The context M3 has the entries of M2 (Core/PointTransport.v), the cell r_x ; b_h ≡ S(h) ; r_x′ with
   its effect after up ([square]), then f, f′, q, q′, φ and the agreement. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts Core.PointTransport.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. A point (x, f : E_x → F, q : f ; m ≡ up) of the last structure, and morphisms of these *)
Definition Fo := v 3. Definition mm_ := mp (v 3) (v 0) (v 4).
Definition fm W x f := mp (Ex W x) Fo f. Definition qe W x f q : eq_ := eqn (Ex W x) (v 0) (tm (cmp (fm W x f) mm_)) (tm (upm W x)) q.
Definition pu W x f q : eq_ := path (assoc (rm W x) (fm W x f) mm_) [pre_ (rm W x) (qe W x f q); turn (r_up W x)].
Definition e_of W x f := tm (cmp (rm W x) (fm W x f)).
Definition SQe := eqn cx1 (Ex (v 9) (v 10)) (tm (cmp (rm (v 7) (v 8)) (bm g13))) (tm (cmp (Shm g13) (rm (v 9) (v 10)))) (v 13).
Definition f2_ := fm (v 9) (v 10) (v 16).
Definition q1e := qe (v 7) (v 8) (v 15) (v 17). Definition q2e := qe (v 9) (v 10) (v 16) (v 18).
Definition phe := eqn (Ex (v 7) (v 8)) Fo (v 15) (tm (cmp (bm g13) f2_)) (v 19).
Definition omT := eqv (eq_ty lkb) (pf lkb) (pf (path (turn q1e) [post_ phe mm_; assoc (bm g13) f2_ mm_; pre_ (bm g13) q2e])).
Definition M3 := let e := post_ SQe ups in fold_left (@extend name) [eq_ty SQe; eqv (eq_ty e) (pf e) (pf sqf); hom (Ex (v 7) (v 8)) Fo; hom (Ex (v 9) (v 10)) Fo; eq_ty q1e; eq_ty q2e; eq_ty phe; omT] M2.
(* r ; f ≡ S(h) ; (r′ ; f′) *)
Definition eps := let r1 := rm (v 7) (v 8) in let r2 := rm (v 9) (v 10) in path (pre_ r1 phe) [turn (assoc r1 (bm g13) f2_); post_ SQe f2_; assoc (Shm g13) r2 f2_].
Definition u1e := pu (v 7) (v 8) (v 15) (v 17). Definition u2e_ := pu (v 9) (v 10) (v 16) (v 18).
Definition sideu : eq_ := path (post_ eps mm_) [assoc (Shm g13) (cmp (rm (v 9) (v 10)) f2_) mm_].
(* the naturality of the transport, from the square after up *)
Definition ks := let S := Shm g13 in let r2 := rm (v 9) (v 10) in turn (path (turn (pre_ S (turn (r_up (v 9) (v 10))))) [turn (assoc S r2 ups)]).
(* the general square; C E_x E_x′ F E, r b f f′ m up up′ *)
Definition Dg : list (Ty name) := let c a b c f g := comp (v a) (v b) (v f) (v c) (v g) in
 let r := mpv 0 1 5 in let b := mpv 1 2 6 in let f := mpv 1 3 7 in let f' := mpv 2 3 8 in let m := mpv 3 4 9 in let u := mpv 1 4 10 in let u' := mpv 2 4 11 in
 let phi := eqvv 1 3 (v 7) (tm (cmp b f')) 12 in let q := eqvv 1 4 (tm (cmp f m)) (v 10) 13 in let q' := eqvv 2 4 (tm (cmp f' m)) (v 11) 14 in let lb := eqvv 1 4 (v 10) (tm (cmp b u')) 15 in
 let g1 := mpv 0 2 17 in let s := eqvv 0 2 (tm (cmp r b)) (v 17) 18 in let w := mpv 0 3 19 in let w1 := eqvv 0 3 (tm (cmp g1 f')) (v 19) 20 in
 let k := eqvv 0 4 (tm (cmp g1 u')) (v 21) 22 in let ru := eqvv 0 4 (v 23) (tm (cmp r u)) 24 in let TR := eqvv 0 4 (v 23) (v 21) 25 in let y := eqvv 0 4 (tm (cmp w m)) (v 21) 27 in
 [star; star; star; star; star; ob 0 1; ob 1 2; ob 1 3; ob 2 3; ob 3 4; ob 1 4; ob 2 4; eq_ty phi; eq_ty q; eq_ty q'; eq_ty lb;
  eqv (eq_ty lb) (pf lb) (pf (path (turn q) [post_ phi m; assoc b f' m; pre_ b q'])); ob 0 2; eq_ty s; ob 0 3; eq_ty w1; ob 0 4; eq_ty k; ob 0 4; eq_ty ru; eq_ty TR;
  eqv (eq_ty TR) (pf TR) (pf (path ru [pre_ r lb; turn (assoc r b u'); post_ s u'; k])); eq_ty y; eqv (eq_ty y) (pf y) (pf (path (turn (post_ w1 m)) [assoc g1 f' m; pre_ g1 q'; k]))].
Definition sides : eq_ * eq_ :=
 let r := mpv 0 1 5 in let b := mpv 1 2 6 in let f := mpv 1 3 7 in let f' := mpv 2 3 8 in let m := mpv 3 4 9 in
 let phi := eqvv 1 3 (v 7) (tm (cmp b f')) 12 in let q := eqvv 1 4 (tm (cmp f m)) (v 10) 13 in
 let g1 := mpv 0 2 17 in let s := eqvv 0 2 (tm (cmp r b)) (v 17) 18 in let w1 := eqvv 0 3 (tm (cmp g1 f')) (v 19) 20 in
 let ru := eqvv 0 4 (v 23) (tm (cmp r (mpv 1 4 10))) 24 in let TR := eqvv 0 4 (v 23) (v 21) 25 in let y := eqvv 0 4 (tm (cmp (mpv 0 3 19) m)) (v 21) 27 in
 (post_ (path (pre_ r phi) [turn (assoc r b f'); post_ s f'; w1]) m, path (path (assoc r f m) [pre_ r q; turn ru]) [TR; turn y]).
(* C, E_x, E; r, u, u″, lb : u ≡ u″; g₀, A : g₀ ≡ r ; u″; tp, ru : tp ≡ r ; u; z, TR : tp ≡ z; w, e₄ : z ≡ w; g₂, A₂ : g₂ ≡ w; X : g₀ ≡ g₂ *)
Definition Dt0 := let r := mpv 0 1 3 in let u := mpv 1 2 4 in let u' := mpv 1 2 5 in let lb := eqvv 1 2 (v 4) (v 5) 6 in
  let A := eqvv 0 2 (v 7) (tm (cmp r u')) 8 in let ru := eqvv 0 2 (v 9) (tm (cmp r u)) 10 in let TR := eqvv 0 2 (v 9) (v 11) 12 in let e4 := eqvv 0 2 (v 11) (v 13) 14 in
  let A2 := eqvv 0 2 (v 15) (v 13) 16 in let X := eqvv 0 2 (v 7) (v 15) 17 in
  ([star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty lb; ob 0 2; eq_ty A; ob 0 2; eq_ty ru; ob 0 2; eq_ty TR; ob 0 2; eq_ty e4; ob 0 2; eq_ty A2; eq_ty X;
    eqv (eq_ty X) (pf X) (pf (path A [pre_ r (turn lb); turn ru; TR; e4; turn A2]))], TR, path ru [pre_ r lb; turn A; X; turn (path e4 [turn A2])]).
Definition HTR := let '(D, a, b) := Dt0 in let r1 := rm (v 7) (v 8) in let r2 := rm (v 9) (v 10) in let S := Shm g13 in let A := assoc r1 (bm g13) ups in let ru := r_up (v 7) (v 8) in
  let e4 := turn (pre_ S (turn (r_up (v 9) (v 10)))) in let A2 := assoc S r2 ups in let X := post_ SQe ups in
  under D (eq_ty a) (pf a) (pf b) [cx1; Ex (v 7) (v 8); v 0; tm r1; lhs lkb; rhs lkb; pf lkb; lhs A; pf A; lhs ru; pf ru; rhs (TRm g13); TR g13; rhs e4; pf e4; lhs A2; pf A2; pf X; v 14].
(* S(h) ; (e′ ; m) in the two bracketings *)
Definition ye := let S := Shm g13 in let rf := cmp (rm (v 9) (v 10)) f2_ in path (assoc S rf mm_) [pre_ S u2e_].
(* C, C′, E_x′, F, E; S, r′, f′, m, u′, q′, tr′, ru′ *)
Definition Dy0 := let S := mpv 0 1 5 in let r := mpv 1 2 6 in let f := mpv 2 3 7 in let m := mpv 3 4 8 in let u := mpv 2 4 9 in let q := eqvv 2 4 (tm (cmp f m)) (v 9) 10 in let ru := eqvv 1 4 (v 11) (tm (cmp r u)) 12 in
  let pu := path (assoc r f m) [pre_ r q; turn ru] in let g1 := cmp S r in
  ([star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eq_ty q; ob 1 4; eq_ty ru],
   path (assoc S (cmp r f) m) [pre_ S pu], path (turn (post_ (assoc S r f) m)) [assoc g1 f m; pre_ g1 q; turn (path (turn (pre_ S (turn ru))) [turn (assoc S r u)])]).
Definition HY := let '(D, a, b) := Dy0 in under D (eq_ty a) (pf a) (pf b) [cx1; cx2; Ex (v 9) (v 10); Fo; v 0; Sh g13; tm (rm (v 9) (v 10)); v 16; v 4; tm ups; v 18; trx (v 9) (v 10); pf (r_up (v 9) (v 10))].
Definition args29 := let w1 := assoc (Shm g13) (rm (v 9) (v 10)) f2_ in let ru := r_up (v 7) (v 8) in
  [cx1; Ex (v 7) (v 8); Ex (v 9) (v 10); Fo; v 0; tm (rm (v 7) (v 8)); tm (bm g13); v 15; v 16; v 4; tm (upm (v 7) (v 8)); tm ups; v 19; v 17; v 18; pf lkb; v 20;
   tm (cmp (Shm g13) (rm (v 9) (v 10))); v 13; rhs w1; pf w1; rhs (TRm g13); pf ks; lhs ru; pf ru; TR g13; HTR; pf ye; HY].
Definition sq29 := subst_tm (under Dg (eq_ty (fst sides)) (pf (fst sides)) (pf (snd sides)) (Row 0 29)) (list_sub args29).
(* a ≡ u · TR · (A · P)⁻¹ gives a · A ≡ u · TR · P⁻¹ *)
Definition Dend := let e a b c := eqvv 0 1 (v a) (v b) c in let u := e 2 3 4 in let TR := e 3 5 6 in let P := e 7 5 8 in let A := e 9 7 10 in let a := e 2 9 11 in
  ([star; star; ob 0 1; ob 0 1; eq_ty u; ob 0 1; eq_ty TR; ob 0 1; eq_ty P; ob 0 1; eq_ty A; eq_ty a; eqv (eq_ty a) (pf a) (pf (path u [TR; turn (path A [P])]))], path a [A], path u [TR; turn P]).
Definition agree3 := let '(D, a, b) := Dend in let P := pre_ (Shm g13) u2e_ in let A := assoc (Shm g13) (cmp (rm (v 9) (v 10)) f2_) mm_ in let a' := post_ eps mm_ in
  under D (eq_ty a) (pf a) (pf b) [cx1; v 0; lhs a'; rhs u1e; pf u1e; rhs (TRm g13); TR g13; lhs P; pf P; lhs A; pf A; pf a'; sq29].
(* 2. The raw components at e and u. 17 entries: params, σ = W, x, e, u, τ = W′, x′, e′, h, h_x, h_e *)
Definition at13 (l : list (Tm name)) := firstn 7 l ++ [nt l 7; nt l 8; nt l 11; nt l 12; nt l 14; nt l 15].
Definition Be_ := hom cx1 (v 3).
Definition shl l := Sh (at13 l). Definition C1_ l := CX (nt l 7) (nt l 8). Definition C2_ l := CX (nt l 11) (nt l 12).
Definition S1_ l := subst_tm (Sh on2) (list_sub (firstn 9 l)). Definition S1b_ l := subst_tm S1b (list_sub (firstn 9 l)).
Definition pe l := comp (C1_ l) (C1_ l) (S1_ l) (v 3) (nt l 9).
Definition cone l := eqn (C1_ l) (v 3) (along n_st 7 E2 Be_ (firstn 9 l) [nt l 11; nt l 12] [nt l 14; nt l 15] (pe l)) (pe l) (constant n_st 7 E2 Be_ (firstn 9 l) [nt l 11; nt l 12] [nt l 14; nt l 15] (pe l)).
Definition a1e l := eqn (C1_ l) (v 3) (nt l 9) (pe l) (after1 (C1_ l) (v 3) (S1_ l) (S1b_ l) (nt l 9)).
Definition She l := tm (cmp (mp (C1_ l) (C2_ l) (shl l)) (mp (C2_ l) (v 3) (nt l 13))).
Definition us_e l := path (a1e l) [turn (cone l); eqn (C1_ l) (v 3) (lhs (cone l)) (She l) (nt l 16)].
Definition raw_e l (eps : eq_) : Tm name := pf (path (cone l) [turn (a1e l); eps]).
Definition g17 := Row 0 17.
Definition sm_ l (us : eq_) := side (v 3) (v 0) (v 4) (mp (C1_ l) (C2_ l) (shl l)) us (mp (C2_ l) (v 3) (nt l 13)).
Definition TR17 l := eqn (C1_ l) (v 0) (trx (nt l 7) (nt l 8)) (comp (C1_ l) (C2_ l) (shl l) (v 0) (trx (nt l 11) (nt l 12))) (TR (at13 l)).
Definition RU l := let a := sm_ l (us_e l) in let b := TR17 l in cv (C1_ l) (v 0) (lhs a) (lhs b) (nt l 10) (rhs a) (pf a) (rhs b) (pf b).
Definition Cu := eqv (raw_t 7 Psig 10) (raw_c 7 Psig 10) (RU g17).
Definition on17 := Row 0 11 ++ [v 7; v 8; v 9] ++ ones 7 Psig 10.
(* at h = 1 *)
Definition Do : list (Ty name) := Dq [ob 0 1; ob 0 1; eqv (ob 0 1) (v 5) (s1f (v 0) (v 1) (v 4)); eqv (ob 0 1) (v 5) (s1f (v 0) (v 1) (v 4)); eqv (eqv (ob 0 1) (v 5) (s1f (v 0) (v 1) (v 4))) (v 6) (v 7)].
Definition us1 := let a := eqn (v 0) (v 1) (v 4) (s1f (v 0) (v 1) (v 4)) (aft (v 0) (v 1) (v 4)) in let c := eqn (v 0) (v 1) (v 5) (s1f (v 0) (v 1) (v 4)) (v 6) in let o := eqn (v 0) (v 1) (v 5) (s1f (v 0) (v 1) (v 4)) (v 7) in
  under Do (eq_ty a) (pf (path a [turn c; o])) (pf a)
   [cx1; v 3; Sh on2; S1b; v 9; lhs (cone on17); pf (cone on17); nt on17 16; former (n_st (mk_st s_nat_beta true 7 0)) (over_frame E2 Be_ (constant_C n_st 7 E2 Be_)) (list_sub (Row 0 9 ++ [pe on17; along_one n_st 7 E2 Be_ (Row 0 9) (pe on17)]))].
Definition Cu1 := subst_ty Cu (list_sub on17).
Definition A10 := match lookup Psig 10 with Some A => A | None => star end.
Definition p0u := whisk n_st n_cell Kernel.bare_same Kernel.multimap 7 Psig (ids 11) (ids 11) (fun k => unit_ star (v k)) (one_at n_st n_cell Kernel.bare_same Kernel.multimap 7 Psig) A10 (v 10).
Definition nbu := kn_beta 7 (raw_head 7 Psig 10 A10) (Row 0 10 ++ [p0u]).
Definition em := tm (cmp (mp cx1 (v 3) (v 9)) mm_). Definition tx_ := trx (v 7) (v 8).
Definition zgu := zgen [cx1; v 0; Sh on2; S1b; em; tx_; v 10; pf (sm_ on17 (us_e on17)); ha [cx1; v 3; Sh on2; S1b; v 9; v 0; v 4; pf (us_e on17); us1]; TR s13; bet2 TRC (Row 0 9 ++ [trb])].
Definition baseu := let w := WB cx1 cx1 (Sh on2) (v 0) em tx_ (v 10) in let bu := BU cx1 cx1 (Sh on2) (v 0) em tx_ (v 10) in let F := opP in
  let l := comp cx1 cx1 (Sh on2) (v 0) em in let r := comp cx1 cx1 (Sh on2) (v 0) tx_ in
  tr2 cx1 (v 0) l r (lhs_of Cu1) p0u (RU on17) nbu (tr2 cx1 (v 0) l r p0u bu (RU on17) w (csy (eqn cx1 (v 0) l r (RU on17)) (eqn cx1 (v 0) l r bu) zgu)).
Definition Ru := former (n_st (mk_st s_nat true 7 0)) (over_frame (Brep.take 10 Psig) A10 Cu) (list_sub (Row 0 17 ++ [baseu])).
(* 3. The fused lift for a morphism of points, from the agreement of section 1 *)
Section PiMor.
Context (sg ta : list (Tm name)) (h hx : Tm name) (eps : eq_ (K := name)) (AA : Tm name).
Definition l17_ he_ := Row 0 7 ++ sg ++ firstn 3 ta ++ [h; hx; he_].
Definition hee := raw_e (l17_ (v 0)) eps.
Definition l17 := l17_ hee.
Definition C1' := C1_ l17. Definition C2' := C2_ l17.
Definition Shm' := mp C1' C2' (shl l17).
Definition ut_ (s : list (Tm name)) : eq_ := eqn (CX (nt s 0) (nt s 1)) (v 0) (tm (cmp (mp (CX (nt s 0) (nt s 1)) (v 3) (nt s 2)) mm_)) (trx (nt s 0) (nt s 1)) (nt s 3).
Definition sde := sm_ l17 eps.
Definition trr : eq_ := TR17 l17.
Definition buu := buq Shm' (ut_ ta).
Definition A_ty := sol_ty (ut_ sg) sde trr buu.
(* the usual cell of the raw one *)
Definition uoe := let f := nt sg 2 in let s1 := S1_ l17 in
  under (Dq [ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 5) (s1f (v 0) (v 1) (v 4)); eqv (ob 0 1) (v 4) (v 6)]) (eqv (ob 0 1) (v 4) (v 6))
   (let a := eqn (v 0) (v 1) (v 4) (s1f (v 0) (v 1) (v 4)) (aft (v 0) (v 1) (v 4)) in let c := eqn (v 0) (v 1) (v 5) (s1f (v 0) (v 1) (v 4)) (v 7) in let e := eqn (v 0) (v 1) (v 4) (v 6) (v 8) in pf (path a [turn c; path c [turn a; e]])) (v 8)
   [C1'; v 3; s1; S1b_ l17; f; lhs (cone l17); rhs eps; pf (cone l17); pf eps].
(* side is a function of the cell *)
Definition sidc F q0 h0 S0 W1 W' h x1 a b r := let U k := pf (side (v 1) (v 3) (v 4) (mp (v 0) (v 5) (v 6)) (eqn (v 0) (v 1) (v 2) (comp (v 0) (v 5) (v 6) (v 1) (v 7)) (v k)) (mp (v 5) (v 1) (v 7))) in
  let o := comp (v 0) (v 5) (v 6) (v 1) (v 7) in
  under [star; star; ob 0 1; star; ob 1 3; star; ob 0 5; ob 5 1; eqv (ob 0 1) (v 2) o; eqv (ob 0 1) (v 2) o; eqv (eqv (ob 0 1) (v 2) o) (v 8) (v 9)]
   (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 5) (v 6) (v 3) (comp (v 5) (v 1) (v 7) (v 3) (v 4)))) (U 8) (U 9)
   [W1; F; q0; S0; h0; W'; h; x1; a; b; r].
Definition huu : Tm name := let ar := list_sub l17 in let a' := sm_ l17 (us_e l17) in let a := sde in let b := trr in
  let ru := subst_tm Ru ar in let f' := rhs a in let g' := rhs b in let c := ut_ sg in let ni x := cv C1' (v 0) (lhs a) (lhs b) (nt sg 3) f' (pf x) g' (pf b) in
  let k y := eqn C1' (v 0) f' g' y in let ut' := ut_ ta in
  let wn := whiskN n_cell [false] C1' C2' (shl l17) (v 0) [(lhs ut', rhs ut')] (nt ta 3) in
  let w := WB C1' C2' (shl l17) (v 0) (lhs ut') (rhs ut') (nt ta 3) in
  let sc := sidc (v 3) (nt sg 2) (v 4) (v 0) C1' C2' (shl l17) (nt ta 2) (pf (us_e l17)) (pf eps) uoe in
  let nn' := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 6); eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 8) (v 9)] (eqv (ob 0 1) (v 5) (v 6))
     (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 6) (v 7)) (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 6) (v 7)) [C1'; v 0; lhs a; lhs b; nt sg 3; f'; g'; pf b; pf a'; pf a; sc] in
  let un := unsolve (l4 c a b buu ++ [AA]) in
  let raw := subst_tm (lhs_of Cu) ar in
  ctr ru (ctr nn' (ctr un (csy (k wn) buu w) (k (ni a)) buu (k wn)) (k (ni a')) (k (ni a)) (k wn)) (k raw) (k (ni a')) (k wn).
Definition hsP := [h; hx; hee; huu].
Definition Pfuse := fuse_ 7 Psig (Row 0 7) sg ta hsP.
Definition Pat := subst_tm (fuse_at_g 7 Psig 8 (v 1)) (list_sub (Row 0 7 ++ sg ++ ta ++ hsP)).
End PiMor.
Definition M5a := fold_left (@extend name) (map (fun i => match lookup Psig (7 + i) with Some A => subst_ty A (list_sub (Row 0 7 ++ Row 11 4)) | None => star end) (seq 0 4)) Psig.
Definition s5 := Row 7 4. Definition t5 := Row 11 4.
Definition hxT := match lookup M2 12 with Some A => subst_ty A (list_sub (Row 0 9 ++ [v 11; v 12; v 15])) | None => star end.
Definition ev5 := eqn cx1 (v 3) (v 9) (tm (cmp (mp cx1 (CX (v 11) (v 12)) (shl (l17_ s5 t5 (v 15) (v 16) (v 0)))) (mp (CX (v 11) (v 12)) (v 3) (v 13)))) (v 17).
Definition M5 := fold_left (@extend name) [hom (v 7) (v 11); hxT; eq_ty ev5; A_ty s5 t5 (v 15) (v 16) ev5] M5a.
Definition PF5 := Pfuse s5 t5 (v 15) (v 16) ev5 (v 18).
(* the agreement in the form of the last structure *)
Definition Dpb : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); ob 0 2; ob 0 2; eqv (ob 0 2) (v 7) (v 8); eqv (ob 0 2) (v 8) (comp (v 0) (v 1) (v 3) (v 2) (v 5))].
Definition pbs := let u1 := eqvv 0 2 (v 7) (v 8) 9 in let h := mpv 0 1 3 in let TR := eqvv 0 2 (v 8) (comp (v 0) (v 1) (v 3) (v 2) (v 5)) 10 in let u2 := eqvv 1 2 (v 4) (v 5) 6 in
  (path u1 [TR; turn (pre_ h u2)], path u1 [TR; turn (buq h u2)]).
Definition agreeA := let S := Shm g13 in under Dpb (eq_ty (fst pbs)) (pf (fst pbs)) (pf (snd pbs)) [cx1; cx2; v 0; tm S; lhs u2e_; rhs u2e_; pf u2e_; lhs u1e; rhs u1e; pf u1e; TR g13].
Definition Agr3 := let k y := eqn (from sideu) (to sideu) (lhs sideu) (rhs sideu) y in ctr agree3 agreeA sideu (k (pf (path u1e [TRm g13; turn (pre_ (Shm g13) u2e_)]))) (k (pf (path u1e [TRm g13; turn (buq (Shm g13) u2e_)]))).
Definition pt := [v 7; v 8; e_of (v 7) (v 8) (v 9); pf (pu (v 7) (v 8) (v 9) (v 10))].
Definition aM5 := firstn 9 (Row 0 9) ++ [e_of (v 7) (v 8) (v 15); pf u1e; v 9; v 10; e_of (v 9) (v 10) (v 16); pf u2e_; v 11; v 12; pf eps; Agr3].
Definition Pat5 := Pat s5 t5 (v 15) (v 16) ev5 (v 18).
Definition hsP5 := hsP s5 t5 (v 15) (v 16) ev5 (v 18).
(* Π and its maps to S, and the two points *)
Definition gPi gs k := nt (Pall gs) (k - 7).
Definition xPi3 := mp PP (v 1) (gPi gP 8).
Definition pt1 := firstn 4 (skipn 7 aM5). Definition pt2 := firstn 4 (skipn 11 aM5).
Definition FUe t := eqn (v 7) PP (comp (v 7) (v 9) (v 11) PP (lft 7 Psig gP pt2)) (lft 7 Psig gP pt1) t.
Definition FA_ty t := let e := post_ (FUe t) xPi3 in let h := mpv 7 9 11 in
  eqv (eq_ty e) (pf e) (pf (path (assoc h (mp (v 9) PP (lft 7 Psig gP pt2)) xPi3) [pre_ h (turn (lk 7 Psig gP pt2 8 (v 1))); turn (usual_op 7 Psig 8 gP pt1 pt2 [v 11; v 12] (v 1)); lk 7 Psig gP pt1 8 (v 1)])).
Definition FU := sub_ (pf PF5) aM5. Definition FA := sub_ Pat5 aM5.
Definition PatT := let e := post_ PF5 (mp (Uo 7 Psig (Row 0 7)) (v 1) (gn 7 Psig (Row 0 7) 8)) in eqv (eq_ty e) (pf e) (pf (at_k' 7 Psig (Row 0 7) s5 t5 hsP5 8 (v 1))).
Lemma Psig_ok : ok_ctx name T Psig. Proof. apply closed_sound. vmc. Qed.
Lemma M3_ok : ok_ctx name T M3. Proof. apply closed_sound. vmc. Qed.
Lemma M5_ok : ok_ctx name T M5. Proof. apply closed_sound. vmc. Qed.
Lemma aM5_ok : ok_sub name T M3 (list_sub aM5) M5. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Theorem point_agree : ok_tm name T M3 Agr3 (typ M5 18 aM5). Proof. apply ctm_sound. vmc. Qed.
Theorem point_fuse : ok_tm name T M3 FU (eq_ty (FUe FU)).
Proof. assert (a : good M5 PF5) by (apply good_sound; vmc). refine (put _ _ _ _ _ _ M5_ok aM5_ok a _). vmc. Qed.
Theorem point_fuse_at : ok_tm name T M3 FA (FA_ty FU).
Proof. assert (a : ok_tm name T M5 Pat5 PatT) by (apply ctm_sound; vmc). refine (put _ _ _ _ _ _ M5_ok aM5_ok a _). vmc. Qed.

Print Assumptions point_agree. Print Assumptions point_fuse. Print Assumptions point_fuse_at.
