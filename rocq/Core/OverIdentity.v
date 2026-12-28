(* A cocartesian arrow is invertible at every point where it lies over an identity.

   Let p : E → X and a : u → v between maps T → E, with an inverse of χ(a) (Core/FibData.v). Let
   t : W → T, and b : (t ; u) ; p ≡ (t ; v) ; p with |b| ≡ (t ◃ a) ▹ p. Then there is
   ā : t ; u ≡ t ; v with |ā| ≡ t ◃ a ([over_identity]).

   1. The parts k and r of a point (t, e, m, k, r) of R(a) are determined by m, since (t ◃ a) ▹ p
      is invertible ([to_canon], [by_m]).
   2. For a morphism h of structures, the cell entry m is h ◃ m′ carried along the other
      entries ([cell_n]).
   3. The point (t, t ; u, 1) of R(a), moved along the inverse of χ(a), is F : t ; v → t ; u with
      (t ◃ a) ; F ≡ 1 ([fac_ok]).
   4. F ; (t ◃ a) and 1 agree after t ◃ a, so their points of L(v) are joined by some ζ. So
      F ; (t ◃ a) is ≡ 1 moved along two cells X, X′ of type ≡ ([same_w]). What these are is not
      needed.
   5. So t ◃ a has a right inverse, and F ; (t ◃ a) is |λ|, so t ◃ a has a left inverse too.
   In the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.DescExamples Core.Equations.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation ar := (arrow_of n_cell).
Local Ltac computed := apply ck_sound; vm_cast_no_check (eq_refl true).
(* E, X, p, T, u, v, a : u → v, the inverse of χ(a), W, t, b, |b| ≡ (t ◃ a) ▹ p *)
Definition xp W (e : Tm name) := comp W (v 0) e (v 1) (v 2).
Definition tu W t := comp W (v 3) t (v 0) (v 4). Definition tv W t := comp W (v 3) t (v 0) (v 5).
Definition Yt W t := whisker W (v 0) (tu W t) (tv W t) (lwhisker W (v 3) t (v 0) (v 4) (v 5) (v 6)) (v 1) (v 2).
Definition Hu := tu (v 9) (v 10). Definition Hv := tv (v 9) (v 10). Definition ta := lwhisker (v 9) (v 3) (v 10) (v 0) (v 4) (v 5) (v 6).
Definition Pa : Ctx name := let H := hom (v 9) (v 1) in ctx_of [star; star; ob 0 1; star; ob 3 0; ob 3 0; arr (ob 3 0) (v 4) (v 5);
  cocart1 n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6); cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7);
  star; ob 9 3; eqv H (xp (v 9) Hu) (xp (v 9) Hv); eqv (arr H (xp (v 9) Hu) (xp (v 9) Hv)) (ar H (xp (v 9) Hu) (xp (v 9) Hv) (v 11)) (Yt (v 9) (v 10))].
Definition gL := [v 3; v 0; v 5]. Definition gR := [v 0; v 1; v 2; v 3; v 4; v 5; v 6].
Definition toL l := last_lift n_st 3 out_sig gL l. Definition toR l := last_lift n_st 7 cocart_sig gR l.
(* then e, m, k, r *)
Definition PL : Ctx name := extend (extend Pa (ob 9 0)) (arr (ob 9 0) Hu (v 13)).
Definition PR : Ctx name := let M := whisker (v 9) (v 0) Hu (v 13) (v 14) (v 1) (v 2) in let H := hom (v 9) (v 1) in
  extend (extend PL (arr H (xp (v 9) Hv) (xp (v 9) (v 13)))) (eqv (arr H (xp (v 9) Hu) (xp (v 9) (v 13))) M (comp2 (v 9) (v 1) (xp (v 9) Hu) (xp (v 9) Hv) (Yt (v 9) (v 10)) (xp (v 9) (v 13)) (v 15))).
(* W, X, m₀, m₁, β, Y, |β| ≡ Y, e′, M : m₀ → e′, k : m₁ → e′, r : M ≡ Y ; k *)
Definition Dk : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); cl 0 1 2 3; eqv (cl 0 1 2 3) (ar (ob 0 1) (v 2) (v 3) (v 4)) (v 5); ob 0 1; cl 0 1 2 7; cl 0 1 3 7; eqv (cl 0 1 2 7) (v 8) (cc 0 1 2 3 5 7 9)].
Definition k0 : Tm name := comp2 (v 0) (v 1) (v 3) (v 2) (ar (ob 0 1) (v 3) (v 2) (sym_ n_cell (v 0) (v 1) (v 2) (v 3) (v 4))) (v 7) (v 8).
Definition Yk k := comp2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) k.
Definition r0 := under (firstn 9 Dk) (cl 0 1 2 7) (v 8) (Yk k0) (map v (seq 0 9)).
Definition kap := under Dk (cl 0 1 3 7) (v 9) k0 (map v (seq 0 11)).
Definition rho := under Dk (eqv (cl 0 1 2 7) (v 8) (Yk k0)) (trans_ n_cell (v 0) (v 1) (v 2) (v 7) (v 8) (Yk (v 9)) (Yk k0) (v 10) (cong_r n_cell (v 0) (v 1) (v 2) (v 3) (v 7) (v 5) (v 9) k0 kap)) r0 (map v (seq 0 11)).
Definition sk e m := [v 9; v 1; xp (v 9) Hu; xp (v 9) Hv; v 11; Yt (v 9) (v 10); v 12; xp (v 9) e; whisker (v 9) (v 0) Hu e m (v 1) (v 2)].
Definition at_ s (t : Tm name) := subst_tm t (list_sub s).
(* the point of R given by t, e and m alone *)
Definition canon e m := [v 9; v 10; e; m; at_ (sk e m) k0; at_ (sk e m) r0].
Definition sg := sk (v 13) (v 14).
Definition HR := hom (v 9) (Ro n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Definition to_canon := change n_cell PR (fun k r => toR [v 9; v 10; v 13; v 14; k; r]) HR (v 9) (v 1) (nt sg 2) (nt sg 3) (nt sg 7) (nt sg 5) (nt sg 8)
  (at_ sg k0) (at_ (sg ++ [v 15; v 16]) kap) (at_ sg r0) (at_ (sg ++ [v 15; v 16]) rho).
Definition by_m (m' q : Tm name) := ind n_cell PL (arr (ob 9 0) Hu (v 13)) (v 14) (eqv HR (toR (canon (v 13) (v 14))) (toR (canon (v 13) (v 15)))) false
  (list_sub (map v (seq 0 15) ++ [m'; q; refl_ n_cell HR (toR (canon (v 13) (v 14)))])).

(* 2. A morphism h : σ → τ of structures with entries t : W → T, e : W → E and a cell m : t ; c → e
   (c fixed) has t ≡ h ; t′, e ≡ h ; e′ and m ≡ h ◃ m′, carried along these *)
Section Cell.
Context (q : nat) (S0 : Ctx name) (iE iT ic : nat).
Let m := len S0 - q.
Let W := v q. Let W' := v (q + m). Let h := v (q + m + m).
Definition Cn (C : Ty name) (sg ta hs ps : list (Tm name)) p := former (n_st (mk_st s_nat true q 0)) (d_ctx S0 [] (d_ty C d_nil)) (list_sub (ps ++ sg ++ ta ++ hs ++ [p])).
Definition Cb (C : Ty name) (sg ps : list (Tm name)) p := former (n_st (mk_st s_nat_beta true q 0)) (d_ctx S0 [] (d_ty C d_nil)) (list_sub (ps ++ sg ++ [p])).
Definition Cend i := eqv (hom W (v (if Nat.eqb i 1 then iT else iE))) (v (q + i)) (comp W W' h (v (if Nat.eqb i 1 then iT else iE)) (v (q + m + i))).
Definition endn i sg ta hs ps := Cn (Cend i) sg ta hs ps (unit_r (nt sg 0) (nt ps (if Nat.eqb i 1 then iT else iE)) (nt sg i)).
Definition endb i sg ps := Cb (Cend i) sg ps (unit_r (nt sg 0) (nt ps (if Nat.eqb i 1 then iT else iE)) (nt sg i)).
(* t ≡ h ; t′ gives t ; c ≡ h ; (t′ ; c) *)
Definition after_c (W0 T0 t V k t' E0 c x : Tm name) := under [star; star; ob 0 1; star; ob 0 3; ob 3 1; eqv (ob 0 1) (v 2) (comp (v 0) (v 3) (v 4) (v 1) (v 5)); star; ob 1 7] (ob 0 7)
  (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 3) (v 4) (v 7) (comp (v 3) (v 1) (v 5) (v 7) (v 8))) [W0; T0; t; V; k; t'; x; E0; c].
Definition carried_m (W0 V k E0 T0 c t t' e e' m' et ee : Tm name) := carry W0 E0 (comp W0 T0 t E0 c) e (comp W0 V k E0 (comp V T0 t' E0 c)) (comp W0 V k E0 e') (after_c W0 T0 t V k t' E0 c et) ee
  (lwhisker W0 V k E0 (comp V T0 t' E0 c) e' m').
Definition gv k := map v (seq k m). Definition pv := map v (seq 0 q).
Definition Cm : Ty name := let et := endn 1 (gv q) (gv (q + m)) (gv (q + m + m)) pv in let ee := endn 2 (gv q) (gv (q + m)) (gv (q + m + m)) pv in
  eqv (arr (hom W (v iE)) (comp W (v iT) (v (q + 1)) (v iE) (v ic)) (v (q + 2))) (v (q + 3)) (carried_m W W' h (v iE) (v iT) (v ic) (v (q + 1)) (v (q + m + 1)) (v (q + 2)) (v (q + m + 2)) (v (q + m + 3)) et ee).
Definition base_m (s : list (Tm name)) := let one_ := unit_ star (v 0) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; eqv (ob 0 1) (v 2) (comp (v 0) (v 0) one_ (v 1) (v 2)); eqv (eqv (ob 0 1) (v 2) (comp (v 0) (v 0) one_ (v 1) (v 2))) (v 5) (unit_r (v 0) (v 1) (v 2));
     eqv (ob 0 1) (v 3) (comp (v 0) (v 0) one_ (v 1) (v 3)); eqv (eqv (ob 0 1) (v 3) (comp (v 0) (v 0) one_ (v 1) (v 3))) (v 7) (unit_r (v 0) (v 1) (v 3))]
    (cl 0 1 2 3) (v 4) (carry (v 0) (v 1) (v 2) (v 3) (comp (v 0) (v 0) one_ (v 1) (v 2)) (comp (v 0) (v 0) one_ (v 1) (v 3)) (v 5) (v 7) (lwhisker (v 0) (v 0) one_ (v 1) (v 2) (v 3) (v 4))) s.
(* the cell of t ; c at 1 is the unit coherence, if that of t is *)
Definition base_c (W0 T0 E0 c t x hx : Tm name) := let one_ := unit_ star (v 0) in
  under [star; star; star; ob 1 2; ob 0 1; eqv (ob 0 1) (v 4) (comp (v 0) (v 0) one_ (v 1) (v 4)); eqv (eqv (ob 0 1) (v 4) (comp (v 0) (v 0) one_ (v 1) (v 4))) (v 5) (unit_r (v 0) (v 1) (v 4))]
    (eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (comp (v 0) (v 0) one_ (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3))))
    (after_c (v 0) (v 1) (v 4) (v 0) one_ (v 4) (v 2) (v 3) (v 5)) (unit_r (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3))) [W0; T0; E0; c; t; x; hx].
Definition onesn sg ps : list (Tm name) := map (fun i => subst_tm (one_at n_st n_cell Kernel.bare_same Kernel.multimap q S0 i) (list_sub (ps ++ sg))) (seq q m).
Definition cell_n sg ta hs ps := let W0 := nt sg 0 in let T0 := nt ps iT in let E0 := nt ps iE in let c := nt ps ic in let t := nt sg 1 in
  let et := endn 1 sg sg (onesn sg ps) ps in
  Cn Cm sg ta hs ps (base_m [W0; E0; comp W0 T0 t E0 c; nt sg 2; nt sg 3; after_c W0 T0 t W0 (unit_ star W0) t E0 c et; base_c W0 T0 E0 c t et (endb 1 sg ps); endn 2 sg sg (onesn sg ps) ps; endb 2 sg ps]).
(* over the parameters, σ, τ, h *)
Definition gen_mor := ncx n_st n_cell Kernel.bare_same Kernel.multimap q S0 (len S0).
End Cell.
Definition test q S0 iE iT ic := ck (gen_mor q S0) (cell_n q S0 iE iT ic (gv q S0 q) (gv q S0 (len S0)) (gv q S0 (len S0 + (len S0 - q))) (pv q)) (Cm q S0 iE iT ic).

(* 3. Every (t, e, m : t ; u → e, k, r) factors through t ◃ a *)
Local Notation cmp := (@cmp name). Local Notation mp := (@mp name).
Local Notation path := (path n_cell). Local Notation turn := (EquationCells.turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Definition ok (e : eq_ (K := name)) := ck Pa (pf e) (eq_ty e).
Definition Lall := last_all n_st 3 out_sig gL. Definition Rall := last_all n_st 7 cocart_sig gR.
Definition Lx := nt Lall 0. Definition Rx := nt Rall 0.
Definition m_of W t e w := comp2 W (v 0) (tu W t) (tv W t) (lwhisker W (v 3) t (v 0) (v 4) (v 5) (v 6)) e w.
Definition chi_of (l : list (Tm name)) := let W := nt l 0 in let t := nt l 1 in let e := nt l 2 in let w := nt l 3 in
  [W; t; e; m_of W t e w; whisker W (v 0) (tv W t) e w (v 1) (v 2); chi_r n_cell W (v 0) (tu W t) (tv W t) (lwhisker W (v 3) t (v 0) (v 4) (v 5) (v 6)) e w (v 1) (v 2)].
Definition ch := mp Lx Rx (toR (chi_of Lall)).
Example ch_is : tm ch = chi n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6). Proof. vm_compute. reflexivity. Qed.
Definition Dd : list (Ty name) := [star; star; eqv star (v 0) (v 1); ob 0 1; eqv (ob 0 1) (ar star (v 0) (v 1) (v 2)) (v 3)].
Definition back_ := ar star (v 1) (v 0) (under [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) (map v (seq 0 3))).
Definition dargs := [Lx; Rx; v 7; tm ch; v 8].
Definition ss := mp Rx Lx (at_ dargs back_).
Definition s_ch := eqn Rx Rx (tm (cmp ss ch)) (unit_ star Rx) (under Dd (ob 1 1) (comp (v 1) (v 0) back_ (v 1) (v 3)) (unit_ star (v 1)) dargs).
Definition ch_s := eqn Lx Lx (tm (cmp ch ss)) (unit_ star Lx) (under Dd (ob 0 0) (comp (v 0) (v 1) (v 3) (v 0) back_) (unit_ star (v 0)) dargs).
(* W, L, R, X, y, χ, ρ, z : y ; χ ≡ ρ, f : R → X, f_L ≡ χ ; f, f₀ ≡ ρ ; f give f₀ ≡ y ; f_L *)
Definition D4 : list (Ty name) := [star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 6); ob 2 3; ob 1 3; eqv (ob 1 3) (v 9) (comp (v 1) (v 2) (v 5) (v 3) (v 8));
  ob 0 3; eqv (ob 0 3) (v 11) (comp (v 0) (v 2) (v 6) (v 3) (v 8))].
Definition h4 s := under D4 (ob 0 3) (v 11) (comp (v 0) (v 1) (v 4) (v 3) (v 9)) s.
(* t ; c for h4 *)
Definition D5 : list (Ty name) := D4 ++ [star; ob 3 13].
Definition h5 s := under D5 (eqv (ob 0 13) (comp (v 0) (v 3) (v 11) (v 13) (v 14)) (comp (v 0) (v 1) (v 4) (v 13) (comp (v 1) (v 3) (v 9) (v 13) (v 14))))
  (after_c (v 0) (v 3) (v 11) (v 1) (v 4) (v 9) (v 13) (v 14) (h4 (map v (seq 0 13))))
  (h4 [v 0; v 1; v 2; v 13; v 4; v 5; v 6; v 7; comp (v 2) (v 3) (v 8) (v 13) (v 14); comp (v 1) (v 3) (v 9) (v 13) (v 14); after_c (v 1) (v 3) (v 9) (v 2) (v 5) (v 8) (v 13) (v 14) (v 10);
     comp (v 0) (v 3) (v 11) (v 13) (v 14); after_c (v 0) (v 3) (v 11) (v 2) (v 6) (v 8) (v 13) (v 14) (v 12)]) s.
Section Factor.
Context (sg : list (Tm name)).
Let W := nt sg 0. Let t := nt sg 1. Let e := nt sg 2. Let m := nt sg 3.
Definition rh := mp W Rx (toR sg).
Definition hsR s := last_lifts n_st 7 cocart_sig gR s.
Definition eR i s := endn 7 cocart_sig 0 3 i s Rall (hsR s) gR.
Definition y_ := cmp rh ss.
Definition z_ := path (assoc rh ss ch) [pre_ rh s_ch; one_r rh].
Definition h4_ X i := let j := if Nat.eqb i 1 then 1 else 2 in [W; Lx; Rx; X; tm y_; tm ch; tm rh; pf z_; nt Rall j; nt Lall j; eR i (chi_of Lall); nt sg j; eR i sg].
Definition ht := h4 (h4_ (v 3) 1). Definition he := h4 (h4_ (v 0) 2).
Definition yN (c : Tm name) := after_c W (v 3) t Lx (tm y_) (nt Lall 1) (v 0) c ht.
Definition fac := carry W (v 0) (tv W t) e (comp W Lx (tm y_) (v 0) (tv Lx (nt Lall 1))) (comp W Lx (tm y_) (v 0) (nt Lall 2)) (yN (v 5)) he
  (lwhisker W Lx (tm y_) (v 0) (tv Lx (nt Lall 1)) (nt Lall 2) (nt Lall 3)).
(* t ◃ a ≡ y ◃ (t_L ◃ a), carried *)
Definition Dt : list (Ty name) := [star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (v 6) (comp (v 0) (v 1) (v 4) (v 2) (v 5)); ob 2 3; ob 2 3; cl 2 3 8 9].
Definition f1 := under Dt (arr (ob 0 3) (comp (v 0) (v 2) (v 6) (v 3) (v 8)) (comp (v 0) (v 2) (v 6) (v 3) (v 9))) (lwhisker (v 0) (v 2) (v 6) (v 3) (v 8) (v 9) (v 10))
  (let n i := comp (v 1) (v 2) (v 5) (v 3) (v i) in carry (v 0) (v 3) (comp (v 0) (v 2) (v 6) (v 3) (v 8)) (comp (v 0) (v 2) (v 6) (v 3) (v 9)) (comp (v 0) (v 1) (v 4) (v 3) (n 8)) (comp (v 0) (v 1) (v 4) (v 3) (n 9))
     (after_c (v 0) (v 2) (v 6) (v 1) (v 4) (v 5) (v 3) (v 8) (v 7)) (after_c (v 0) (v 2) (v 6) (v 1) (v 4) (v 5) (v 3) (v 9) (v 7)) (lwhisker (v 0) (v 1) (v 4) (v 3) (n 8) (n 9) (lwhisker (v 1) (v 2) (v 5) (v 3) (v 8) (v 9) (v 10))))
  [W; Lx; v 3; v 0; tm y_; nt Lall 1; t; ht; v 4; v 5; v 6].
(* W, L, E, y, N₀, N₁, e_L, A, w, n₀, s₀, n₁, s₁, e, s_e, T, T ≡ y ◃ A *)
Definition yo i := comp (v 0) (v 1) (v 3) (v 2) (v i).
Definition cy a b sa sb a' b' x := carry (v 0) (v 2) (v a) (v b) (yo a') (yo b') (v sa) (v sb) (lwhisker (v 0) (v 1) (v 3) (v 2) (v a') (v b') x).
Definition D6 : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 1 2; cl 1 2 4 5; cl 1 2 5 6; ob 0 2; eqv (ob 0 2) (v 9) (yo 4); ob 0 2; eqv (ob 0 2) (v 11) (yo 5); ob 0 2; eqv (ob 0 2) (v 13) (yo 6);
  cl 0 2 9 11; eqv (cl 0 2 9 11) (v 15) (cy 9 11 10 12 4 5 (v 7))].
Definition g2_ := cy 9 13 10 14 4 6 (cc 1 2 4 5 7 6 8).
Definition f2_ := under D6 (cl 0 2 9 13) (comp2 (v 0) (v 2) (v 9) (v 11) (v 15) (v 13) (cy 11 13 12 14 5 6 (v 8))) g2_
  [W; Lx; v 0; tm y_; tu Lx (nt Lall 1); tv Lx (nt Lall 1); nt Lall 2; lwhisker Lx (v 3) (nt Lall 1) (v 0) (v 4) (v 5) (v 6); nt Lall 3; tu W t; yN (v 4); tv W t; yN (v 5); e; he; lwhisker W (v 3) t (v 0) (v 4) (v 5) (v 6); f1].
(* W, L, R, E, y, χ, ρ, z, N_R, e_R, m_R, N, q_N, e_L, q_e, M, M ≡ χ ◃ m_R, n, p_n, e, p_e, m, m ≡ ρ ◃ m_R, s ≡ h4 *)
Definition cr a b sa sb W0 V k := let o i := comp (v W0) (v V) (v k) (v 3) (v i) in carry (v W0) (v 3) (v a) (v b) (o 8) (o 9) (v sa) (v sb) (lwhisker (v W0) (v V) (v k) (v 3) (v 8) (v 9) (v 10)).
Definition h4N := h4 (map v [0; 1; 2; 3; 4; 5; 6; 7; 8; 11; 12; 17; 18]). Definition h4e := h4 (map v [0; 1; 2; 3; 4; 5; 6; 7; 9; 13; 14; 19; 20]).
Definition D7 : list (Ty name) := firstn 8 D4 ++ [ob 2 3; ob 2 3; cl 2 3 8 9; ob 1 3; eqv (ob 1 3) (v 11) (comp (v 1) (v 2) (v 5) (v 3) (v 8)); ob 1 3; eqv (ob 1 3) (v 13) (comp (v 1) (v 2) (v 5) (v 3) (v 9));
  cl 1 3 11 13; eqv (cl 1 3 11 13) (v 15) (cr 11 13 12 14 1 2 5); ob 0 3; eqv (ob 0 3) (v 17) (comp (v 0) (v 2) (v 6) (v 3) (v 8)); ob 0 3; eqv (ob 0 3) (v 19) (comp (v 0) (v 2) (v 6) (v 3) (v 9));
  cl 0 3 17 19; eqv (cl 0 3 17 19) (v 21) (cr 17 19 18 20 0 2 6); eqv (ob 0 3) (v 17) (comp (v 0) (v 1) (v 4) (v 3) (v 11)); eqv (eqv (ob 0 3) (v 17) (comp (v 0) (v 1) (v 4) (v 3) (v 11))) (v 23) h4N].
Definition cellR s := cell_n 7 cocart_sig 0 3 4 s Rall (hsR s) gR.
Definition eN s := after_c (nt s 0) (v 3) (nt s 1) Rx (toR s) (nt Rall 1) (v 0) (v 4) (eR 1 s).
Definition f3 := let o i := comp (v 0) (v 1) (v 4) (v 3) (v i) in
  under D7 (cl 0 3 17 19) (carry (v 0) (v 3) (v 17) (v 19) (o 11) (o 13) (v 23) h4e (lwhisker (v 0) (v 1) (v 4) (v 3) (v 11) (v 13) (v 15))) (v 21)
   [W; Lx; Rx; v 0; tm y_; tm ch; tm rh; pf z_; tu Rx (nt Rall 1); nt Rall 2; nt Rall 3; tu Lx (nt Lall 1); eN (chi_of Lall); nt Lall 2; eR 2 (chi_of Lall); nt (chi_of Lall) 3; cellR (chi_of Lall);
    tu W t; eN sg; e; eR 2 sg; m; cellR sg; yN (v 4); h5 (h4_ (v 3) 1 ++ [v 0; v 4])].
Definition mid := subst_tm g2_ (list_sub [W; Lx; v 0; tm y_; tu Lx (nt Lall 1); tv Lx (nt Lall 1); nt Lall 2; lwhisker Lx (v 3) (nt Lall 1) (v 0) (v 4) (v 5) (v 6); nt Lall 3; tu W t; yN (v 4); tv W t; yN (v 5); e; he]).
Definition fac_ok := trans_ n_cell W (v 0) (tu W t) e (m_of W t e fac) mid m f2_ f3.
End Factor.
(* At e = t ; u and m = 1 *)
Definition HB := hom (v 9) (v 0).
Definition idc (c : Tm name) := unit_ HB c.
Definition s1 := canon Hu (idc Hu).

(* 4. If (t ◃ a) ; w ≡ (t ◃ a) ; w′ then w ≡ |x| ; w′ ; |x′|⁻¹ for some x : t ; v ≡ t ; v, x′ : e ≡ e *)
(* W, L, E, N, e_L, w : N → e_L, f, g, ζ : f ≡ g, n, s₁, e, s₁′, w₁, –, n′, s₂, e′, s₂′, w₂, – *)
Definition fo f0 i := comp (v 0) (v 1) (v f0) (v 2) (v i).
Definition cf f0 a sa b sb := carry (v 0) (v 2) (v a) (v b) (fo f0 3) (fo f0 4) (v sa) (v sb) (lwhisker (v 0) (v 1) (v f0) (v 2) (v 3) (v 4) (v 5)).
Definition D8 : list (Ty name) := [star; star; star; ob 1 2; ob 1 2; cl 1 2 3 4; ob 0 1; ob 0 1; eqv (ob 0 1) (v 6) (v 7);
  ob 0 2; eqv (ob 0 2) (v 9) (fo 6 3); ob 0 2; eqv (ob 0 2) (v 11) (fo 6 4); cl 0 2 9 11; eqv (cl 0 2 9 11) (v 13) (cf 6 9 10 11 12);
  ob 0 2; eqv (ob 0 2) (v 15) (fo 7 3); ob 0 2; eqv (ob 0 2) (v 17) (fo 7 4); cl 0 2 15 17; eqv (cl 0 2 15 17) (v 19) (cf 7 15 16 17 18)].
Definition g21 := map v (seq 0 21).
Definition Dx : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 0 2; eqv (ob 0 2) (v 7) (fo 4 3); ob 0 2; eqv (ob 0 2) (v 9) (fo 5 3)].
Definition by_ends (l : list nat) (s : list (Tm name)) := under Dx (ob 0 2) (v 7) (v 9) (map (nt s) l).
Definition xn := by_ends [0; 1; 2; 3; 6; 7; 8; 9; 10; 15; 16]. Definition xe := by_ends [0; 1; 2; 4; 6; 7; 8; 11; 12; 17; 18].
Definition same_w s := under D8 (cl 0 2 9 11) (v 13) (carry (v 0) (v 2) (v 9) (v 11) (v 15) (v 17) (xn g21) (xe g21) (v 19)) s.
Section Unique.
Context (w w' kq : Tm name). (* w, w′ : t ; v → t ; v, and kq : (t ◃ a) ; w ≡ (t ◃ a) ; w′ *)
Let W := v 9. Let t := v 10.
Definition la w := mp (v 9) Lx (toL [v 9; v 10; Hv; w]).
Definition la_ch w := eqn (v 9) Rx (tm (cmp (la w) ch)) (toR (chi_of [v 9; v 10; Hv; w])) (natural n_st n_cell 3 out_sig Pa (list_sub gL) Rx (fun l => toR (chi_of l)) [v 9; v 10; Hv; w] Lall (last_lifts n_st 3 out_sig gL [v 9; v 10; Hv; w])).
Definition over l (x : Tm name) := subst_tm x (list_sub (map v (seq 0 13) ++ l)).
Definition mo w := m_of (v 9) (v 10) Hv w.
Definition to_c w := let l := chi_of [v 9; v 10; Hv; w] in eqn (v 9) Rx (toR l) (toR (canon Hv (mo w))) (over (skipn 2 l) to_canon).
Definition by_q := eqn (v 9) Rx (toR (canon Hv (mo w))) (toR (canon Hv (mo w'))) (over [Hv; mo w; mo w'; kq] (by_m (v 15) (v 16))).
Definition same_ch := path (la_ch w) [to_c w; by_q; turn (to_c w'); turn (la_ch w')].
Definition zeta := path (turn (one_r (la w))) [pre_ (la w) (turn ch_s); turn (assoc (la w) ch ss); post_ same_ch ss; assoc (la w') ch ss; pre_ (la w') ch_s; one_r (la w')].
Definition hsL w := last_lifts n_st 3 out_sig gL [v 9; v 10; Hv; w].
Definition eLn i w := endn 3 out_sig 1 0 i [v 9; v 10; Hv; w] Lall (hsL w) gL.
Definition nL w := after_c W (v 3) t Lx (tm (la w)) (nt Lall 1) (v 0) (v 5) (eLn 1 w).
Definition args8 := let a w := [Hv; nL w; Hv; eLn 2 w; w; cell_n 3 out_sig 1 0 2 [W; t; Hv; w] Lall (hsL w) gL] in
  [W; Lx; v 0; tv Lx (nt Lall 1); nt Lall 2; nt Lall 3; tm (la w); tm (la w'); pf zeta] ++ a w ++ a w'.
End Unique.
(* From here on F and its cell are entries, at 13 and 14 *)
Definition Fty := arr HB Hv Hu.
Definition hFty f := eqv (arr HB Hu Hu) (m_of (v 9) (v 10) Hu f) (idc Hu).
Definition Pf : Ctx name := extend (extend Pa Fty) (hFty (v 13)).
Definition F := v 13.
Definition c2 f g x h y := comp2 (v 9) (v 0) f g x h y.
Definition w1 := c2 Hv Hu F Hv ta.
Definition w2 := idc Hv.
Local Notation tr3 f g := (trans_ n_cell (v 9) (v 0) f g).
Local Notation cl_ f g := (arr HB f g).
Definition cas f g x h y k z := cassoc n_cell (v 9) (v 0) f g x h y k z.
Definition sy3 f g x y q := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5)] (cl 0 1 2 3) (v 5) (v 4) [v 9; v 0; f; g; x; y; q].
Definition congc f g h x y q z := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 5) (v 6); cl 0 1 3 4]
  (cl 0 1 2 4) (cc 0 1 2 3 5 4 8) (cc 0 1 2 3 6 4 8) [v 9; v 0; f; g; h; x; y; q; z].
(* A ; (F ; A) ≡ (A ; F) ; A ≡ 1 ; A ≡ A ; 1 *)
Definition kq1 := let a2 := c2 Hu Hu (c2 Hu Hv ta Hu F) Hv ta in
  tr3 Hu Hv (c2 Hu Hv ta Hv w1) a2 (c2 Hu Hv ta Hv w2) (sy3 Hu Hv a2 (c2 Hu Hv ta Hv w1) (cas Hu Hv ta Hu F Hv ta))
   (tr3 Hu Hv a2 (c2 Hu Hu (idc Hu) Hv ta) (c2 Hu Hv ta Hv w2) (congc Hu Hu Hv (c2 Hu Hv ta Hu F) (idc Hu) (v 14) ta)
     (under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (comp2 (v 0) (v 1) (v 2) (v 2) (unit_ (ob 0 1) (v 2)) (v 3) (v 4)) (comp2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 3) (unit_ (ob 0 1) (v 3))) [v 9; v 0; Hu; Hv; ta])).
Definition a8 := args8 w1 w2 kq1.

(* 5. t ◃ a is invertible. X, X′ and their cell are entries, at 15, 16 and 17 *)
Definition Hw_ty x x' := eqv (arr HB Hv Hv) w1 (carry (v 9) (v 0) Hv Hv Hv Hv x x' w2).
Definition Pg : Ctx name := extend (extend (extend Pf (eqv HB Hv Hv)) (eqv HB Hv Hv)) (Hw_ty (v 15) (v 16)).
(* F ; A ≡ X ; 1 ; X′⁻¹ ≡ |λ| *)
Definition D11 : list (Ty name) := let H := ob (K := name) 0 1 in [star; star; ob 0 1; ob 0 1; eqv H (v 2) (v 3); ob 0 1; eqv H (v 5) (v 3)].
Definition lam s := under D11 (ob 0 1) (v 2) (v 5) s.
Definition l11 := [v 9; v 0; Hv; Hv; v 15; Hv; v 16].
Definition lam_ok := under D11 (cl 0 1 2 5) (carry (v 0) (v 1) (v 2) (v 5) (v 3) (v 3) (v 4) (v 6) (unit_ (ob 0 1) (v 3))) (ar (ob 0 1) (v 2) (v 5) (lam (map v (seq 0 7)))) l11.
Definition lm := lam l11.
Definition al := ar HB Hv Hv lm.
Definition w0a := tr3 Hv Hv w1 (carry (v 9) (v 0) Hv Hv Hv Hv (v 15) (v 16) w2) al (v 17) lam_ok.
Definition lb := ar HB Hv Hv (sym_ n_cell (v 9) (v 0) Hv Hv lm).
Definition Fl := c2 Hv Hv lb Hu F.
Definition left_inv := tr3 Hv Hv (c2 Hv Hu Fl Hv ta) (c2 Hv Hv lb Hv w1) (idc Hv) (cas Hv Hv lb Hu F Hv ta)
  (tr3 Hv Hv (c2 Hv Hv lb Hv w1) (c2 Hv Hv lb Hv al) (idc Hv) (cong_r n_cell (v 9) (v 0) Hv Hv Hv lb w1 al w0a)
    (under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (cl 0 1 3 3) (comp2 (v 0) (v 1) (v 3) (v 2) (ar (ob 0 1) (v 3) (v 2) (sym_ n_cell (v 0) (v 1) (v 2) (v 3) (v 4))) (v 3) (ar (ob 0 1) (v 2) (v 3) (v 4))) (unit_ (ob 0 1) (v 3)) [v 9; v 0; Hv; Hv; lm])).
Definition inv_args := list_sub [v 9; v 0; Hu; Hv; ta; Fl; F; left_inv; v 14].
Definition abar := eqv_of n_cell HB inv_args. Definition abar_ok := eqv_arrow n_cell HB inv_args.

(* The theorem *)
Lemma Pa_ok : ok_ctx name T Pa. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Theorem factor_typed : (ok_tm name T Pa (fac s1) Fty * ok_tm name T Pa (fac_ok s1) (hFty (fac s1)))%type.
Proof. split; computed. Qed.
Theorem loops_typed : (ok_ctx name T Pf * ok_tm name T Pf (xn a8) (eqv HB Hv Hv) * ok_tm name T Pf (xe a8) (eqv HB Hv Hv) * ok_tm name T Pf (same_w a8) (Hw_ty (xn a8) (xe a8)))%type.
Proof. split; [split; [split|]|]; [apply closed_sound; vm_compute; reflexivity|computed..]. Qed.
Theorem abar_typed : (ok_ctx name T Pg * ok_tm name T Pg abar (eqv HB Hu Hv) * ok_tm name T Pg abar_ok (eqv (arr HB Hu Hv) (ar HB Hu Hv abar) ta))%type.
Proof. split; [split|]; [apply closed_sound; vm_compute; reflexivity|computed..]. Qed.
Definition s_f := list_sub (map v (seq 0 13) ++ [fac s1; fac_ok s1]).
Definition s_g := list_sub (map v (seq 0 15) ++ [xn a8; xe a8; same_w a8]).
Lemma s_f_ok : ok_sub name T Pa s_f Pf.
Proof.
  destruct factor_typed as [f g]. unfold s_f, list_sub, Pf. cbn [map seq app fold_left].
  apply ok_snoc; [apply ok_snoc; [exact (ids_into name T Pa Pa (fun i A h => h) Pa_ok)|exact f]|exact g].
Qed.
Lemma s_g_ok : ok_sub name T Pf s_g Pg.
Proof.
  destruct loops_typed as [[[w x] y] z]. unfold s_g, list_sub, Pg. cbn [map seq app fold_left].
  apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [exact (ids_into name T Pf Pf (fun i A h => h) w)|exact x]|exact y]|exact z].
Qed.
Definition over_id := subst_tm (subst_tm abar s_g) s_f.
Definition over_id_ok := subst_tm (subst_tm abar_ok s_g) s_f.
Theorem over_identity : (ok_tm name T Pa over_id (eqv HB Hu Hv) * ok_tm name T Pa over_id_ok (eqv (arr HB Hu Hv) (ar HB Hu Hv over_id) ta))%type.
Proof.
  destruct abar_typed as [[wg x] y]. destruct loops_typed as [[[wf _] _] _].
  pose proof (Kernel.kernel_subst _ _ Pg Pf _ _ _ wg s_g_ok x) as x1. pose proof (Kernel.kernel_subst _ _ Pg Pf _ _ _ wg s_g_ok y) as y1.
  split; [exact (Kernel.kernel_subst _ _ Pf Pa _ _ _ wf s_f_ok x1)|exact (Kernel.kernel_subst _ _ Pf Pa _ _ _ wf s_f_ok y1)].
Qed.

Print Assumptions over_identity.
