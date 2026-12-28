(* The gap map of (fill) has a section when g is invertible (spec/kernel-summary.md §8, §11), in the
   kernel's table. For g : G → H let gap(g) : G × ℕ → Lifts(g) send (x, j) to the point g x with the
   constant sphere at x. Over S → ℕ and g with c : G ≡ H and r : |c| ≡ g, there are
     [sect_ok]      sect : Lifts(g) → G × ℕ, which sends (y, j, l, h) to (y ; ḡ, j), for ḡ := |c⁻¹|
     [section_ok]   sect ; gap ≡ 1.
   Proof. sect ; gap is the lift of one structure, by (nat) ([natural], Core/LastLifts.v). It is joined to
   the universal structure (y, j, l, h) in five steps ([chain]), each one use of induction on ≡
   ([fact1] at h, [fact2] at l, [fact3] at y): y ; ḡ ; g becomes y, the constant sphere at y ; ḡ becomes l,
   by h and g ; ḡ ≡ 1, and what is then in the place of h is h ([theta_], [rho_], two coherences that
   contract c and r). The lift of the universal structure is 1, by (unit). S and ℕ are any objects with a
   map S → ℕ here: nothing about spheres is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractInduction Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel Core.MultimapStructuresExamples Core.FibData Core.Equations Core.LastLifts Core.FillFormers.
Import ListNotations.
Local Abbreviation K := mhead.
Local Notation v := (@var K).
Local Notation under := (FibData.under m_rule).
Local Notation path := (path m_rule). Local Notation turn := (turn m_rule).
Local Notation pre_ := (pre_ m_rule). Local Notation post_ := (post_ m_rule). Local Notation assoc := (assoc m_rule).
Definition Row a n := map v (seq a n).
Definition J (P : Ctx K) A x B l y c b := ind m_rule P A x B false (list_sub (l ++ [y; c; b])).

(* Ps par st: the map into Lifts(g) *)
Definition Psi (par sg : list (Tm K)) := last_lift m_st 6 Elift par sg.
Definition LL par := at_head m_st s_form false 6 6 (sig_ix Elift) (list_sub par).
Definition nt (l : list (Tm K)) i := nth i l (v 0).
Definition Vat par W j := Cx (nt par 0) (nt par 1) (nt par 2) W j.
Definition cd par W j := mp (K := K) (Vat par W j) W (ccd (nt par 0) (nt par 1) (nt par 2) W j).
Definition gm par := mp (K := K) (nt par 3) (nt par 4) (nt par 5).
Definition PsT par sg sg' := eqv (hom (nt sg 0) (LL par)) (Psi par sg) (Psi par sg').
Definition g6 := Row 0 6.
Definition hT := match lookup Elift 10 with Some A => A | None => star end.
Definition lT := match lookup Elift 9 with Some A => A | None => star end.
Definition yT := match lookup Elift 7 with Some A => A | None => star end.
(* h ≡ h' *)
Definition fact1 par sg h' rho := J Elift hT (v 10) (PsT g6 (Row 6 5) (Row 6 4 ++ [v 11])) (par ++ sg) h' rho (refl_ m_rule (hom (nt sg 0) (LL par)) (Psi par sg)).
(* the cell h as an equation *)
Definition hE par sg := eqn (K := K) (Vat par (nt sg 0) (nt sg 2)) (nt par 4) (tm (cmp (mp (Vat par (nt sg 0) (nt sg 2)) (nt par 3) (nt sg 3)) (gm par)))
   (tm (cmp (cd par (nt sg 0) (nt sg 2)) (mp (nt sg 0) (nt par 4) (nt sg 1)))) (nt sg 4).
Definition lE par sg l' k := eqn (K := K) (Vat par (nt sg 0) (nt sg 2)) (nt par 3) (nt sg 3) l' k.
Definition yE par sg y' u := eqn (K := K) (nt sg 0) (nt par 4) (nt sg 1) y' u.
Definition with_l par sg l' k := [nt sg 0; nt sg 1; nt sg 2; l'; pf (path (turn (post_ (lE par sg l' k) (gm par))) [hE par sg])].
Definition with_y par sg y' u := [nt sg 0; y'; nt sg 2; nt sg 3; pf (path (hE par sg) [pre_ (cd par (nt sg 0) (nt sg 2)) (yE par sg y' u)])].
(* h ≡ (refl ; g)⁻¹ ; h  and  h ≡ h ; (cod ; refl) *)
Definition U1 := let D := [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5)] in
  under D (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5)) (v 6)
   (pf (path (turn (post_ (eqn (v 0) (v 1) (v 3) (v 3) (refl_ m_rule (ob 0 1) (v 3))) (mp (v 1) (v 2) (v 4)))) [eqn (v 0) (v 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5) (v 6)])).
Definition U2 := let D := [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4))] in
  under D (eqv (ob 0 2) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4))) (v 6)
   (pf (path (eqn (v 0) (v 2) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 6)) [pre_ (mp (v 0) (v 1) (v 3)) (eqn (v 1) (v 2) (v 4) (v 4) (refl_ m_rule (ob 1 2) (v 4)))])).
Definition fact2 par sg l' k := J Elift lT (v 9) (PsT g6 (Row 6 5) (with_l g6 (Row 6 5) (v 11) (v 12))) (par ++ sg) l' k
  (fact1 par sg (nt (with_l par sg (nt sg 3) (refl_ m_rule (hom (Vat par (nt sg 0) (nt sg 2)) (nt par 3)) (nt sg 3))) 4)
    (U1 [Vat par (nt sg 0) (nt sg 2); nt par 3; nt par 4; nt sg 3; nt par 5; rhs (hE par sg); nt sg 4])).
Definition fact3 par sg y' u := J Elift yT (v 7) (PsT g6 (Row 6 5) (with_y g6 (Row 6 5) (v 11) (v 12))) (par ++ sg) y' u
  (fact1 par sg (nt (with_y par sg (nt sg 1) (refl_ m_rule (hom (nt sg 0) (nt par 4)) (nt sg 1))) 4)
    (U2 [Vat par (nt sg 0) (nt sg 2); nt sg 0; nt par 4; tm (cd par (nt sg 0) (nt sg 2)); nt sg 1; lhs (hE par sg); nt sg 4])).
Definition add G l := fold_left (@extend K) l G.
Definition s5 := Row 6 5.
Example f1 : checks (add Elift [hT; eqv hT (v 10) (v 11)]) (fact1 g6 s5 (v 11) (v 12)) (PsT g6 s5 (Row 6 4 ++ [v 11])) = true.
Proof. vm_compute. reflexivity. Qed.
Example f2 : checks (add Elift [lT; eqv lT (v 9) (v 11)]) (fact2 g6 s5 (v 11) (v 12)) (PsT g6 s5 (with_l g6 s5 (v 11) (v 12))) = true.
Proof. vm_compute. reflexivity. Qed.
Example f3 : checks (add Elift [yT; eqv yT (v 7) (v 11)]) (fact3 g6 s5 (v 11) (v 12)) (PsT g6 s5 (with_y g6 s5 (v 11) (v 12))) = true.
Proof. vm_compute. reflexivity. Qed.
(* ---- The gap map and its section, for an invertible g ---- *)
Definition Fc : list (Ty K) := [star; star; ob 0 1; star; star; eqv star (v 3) (v 4); ob 3 4; eqv (ob 3 4) (arrow_of m_rule star (v 3) (v 4) (v 5)) (v 6)].
Definition par := [v 0; v 1; v 2; v 3; v 4; v 6].
Definition G := v 3. Definition H := v 4. Definition g_ := mp G H (v 6).
Definition cod_ W j := cd par W j.
Definition Phi (ts : list (Tm K)) := let W := nt ts 0 in let x := mp W G (nt ts 1) in let j := nt ts 2 in
  Psi par [W; tm (cmp x g_); j; tm (cmp (cod_ W j) x); pf (assoc (cod_ W j) x g_)].
Definition GN := prodAt G (v 1).
Definition prs i := hl s_gen 2 i Eprod (subs [G; v 1]).
Definition univ := [GN; prs 3; prs 4].
Definition gap := Phi univ.
Definition L := LL par.
Example gap_ok : checks (ctx_of Fc) gap (hom GN L) = true.
Proof. vm_compute. reflexivity. Qed.
(* the inverse ḡ : H → G, and ḡ ; g ≡ 1 *)
Definition Ci := [star; star; eqv star (v 0) (v 1); ob 0 1; eqv (ob 0 1) (arrow_of m_rule star (v 0) (v 1) (v 2)) (v 3)].
Definition inv_ a b c := arrow_of m_rule star b a (coh_ m_rule (ctx_of [star; star; eqv star (v 0) (v 1)]) (eqv star (v 1) (v 0)) (subs [a; b; c])).
Definition gi := mp H G (inv_ G H (v 5)).
Definition mu_ := eqn H H (tm (cmp gi g_)) (one H) (under Ci (ob 1 1) (comp (v 1) (v 0) (inv_ (v 0) (v 1) (v 2)) (v 1) (v 3)) (one (v 1)) [G; H; v 5; v 6; v 7]).
Definition sect_at W y j := last_lift m_st 2 Eprod [G; v 1] [W; tm (cmp (mp W H y) gi); j].
(* the section Lifts(g) → G × N *)
Definition ugen i := at_head m_st (if Nat.eqb i 6 then s_form else s_gen) false 6 i (sig_ix Elift) (list_sub par).
Definition sect := sect_at L (ugen 7) (ugen 8).
Section Chain.
Context (W y j l h : Tm K).
Let cW := cod_ W j. Let ym := mp W H y. Let V := dom cW.
Definition y1 := tm (cmp (cmp ym gi) g_).
Definition l1 := tm (cmp cW (cmp ym gi)).
Definition st1 := [W; y1; j; l1; pf (assoc cW (cmp ym gi) g_)].
Definition u_ := path (assoc ym gi g_) [pre_ ym mu_; EquationCells.one_r m_rule ym].
Definition st2 := with_y par st1 y (pf u_).
Definition l2 := tm (cmp (cmp cW ym) gi).
Definition k1 := turn (assoc cW ym gi).
Definition st3 := with_l par st2 l2 (pf k1).
(* E(m) : (m ; ḡ) ; g ≡ m *)
Definition Em (m : map_ (K := K)) := path (assoc m gi g_) [pre_ m mu_; EquationCells.one_r m_rule m].
Definition st4 := [W; y; j; l2; pf (Em (cmp cW ym))].
End Chain.
Definition Gc := ctx_of Fc.
Definition Gg := add Gc (map (fun i => subst_ty (match lookup Elift i with Some A => A | None => star end) (list_sub (par ++ Row 8 (i - 6)))) [6; 7; 8; 9; 10]).
Example sect_ok : checks Gc sect (hom L GN) = true. Proof. vm_compute. reflexivity. Qed.
Definition w5 := [v 8; v 9; v 10; v 11; v 12].
Definition s1 := st1 (v 8) (v 9) (v 10). Definition s2 := st2 (v 8) (v 9) (v 10). Definition s3 := st3 (v 8) (v 9) (v 10). Definition s4 := st4 (v 8) (v 9) (v 10).
Example c1 : checks Gg (fact3 par s1 (v 9) (pf (u_ (v 8) (v 9)))) (PsT par s1 s2) = true. Proof. vm_compute. reflexivity. Qed.
Example c2 : checks Gg (fact2 par s2 (l2 (v 8) (v 9) (v 10)) (pf (k1 (v 8) (v 9) (v 10)))) (PsT par s2 s3) = true. Proof. vm_compute. reflexivity. Qed.
(* the two coherences: the cell of st3 is E(cod ; y), and at the end the cell is h again *)
Definition h3 (cW ym gi g : map_ (K := K)) mu := path (turn (post_ (turn (assoc cW ym gi)) g)) [path (assoc cW (cmp ym gi) g) [pre_ cW (path (assoc ym gi g) [pre_ ym mu; EquationCells.one_r m_rule ym])]].
Definition Eg (m gi g : map_ (K := K)) mu := path (assoc m gi g) [pre_ m mu; EquationCells.one_r m_rule m].
Definition gig a b c := mp b a (inv_ a b c).
Definition muc a b c g r := eqn b b (tm (cmp (gig a b c) (mp a b g))) (one b) (under Ci (ob 1 1) (comp (v 1) (v 0) (inv_ (v 0) (v 1) (v 2)) (v 1) (v 3)) (one (v 1)) [a; b; c; g; r]).
Definition lamc a b c g r := eqn a a (tm (cmp (mp a b g) (gig a b c))) (one a) (under Ci (ob 0 0) (comp (v 0) (v 1) (v 3) (v 0) (inv_ (v 0) (v 1) (v 2))) (one (v 0)) [a; b; c; g; r]).
Definition Dth := Ci ++ [star; star; ob 5 6; ob 6 1].
Definition theta_ := let gi := gig (v 0) (v 1) (v 2) in let g := mp (v 0) (v 1) (v 3) in let mu := muc (v 0) (v 1) (v 2) (v 3) (v 4) in
  let cW := mp (v 5) (v 6) (v 7) in let ym := mp (v 6) (v 1) (v 8) in let a := h3 cW ym gi g mu in
  under Dth (eq_ty a) (pf a) (pf (Eg (cmp cW ym) gi g mu)).
Definition kback (l m g gi : map_ (K := K)) lam h := path (turn (post_ h gi)) [assoc l g gi; pre_ l lam; EquationCells.one_r m_rule l].
Definition Drh := Ci ++ [star; ob 5 0; ob 5 1; eqv (ob 5 1) (comp (v 5) (v 0) (v 6) (v 1) (v 3)) (v 7)].
Definition rho_ := let gi := gig (v 0) (v 1) (v 2) in let g := mp (v 0) (v 1) (v 3) in let mu := muc (v 0) (v 1) (v 2) (v 3) (v 4) in let lam := lamc (v 0) (v 1) (v 2) (v 3) (v 4) in
  let l := mp (v 5) (v 0) (v 6) in let m := mp (v 5) (v 1) (v 7) in let h := eqn (v 5) (v 1) (tm (cmp l g)) (v 7) (v 8) in
  under Drh (eq_ty h) (pf (path (turn (post_ (kback l m g gi lam h) g)) [Eg m gi g mu])) (v 8).
Definition V8 := dom (cod_ (v 8) (v 10)).
Definition cy8 := cmp (cod_ (v 8) (v 10)) (mp (v 8) H (v 9)).
Definition lm8 := mp V8 G (v 11).
Definition k2 := kback lm8 cy8 g_ gi (lamc G H (v 5) (v 6) (v 7)) (eqn V8 H (tm (cmp lm8 g_)) (tm cy8) (v 12)).
Definition s5' := with_l par s4 (v 11) (pf k2).
Definition Gcell := [G; H; v 5; v 6; v 7].
Example c3 : checks Gg (fact1 par s3 (nt s4 4) (theta_ (Gcell ++ [V8; v 8; tm (cod_ (v 8) (v 10)); v 9]))) (PsT par s3 s4) = true. Proof. vm_compute. reflexivity. Qed.
Example c4 : checks Gg (fact2 par s4 (v 11) (pf k2)) (PsT par s4 s5') = true. Proof. vm_compute. reflexivity. Qed.
Example c5 : checks Gg (fact1 par s5' (v 12) (rho_ (Gcell ++ [V8; v 11; tm cy8; v 12]))) (PsT par s5' w5) = true. Proof. vm_compute. reflexivity. Qed.
(* the chain, over a generic W, y, j, l, h *)
Definition PE sg sg' p := eqn (K := K) (nt sg 0) L (Psi par sg) (Psi par sg') p.
Definition chain := path (PE s1 s2 (fact3 par s1 (v 9) (pf (u_ (v 8) (v 9)))))
  [PE s2 s3 (fact2 par s2 (l2 (v 8) (v 9) (v 10)) (pf (k1 (v 8) (v 9) (v 10))));
   PE s3 s4 (fact1 par s3 (nt s4 4) (theta_ (Gcell ++ [V8; v 8; tm (cod_ (v 8) (v 10)); v 9])));
   PE s4 s5' (fact2 par s4 (v 11) (pf k2)); PE s5' w5 (fact1 par s5' (v 12) (rho_ (Gcell ++ [V8; v 11; tm cy8; v 12])))].
Example chain_ok : checks Gg (pf chain) (PsT par s1 w5) = true. Proof. vm_compute. reflexivity. Qed.
Definition ug := map ugen [6; 7; 8; 9; 10].
Definition sgS := [L; tm (cmp (mp L H (ugen 7)) gi); ugen 8].
Definition nat1 := natural m_st m_rule 2 Eprod Gc (subs [G; v 1]) L Phi sgS univ (last_lifts m_st 2 Eprod [G; v 1] sgS).
Definition eps := path (eqn L L (comp L GN sect L gap) (Phi sgS) nat1)
  [eqn L L (Phi sgS) (Psi par ug) (subst_tm (pf chain) (list_sub (Row 0 8 ++ ug)));
   eqn L L (Psi par ug) (one L) (last_unit m_st m_rule Kernel.bare_same Kernel.multimap 6 Elift par)].
(* sect ; gap ≡ 1 *)
Example section_ok : checks Gc (pf eps) (eqv (hom L L) (comp L GN sect L gap) (one L)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
