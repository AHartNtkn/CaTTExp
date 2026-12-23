(* The lift of an invertible cell is a lift (notes/fibrations-by-lifts.md §4): 1_g is cocartesian.

   Core/InvertibleLift.v has the lift α := g, o := φ̄, ℓ := 1_g, c of a cell φ with φ̄ and
   h : |φ̄| ≡ φ, the map χ(1_g) : L → R and a map back. Here the two composites are identities,
   by [natural] and changes of the entries m, k and r of a lift, so χ(1_g) has an inverse and
   the lift is complete ([invertible_lift]). Checked in the kernel's table.

   So a map p : E → X has all lifts as soon as the cell uni of its lax comma is invertible, as
   it is for X a groupoid. NOT here: the step from the datum of a groupoid X, which is about the
   universal arrow of X, to φ̄ and h for the cell uni. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).

(* χ(1_g) is invertible. The parameters are E, X, p, T, g. *)
Definition Par1 : Ctx name := Brep.take 5 D.
Definition gL1 : list (Tm name) := [v 3; v 0; v 4].
Definition gR1 : list (Tm name) := [v 0; v 1; v 2; v 3; v 4; v 4; l_].
Definition L1_all := last_all n_st 3 out_sig gL1.
Definition R1_all := last_all n_st 7 cocart_sig gR1.
(* The entries of χ at (W, t, e, w), and those of the map back *)
Definition chi_e (l : list (Tm name)) : list (Tm name) := let W := nt l 0 in let t := nt l 1 in let e := nt l 2 in let w := nt l 3 in
  let tg := comp W (v 3) t (v 0) (v 4) in let tl := lwhisker W (v 3) t (v 0) (v 4) (v 4) l_ in
  [W; t; e; comp2 W (v 0) tg tg tl e w; whisker W (v 0) tg e w (v 1) (v 2); chi_r n_cell W (v 0) tg tg tl e w (v 1) (v 2)].
Definition back_e (l : list (Tm name)) : list (Tm name) := [nt l 0; nt l 1; nt l 2; nt l 3].
Definition to_R1 l := last_lift n_st 7 cocart_sig gR1 l.
Definition to_L1 l := last_lift n_st 3 out_sig gL1 l.
Example same_maps : chi_ = to_R1 (chi_e L1_all) /\ back_ = to_L1 (back_e R1_all) /\ L_ = nt L1_all 0 /\ Ro_ = nt R1_all 0.
Proof. vm_compute. repeat split. Qed.
Definition gen4 := map v (seq 5 4). Definition gen6 := map v (seq 5 6).
Definition at5 (l : list (Tm name)) (t : Tm name) := subst_tm t (list_sub (map v (seq 0 5) ++ l)).
(* χ ; back ≡ [t, e, (t ◃ 1) ; w] *)
Definition cb1 := natural n_st n_cell 7 cocart_sig Par1 (list_sub gR1) L_ (fun l => to_L1 (back_e l)) (chi_e L1_all) R1_all (last_lifts n_st 7 cocart_sig gR1 (chi_e L1_all)).
(* W, E, u : W → E, j : u → u, a : j ≡ 1, e, m : u → e, X, p, and then m′, κ : m ≡ m′ *)
Definition Dm : list (Ty name) := [star; star; ob 0 1; cl 0 1 2 2; eqv (cl 0 1 2 2) (v 3) (id_cell (v 0) (v 1) (v 2)); ob 0 1; cl 0 1 2 5; star; ob 1 7].
Definition gm := map v (seq 0 9).
Definition p_ (f g x : Tm name) := whisker (v 0) (v 1) f g x (v 7) (v 8).
Definition pm (f : Tm name) := comp (v 0) (v 1) f (v 7) (v 8).
(* m ≡ j ; m,  and  j ▹ p ≡ 1 *)
Definition jm (a : list (Tm name)) := under (firstn 7 Dm) (cl 0 1 2 5) (v 6) (cc 0 1 2 2 3 5 6) (firstn 7 a).
Definition jp := under [star; star; ob 0 1; cl 0 1 2 2; eqv (cl 0 1 2 2) (v 3) (id_cell (v 0) (v 1) (v 2)); star; ob 1 5]
  (arr (ob 0 5) (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (v 6))) (whisker (v 0) (v 1) (v 2) (v 2) (v 3) (v 5) (v 6)) (id_cell (v 0) (v 5) (comp (v 0) (v 1) (v 2) (v 5) (v 6))).
Definition jt := under [star; star; ob 0 1; star; ob 1 3] (arr (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 4)))
  (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) (id_cell (v 1) (v 3) (v 4))) (id_cell (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4))).
(* The arguments of Dm in the generic structures over E, X, p, T, g, with W, t, e, m at 5, 6, 7, 8 *)
Definition tg5 := comp (v 5) (v 3) (v 6) (v 0) (v 4).
Definition am := [v 5; v 0; tg5; lwhisker (v 5) (v 3) (v 6) (v 0) (v 4) (v 4) l_; jt [v 5; v 3; v 6; v 0; v 4]; v 7; v 8; v 1; v 2].
Definition PL1 : Ctx name := instantiate Par1 3 (list_sub gL1) out_sig.
Definition cb2 := let Psi w := to_L1 [v 5; v 6; v 7; w] in let H := hom (v 5) L_ in
  ind n_cell PL1 (arr (hom (v 5) (v 0)) tg5 (v 7)) (v 8) (eqv H (Psi (v 8)) (Psi (v 9))) false
    (list_sub (map v (seq 0 9) ++ [nt (chi_e gen4) 3; jm am; refl_ n_cell H (Psi (v 8))])).
Definition chi_back := join n_cell L_ L_ (comp L_ Ro_ chi_ L_ back_) (to_L1 (back_e (chi_e L1_all))) (to_L1 L1_all) (unit_ star L_) cb1 (at5 L1_all cb2) (last_unit n_st n_cell 3 out_sig gL1).

(* back ; χ ≡ [t, e, (t ◃ 1) ; m, m ▹ p, –] *)
Definition bc1 := natural n_st n_cell 3 out_sig Par1 (list_sub gL1) Ro_ (fun l => to_R1 (chi_e l)) (back_e R1_all) L1_all (last_lifts n_st 3 out_sig gL1 (back_e R1_all)).
Definition PR1 : Ctx name := instantiate Par1 7 (list_sub gR1) cocart_sig.
Definition H1 := hom (v 5) Ro_.
(* W, X, n, i : n → n, u : i ≡ 1, n₂, M, k, r : M ≡ i ; k give k ≡ M, and M ≡ i ; M joined with (r, then k ≡ M) *)
Definition Di : list (Ty name) := [star; star; ob 0 1; cl 0 1 2 2; eqv (cl 0 1 2 2) (v 3) (id_cell (v 0) (v 1) (v 2)); ob 0 1; cl 0 1 2 5; cl 0 1 2 5; eqv (cl 0 1 2 5) (v 6) (cc 0 1 2 2 3 5 7)].
Definition Di0 := firstn 7 Di.
Definition k_M := under Di (cl 0 1 2 5) (v 7) (v 6).
Definition M_iM := under Di0 (cl 0 1 2 5) (v 6) (cc 0 1 2 2 3 5 6).
Definition M_iM' := under Di (eqv (cl 0 1 2 5) (v 6) (cc 0 1 2 2 3 5 6))
  (trans_ n_cell (v 0) (v 1) (v 2) (v 5) (v 6) (cc 0 1 2 2 3 5 7) (cc 0 1 2 2 3 5 6) (v 8) (cong_r n_cell (v 0) (v 1) (v 2) (v 2) (v 5) (v 3) (v 7) (v 6) (k_M (map v (seq 0 9)))))
  (M_iM (map v (seq 0 7))).
(* m′ ▹ p ≡ (j ▹ p) ; (m ▹ p) for κ : m ≡ m′ *)
Definition jpm := comp2 (v 0) (v 7) (pm (v 2)) (pm (v 2)) (p_ (v 2) (v 2) (v 3)) (pm (v 5)) (p_ (v 2) (v 5) (v 6)).
Definition Bp := arr (ob 0 7) (pm (v 2)) (pm (v 5)).
Definition Rk := under (Dm ++ [cl 0 1 2 5; eqv (cl 0 1 2 5) (v 6) (v 9)]) Bp (p_ (v 2) (v 5) (v 9)) jpm.
Definition gR0 := M_iM [v 0; v 7; pm (v 2); p_ (v 2) (v 2) (v 3); jp [v 0; v 1; v 2; v 3; v 4; v 7; v 8]; pm (v 5); p_ (v 2) (v 5) (v 6)].
Definition rho1 := under Dm (eqv Bp (p_ (v 2) (v 5) (v 6)) jpm) gR0 (Rk (gm ++ [v 6; refl_ n_cell (cl 0 1 2 5) (v 6)])).
Definition rho2 := under Dm (eqv Bp (p_ (v 2) (v 5) (cc 0 1 2 2 3 5 6)) jpm) (Rk (gm ++ [cc 0 1 2 2 3 5 6; jm gm])) (chi_r n_cell (v 0) (v 1) (v 2) (v 2) (v 3) (v 5) (v 6) (v 7) (v 8)).
Definition at_m (t : Tm name) := subst_tm t (list_sub am).
Definition ai := [v 5; v 1; at_m (pm (v 2)); at_m (p_ (v 2) (v 2) (v 3)); at_m (jp [v 0; v 1; v 2; v 3; v 4; v 7; v 8]); at_m (pm (v 5)); at_m (p_ (v 2) (v 5) (v 6)); v 9; v 10].
Definition Mm := at_m (p_ (v 2) (v 5) (v 6)).
Definition Bm := arr (hom (v 5) (v 0)) tg5 (v 7).
Definition m1 := nt (chi_e gen4) 3.
Definition Ps (m r : Tm name) := to_R1 [v 5; v 6; v 7; m; Mm; r].
Definition r_1 := at_m gR0.
Definition r_2 := Rk (am ++ [v 8; refl_ n_cell Bm (v 8)]).
Definition r_3 := Rk (am ++ [m1; jm am]).
Definition r_4 := nt (chi_e gen4) 5.
(* [t, e, m, k, r] ≡ [t, e, m, m ▹ p, –] *)
Definition s5 := at_m (pm (v 2)).
Definition chg_r (m r r' rho : Tm name) := change_r n_cell PR1 (fun k r => to_R1 [v 5; v 6; v 7; v 8; k; r]) H1 (v 5) (v 1) s5 s5 (at_m (pm (v 5))) (at_m (p_ (v 2) (v 2) (v 3))) Mm
  (map v (seq 0 8) ++ [m; Mm; r]) r' rho.
Definition bc2 := change n_cell PR1 (fun k r => to_R1 [v 5; v 6; v 7; v 8; k; r]) H1 (v 5) (v 1) s5 s5 (at_m (pm (v 5))) (at_m (p_ (v 2) (v 2) (v 3))) Mm Mm (k_M ai) r_1 (M_iM' ai).
Definition bc3 := chg_r (v 8) r_1 r_2 (rho1 am).
(* m ≡ (t ◃ 1) ; m *)
Definition bc4 := ind n_cell PL1 Bm (v 8) (eqv H1 (Ps (v 8) r_2) (Ps (v 9) (Rk (am ++ [v 9; v 10])))) false (list_sub (map v (seq 0 9) ++ [m1; jm am; refl_ n_cell H1 (Ps (v 8) r_2)])).
Definition bc5 := chg_r m1 r_3 r_4 (rho2 am).
Definition tr (x y z q r : Tm name) := trans_eq n_cell (v 5) Ro_ x y z q r.
Definition bc6 := tr (to_R1 gen6) (Ps (v 8) r_1) (Ps m1 r_4) bc2 (tr (Ps (v 8) r_1) (Ps (v 8) r_2) (Ps m1 r_4) bc3 (tr (Ps (v 8) r_2) (Ps m1 r_3) (Ps m1 r_4) bc4 bc5)).
Definition back_chi := join n_cell Ro_ Ro_ (comp Ro_ L_ back_ Ro_ chi_) (to_R1 (chi_e (back_e R1_all))) (to_R1 R1_all) (unit_ star Ro_) bc1 (at5 R1_all bc6) (last_unit n_st n_cell 7 cocart_sig gR1).
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).
Definition inv_l := inverse_of n_cell L_ Ro_ chi_ back_ back_chi chi_back.
Definition inv_a := inverse_arrow n_cell L_ Ro_ chi_ back_ back_chi chi_back.
Theorem chi_then_back : ok_tm name T D chi_back (eqv (hom L_ L_) (comp L_ Ro_ chi_ L_ back_) (unit_ star L_)). Proof. computed. Qed.
Theorem back_then_chi : ok_tm name T D back_chi (eqv (hom Ro_ Ro_) (comp Ro_ L_ back_ Ro_ chi_) (unit_ star Ro_)). Proof. computed. Qed.
(* ℓ = 1_g, c, and the two entries that say that ℓ is cocartesian, in the types of Core/FibData.v *)
Theorem invertible_lift : (ok_ctx name T D * ok_tm name T D l_ (arr (hom (v 3) (v 0)) (v 4) (v 4)) *
  ok_tm name T D c_ (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) *
  ok_tm name T D inv_l (cocart1 n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) l_) *
  ok_tm name T D inv_a (cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) l_ inv_l))%type.
Proof.
  destruct lift_maps as [f g].
  assert (a : ok_tm name T D L_ star) by computed. assert (b : ok_tm name T D Ro_ star) by computed.
  destruct (inverse_ok _ _ _ _ _ _ _ a b f g back_then_chi chi_then_back) as [x y].
  exact (lift_data, x, y).
Qed.
Print Assumptions invertible_lift.
