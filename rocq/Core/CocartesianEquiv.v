(* The comparison `move` : R(ℓ) → Q of Core/CocartesianForm.v is invertible (spec/kernel-summary.md
   §7; notes/fib-by-a-cocartesian-arrow.md §3), and χ(ℓ) ; move ≡ P. So a lift is cocartesian,
   which is an inverse of χ(ℓ), exactly when the map P : L → Q of factorisations through f has
   an inverse. That last step, closure of invertible maps under composites and cancellation, is
   not here.

   Everything is over generic E, X, p, T, g, f, φ, α, o, ℓ, c ([Par]), and checked in the
   kernel's table. Each composite is computed in three steps:
     move ; move_back  ≡  [υ after the round trip]     (nat), [natural]
                       ≡  [υ]                          the round trip on k and r, [change]
                       ≡  1                            (unit). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts.
Import ListNotations.

Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
(* An inverse from a map t : a → b with s ; t ≡ 1 and t ; s ≡ 1, in any context *)
Theorem inverse_ok G a b t s l r : ok_tm name T G a star -> ok_tm name T G b star -> ok_tm name T G t (hom a b) -> ok_tm name T G s (hom b a) ->
  ok_tm name T G l (eqv (hom b b) (comp b a s b t) (unit_ star b)) -> ok_tm name T G r (eqv (hom a a) (comp a b t a s) (unit_ star a)) ->
  (ok_tm name T G (inverse_of n_cell a b t s l r) (eqv star a b) *
   ok_tm name T G (inverse_arrow n_cell a b t s l r) (eqv (hom a b) (arrow_of n_cell star a b (inverse_of n_cell a b t s l r)) t))%type.
Proof.
  intros da db dt ds dl dr. set (I := inverse_ctx (K := name) star).
  assert (wI : ok_ctx name T I) by (apply ctx_checked; vm_compute; reflexivity).
  assert (di : ok_sub name T G (list_sub [a; b; t; s; s; l; r]) I).
  { unfold I. repeat (refine (ok_snoc _ _ _ _ _ _ _ _ _); [|solve [eassumption]]). constructor. }
  assert (d1 : ok_tm name T I (eqv_of n_cell star (ids 7)) (eqv star (v 0) (v 1))) by (apply ck_tm; vm_compute; reflexivity).
  assert (d2 : ok_tm name T I (eqv_arrow n_cell star (ids 7)) (eqv (hom (v 0) (v 1)) (arrow_of n_cell star (v 0) (v 1) (eqv_of n_cell star (ids 7))) (v 2))) by (apply ck_tm; vm_compute; reflexivity).
  split; [exact (Kernel.kernel_subst _ _ I G _ _ _ wI di d1)|exact (Kernel.kernel_subst _ _ I G _ _ _ wI di d2)].
Qed.
(* The parameters of [move]: E, X, p, T, g, f, φ, α, o, ℓ, c *)
Definition Par : Ctx name := fold_left (@extend name) [hom (v 3) (v 0); eqv (hom (v 3) (v 1)) (comp (v 3) (v 0) (v 7) (v 1) (v 2)) (v 5); arr (hom (v 3) (v 0)) (v 4) (v 7);
  lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)] (Brep.take 7 below_sig).
Definition gR : list (Tm name) := map v [0; 1; 2; 3; 4; 7; 9].
Definition gQ : list (Tm name) := map v (seq 0 7).
Definition R := at_head n_st s_form false 7 7 (sig_ix cocart_sig) (list_sub gR).
Definition Q := at_head n_st s_form false 7 7 (sig_ix below_sig) (list_sub gQ).
Definition mv := move n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10).
Definition bk := move_back n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10).
Definition nt (l : list (Tm name)) i := nth i l (v 0).
(* From the entries W, t, e, m, k, r of R to those of Q, and back *)
Section Entries.
Context (l : list (Tm name)).
Let W := nt l 0. Let t := nt l 1. Let e := nt l 2. Let m := nt l 3. Let k := nt l 4. Let r := nt l 5.
Let n2 := comp W (v 0) e (v 1) (v 2). Let M := whisker W (v 0) (comp W (v 3) t (v 0) (v 4)) e m (v 1) (v 2).
Definition to_Q := [W; t; e; m; move_k n_cell (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) W t n2 k; move_r n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) W t n2 M k r].
Definition to_R := [W; t; e; m; back_k n_cell (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) W t n2 k; back_r n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) W t n2 M k r].
End Entries.
Definition into_R l := last_lift n_st 7 cocart_sig gR (to_R l).
Definition into_Q l := last_lift n_st 7 below_sig gQ (to_Q l).
Definition into_R0 l := last_lift n_st 7 cocart_sig gR l.
Definition into_Q0 l := last_lift n_st 7 below_sig gQ l.
Definition R_all := last_all n_st 7 cocart_sig gR.
Definition Q_all := last_all n_st 7 below_sig gQ.
(* move ; move_back ≡ [back (to_Q υ)] *)
Definition step1 := natural n_st n_cell 7 below_sig Par (list_sub gQ) R into_R (to_Q R_all) Q_all (last_lifts n_st 7 below_sig gQ (to_Q R_all)).
Definition step1' := natural n_st n_cell 7 cocart_sig Par (list_sub gR) Q into_Q (to_R Q_all) R_all (last_lifts n_st 7 cocart_sig gR (to_R Q_all)).
(* The round trips. For O : n₁ ≡ n and k : n₁ → n₂, or k : n → n₂, let k′ be k after |O| and |O|⁻¹.
   Both cells k ≡ k′ and (r, then k ≡ k′) ≡ r′ are coherences over
     W, X, n₀, n₁, n, O : n₁ ≡ n, y : n₀ → n, x : n₀ → n₁, S : x ≡ y ; |O|⁻¹, n₂, M : n₀ → n₂, k, r : M ≡ z ; k,
   where z is x or y. *)
Section Round.
Context (on_R : bool).
Definition V := @var name.
Definition fo_ := arrow_of n_cell (ob 0 1) (V 3) (V 4) (V 5).
Definition ba_ := arrow_of n_cell (ob 0 1) (V 4) (V 3) (sym_ n_cell (V 0) (V 1) (V 3) (V 4) (V 5)).
Definition f1 := if on_R then 3 else 4.
Definition z_ := if on_R then 7 else 6.
Definition Dr : list (Ty name) := turn_ctx n_cell ++ [ob 0 1; cl 0 1 2 9; cl 0 1 f1 9; eqv (cl 0 1 2 9) (V 10) (comp2 (V 0) (V 1) (V 2) (V f1) (V z_) (V 9) (V 11))].
Definition mk_ (k : Tm name) := comp2 (V 0) (V 1) (V 4) (V 3) ba_ (V 9) k.
Definition bk_ (k : Tm name) := comp2 (V 0) (V 1) (V 3) (V 4) fo_ (V 9) k.
Definition mr_ (k r : Tm name) :=
  let a := comp2 (V 0) (V 1) (V 2) (V 3) (V 7) (V 9) k in let c := comp2 (V 0) (V 1) (V 2) (V 4) (V 6) (V 9) (mk_ k) in let y := comp2 (V 0) (V 1) (V 2) (V 4) (V 6) (V 3) ba_ in
  trans_ n_cell (V 0) (V 1) (V 2) (V 9) (V 10) a c r (trans_ n_cell (V 0) (V 1) (V 2) (V 9) a (comp2 (V 0) (V 1) (V 2) (V 3) y (V 9) k) c
    (cong_l n_cell (V 0) (V 1) (V 2) (V 3) (V 9) (V 7) y (V 8) k) (cassoc n_cell (V 0) (V 1) (V 2) (V 4) (V 6) (V 3) ba_ (V 9) k)).
Definition br_ (k r : Tm name) :=
  let a := comp2 (V 0) (V 1) (V 2) (V 4) (V 6) (V 9) k in let c := comp2 (V 0) (V 1) (V 2) (V 3) (V 7) (V 9) (bk_ k) in let y := comp2 (V 0) (V 1) (V 2) (V 3) (V 7) (V 4) fo_ in
  trans_ n_cell (V 0) (V 1) (V 2) (V 9) (V 10) a c r (trans_ n_cell (V 0) (V 1) (V 2) (V 9) a (comp2 (V 0) (V 1) (V 2) (V 4) y (V 9) k) c
    (cong_l n_cell (V 0) (V 1) (V 2) (V 4) (V 9) (V 6) y (turn n_cell (map V (seq 0 9))) k) (cassoc n_cell (V 0) (V 1) (V 2) (V 3) (V 7) (V 4) fo_ (V 9) k)).
Definition k2 (k : Tm name) : Tm name := if on_R then bk_ (mk_ k) else mk_ (bk_ k).
Definition r2 k r : Tm name := if on_R then br_ (mk_ k) (mr_ k r) else mr_ (bk_ k) (br_ k r).
Definition kap_ : Tm name := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (V 2) (V 3); ob 0 1; cl 0 1 (f1 - 1) 5] (cl 0 1 (f1 - 1) 5) (V 6)
  (subst_tm (k2 (V 11)) (list_sub [V 0; V 1; V 0; V 2; V 3; V 4; V 0; V 0; V 0; V 5; V 0; V 6])) [V 0; V 1; V 3; V 4; V 5; V 9; V 11].
Definition after_z k := comp2 (V 0) (V 1) (V 2) (V f1) (V z_) (V 9) k.
Definition rho_ := under Dr (eqv (cl 0 1 2 9) (V 10) (after_z (k2 (V 11))))
  (trans_ n_cell (V 0) (V 1) (V 2) (V 9) (V 10) (after_z (V 11)) (after_z (k2 (V 11))) (V 12) (cong_r n_cell (V 0) (V 1) (V 2) (V f1) (V 9) (V z_) (V 11) (k2 (V 11)) kap_))
  (r2 (V 11) (V 12)) (map V (seq 0 13)).
Definition Pg : Ctx name := instantiate Par 7 (list_sub (if on_R then gR else gQ)) (if on_R then cocart_sig else below_sig).
Definition gen_l : list (Tm name) := map v (seq 11 6).
Definition lift_l (l : list (Tm name)) := if on_R then last_lift n_st 7 cocart_sig gR l else last_lift n_st 7 below_sig gQ l.
Definition Psi (k r : Tm name) := lift_l [v 11; v 12; v 13; v 14; k; r].
Definition round (l : list (Tm name)) := if on_R then to_R (to_Q l) else to_Q (to_R l).
(* The generic structure, as data for the coherences *)
Definition args_ : list (Tm name) :=
  let W := v 11 in let t := v 12 in let tg := comp W (v 3) t (v 0) (v 4) in let ta := comp W (v 3) t (v 0) (v 7) in
  [W; v 1; comp W (v 0) tg (v 1) (v 2); comp W (v 0) ta (v 1) (v 2); comp W (v 3) t (v 1) (v 5); over_of n_cell W (v 3) t (v 0) (v 7) (v 1) (v 2) (v 5) (v 8);
   path_first W (v 3) t (v 0) (v 4) (v 1) (v 2) (v 5) (v 6); whisker W (v 0) tg ta (lwhisker W (v 3) t (v 0) (v 4) (v 7) (v 9)) (v 1) (v 2);
   from_c n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) W t; comp W (v 0) (v 13) (v 1) (v 2); whisker W (v 0) tg (v 13) (v 14) (v 1) (v 2); v 15; v 16].
Definition at_args (t : Tm name) := subst_tm t (list_sub args_).
(* [υ-entries] ≡ [the round trip], over the generic structure *)
Definition step2 : Tm name := change n_cell Pg Psi (hom (v 11) (if on_R then R else Q)) (v 11) (v 1) (at_args (V 2)) (at_args (V f1)) (at_args (V 9)) (at_args (V z_)) (at_args (V 10))
  (nt (round gen_l) 4) (at_args kap_) (nt (round gen_l) 5) (at_args rho_).
Definition step2_ty : Ty name := eqv (hom (v 11) (if on_R then R else Q)) (lift_l gen_l) (lift_l (round gen_l)).
End Round.
(* The coherences end at the parts of the round trip, as terms *)
Example k_literal b : at_args (k2 b (V 11)) = nt (round b gen_l) 4. Proof. destruct b; vm_compute; reflexivity. Qed.
Example r_literal b : at_args (r2 b (V 11) (V 12)) = nt (round b gen_l) 5. Proof. destruct b; vm_compute; reflexivity. Qed.

Definition at_last (l : list (Tm name)) (t : Tm name) := subst_tm t (list_sub (map v (seq 0 11) ++ l)).
Definition mv_bk := join n_cell R R (comp R Q mv R bk) (into_R (to_Q R_all)) (into_R0 R_all) (unit_ star R) step1 (at_last R_all (step2 true)) (last_unit n_st n_cell 7 cocart_sig gR).
Definition bk_mv := join n_cell Q Q (comp Q R bk Q mv) (into_Q (to_R Q_all)) (into_Q0 Q_all) (unit_ star Q) step1' (at_last Q_all (step2 false)) (last_unit n_st n_cell 7 below_sig gQ).
(* χ(ℓ) and P *)
Definition L := Lo n_st (v 3) (v 0) (v 7).
Definition L_all := last_all n_st 3 out_sig [v 3; v 0; v 7].
Definition chi_l := chi n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9).
Definition P_l := P_map n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10).
Definition chi_parts : list (Tm name) := let W := nt L_all 0 in let t := nt L_all 1 in let e := nt L_all 2 in let w := nt L_all 3 in
  let tu := comp W (v 3) t (v 0) (v 4) in let tv := comp W (v 3) t (v 0) (v 7) in let tl := lwhisker W (v 3) t (v 0) (v 4) (v 7) (v 9) in
  [W; t; e; comp2 W (v 0) tu tv tl e w; whisker W (v 0) tv e w (v 1) (v 2); chi_r n_cell W (v 0) tu tv tl e w (v 1) (v 2)].
Definition chi_move := natural n_st n_cell 7 cocart_sig Par (list_sub gR) Q into_Q chi_parts R_all (last_lifts n_st 7 cocart_sig gR chi_parts).
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).
Theorem parameters : ok_ctx name T Par. Proof. apply ctx_checked. vm_compute. reflexivity. Qed.
Theorem maps_typed : (ok_tm name T Par R star * ok_tm name T Par Q star * ok_tm name T Par mv (hom R Q) * ok_tm name T Par bk (hom Q R))%type.
Proof. repeat split; computed. Qed.
Theorem move_then_back : ok_tm name T Par mv_bk (eqv (hom R R) (comp R Q mv R bk) (unit_ star R)). Proof. computed. Qed.
Theorem back_then_move : ok_tm name T Par bk_mv (eqv (hom Q Q) (comp Q R bk Q mv) (unit_ star Q)). Proof. computed. Qed.
Theorem move_invertible : (ok_tm name T Par (inverse_of n_cell R Q mv bk bk_mv mv_bk) (eqv star R Q) *
  ok_tm name T Par (inverse_arrow n_cell R Q mv bk bk_mv mv_bk) (eqv (hom R Q) (arrow_of n_cell star R Q (inverse_of n_cell R Q mv bk bk_mv mv_bk)) mv))%type.
Proof. destruct maps_typed as [[[a b] c] d]. exact (inverse_ok _ _ _ _ _ _ _ a b c d back_then_move move_then_back). Qed.
(* χ(ℓ) ; move ≡ P *)
Theorem chi_then_move : ok_tm name T Par chi_move (eqv (hom L Q) (comp L R chi_l Q mv) P_l). Proof. computed. Qed.
Print Assumptions move_invertible.
Print Assumptions chi_then_move.
