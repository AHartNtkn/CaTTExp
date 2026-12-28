(* What the transport of a fibration does to a cell between cells, and the cell that "full over ⋆" needs.

   Let E over X have the data of Fib(X), r, r′ : u → w cells between maps S → X, and e : r ≡ r′. Then
     [transport_cell_ok]  T(e) : T(r) ≡ T(r′)  between maps u*E → E,
     [over_cell_ok]       and over X it is the identity: over(r) ≡ (T(e) ▹ p) · over(r′).
   So e lies over T(e), and an entry e over κ says T(e) ≡ κ together with an equation over X ([along_o]).
   For "full" e : h ◃ d ≡ r. [kappa] is the cell T(h ◃ d) ≡ b ; T(d) ≡ b ; g ≡ T(r), by Core/TransportBaseChange.v, o_d and κ, and
   [over_kappa] is its equation over X. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts Core.CommaMaps Core.TransportBaseChange Core.TransportOverBase.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation TC := TransportBaseChange.TC.
(* 1. T on a cell e : r ≡ r′. Fib(X) at 0 to 8; S, u, w at 9 to 11; r, r′ : u → w, e : r ≡ r′ at 12 to 14 *)
Definition Ec0 : Ctx name := fold_left (@extend name) [star; ob 9 0; ob 9 0] (fib_ctx n_st n_cell (extend empty star) (v 0)).
Definition rty := arr (ob 9 0) (v 10) (v 11).
Definition Ec : Ctx name := extend (extend (extend Ec0 rty) rty) (eqv rty (v 12) (v 13)).
(* the arguments of the lift of T(r) *)
Definition tC_ r := [P_; up_; comp P_ (v 9) dn_ (v 0) (v 11); tcell P_ (v 9) dn_ (v 0) z_ (v 10) (v 11) ce_ r].
Definition Tm_ r := cmp (mp P_ TC (lC (tC_ r))) al_.
Definition Tq := eqv (hom P_ (v 1)) (tm (Tm_ (v 12))) (tm (Tm_ (v 13))).
Definition T1 r := refl_ n_cell (hom P_ (v 1)) (tm (Tm_ r)).
Definition Ec1 := extend Ec0 rty.
Definition Tcg := ind n_cell Ec1 rty (v 12) Tq false (list_sub (Row 0 15 ++ [T1 (v 12)])).
(* 2. and what it is over X: over(r) ≡ (T(e) ▹ p) · over(r′) *)
Definition ovT r := over_ (tC_ r).
Definition Oq := let c := path (post_ (eqn P_ (v 1) (tm (Tm_ (v 12))) (tm (Tm_ (v 13))) Tcg) pm) [ovT (v 13)] in eqv (eq_ty (ovT (v 12))) (pf (ovT (v 12))) (pf c).
(* 0 P, 1 E, 2 X, 3 p, 4 f : P → E, 5 y, 6 f ; p ≡ y, 7 f ≡ f, 8 it is the unit *)
Definition Dob : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (v 5)].
Definition gg := eqn (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (v 5) (v 6).
Definition Dob1 : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (v 5); eqv (ob 0 1) (v 4) (v 4); eqv (eqv (ob 0 1) (v 4) (v 4)) (v 7) (refl_ n_cell (ob 0 1) (v 4))].
Definition Jb := J_comp n_cell Ec1 rty (v 12) Tq (ids 13) (T1 (v 12)).
Definition Ob := under Dob1 (eq_ty gg) (pf gg) (pf (path (post_ (eqn (v 0) (v 1) (v 4) (v 4) (v 7)) (mp (v 1) (v 2) (v 3))) [gg]))
  [P_; v 1; v 0; v 2; tm (Tm_ (v 12)); rhs (ovT (v 12)); pf (ovT (v 12)); subst_tm Tcg (list_sub (Row 0 13 ++ [v 12; refl_ n_cell rty (v 12)])); Jb].
Definition Obt := subst_ty Oq (list_sub (Row 0 13 ++ [v 12; refl_ n_cell rty (v 12)])).
Definition Ocg := ind n_cell Ec1 rty (v 12) Oq false (list_sub (Row 0 15 ++ [Ob])).
(* 3. The same with a cell κ in the place of T(e): 0 P, 1 E, 2 X, 3 p, 4 t, 5 t′, 6 y, 7 t′ ; p ≡ y, 8 T(e) : t ≡ t′, 9 t ; p ≡ y, 10 as in 2; 11 κ, 12 T(e) ≡ κ *)
Definition hc k ov : eq_ := path (post_ (eqn (v 0) (v 1) (v 4) (v 5) k) (mp (v 1) (v 2) (v 3))) [ov].
Definition yc t c := eqn (v 0) (v 2) (comp (v 0) (v 1) t (v 2) (v 3)) (v 6) c.
Definition Dmo : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 2; eq_ty (yc (v 5) (v 7)); eqv (ob 0 1) (v 4) (v 5); eq_ty (yc (v 4) (v 9));
  eqv (eq_ty (yc (v 4) (v 9))) (v 9) (pf (hc (v 8) (yc (v 5) (v 7)))); eqv (ob 0 1) (v 4) (v 5); eqv (eqv (ob 0 1) (v 4) (v 5)) (v 8) (v 11)].
Definition along_o s := under Dmo (eq_ty (yc (v 4) (v 9))) (v 9) (pf (hc (v 11) (yc (v 5) (v 7)))) s.
(* 4. h ◃ d and r over X. 0 P′, 1 P, 2 E, 3 X, 4 b : P′ → P, 5 p; 6 g, 7 y, 8 g ; p ≡ y; 9 T(d), 10 T(d) ≡ g, 11 T(d) ; p ≡ y, 12 what it is;
   13 T(h ◃ d), 14 it is b ; T(d); 15 y₀, 16 y₀ ≡ b ; y, 17 y′, 18 y′ ≡ 1 ; y₀; 19 T(h ◃ d) ; p ≡ y′, 20 what it is;
   21 T(r), 22 T(r) ≡ b ; g, 23 T(r) ; p ≡ y′, 24 what it is *)
Definition kb := mp (v 0) (v 1) (v 4). Definition kp := mp (v 2) (v 3) (v 5). Definition ke a c i := eqn (v 0) (v 2) (v a) (comp (v 0) (v 1) (v 4) (v 2) (v c)) (v i).
Definition ko P y t i := eqn (v P) (v 3) (comp (v P) (v 2) (v t) (v 3) (v 5)) (v y) (v i).
Definition ky := mp (v 0) (v 3) (v 15). Definition kz : eq_ := eqn (v 0) (v 3) (v 17) (tm (cmp (id_ (v 0)) ky)) (v 18).
Definition down_ e t ov : eq_ := path (post_ e kp) [assoc kb (mp (v 1) (v 2) (v t)) kp; pre_ kb ov; turn (eqn (v 0) (v 3) (v 15) (comp (v 0) (v 1) (v 4) (v 3) (v 7)) (v 16)); turn (one_l ky); turn kz].
Definition kod := eqn (v 1) (v 2) (v 9) (v 6) (v 10).
Definition says (e e' : eq_ (K := name)) := eqv (eq_ty e) (pf e) (pf e').
Definition Dla : list (Ty name) := [star; star; star; star; ob 0 1; ob 2 3; ob 1 2; ob 1 3; eq_ty (ko 1 7 6 8); ob 1 2; eq_ty kod; eq_ty (ko 1 7 9 11); says (ko 1 7 9 11) (path (post_ kod kp) [ko 1 7 6 8]);
  ob 0 2; eq_ty (ke 13 9 14); ob 0 3; eqv (ob 0 3) (v 15) (comp (v 0) (v 1) (v 4) (v 3) (v 7)); ob 0 3; eq_ty kz; eq_ty (ko 0 17 13 19); says (ko 0 17 13 19) (down_ (ke 13 9 14) 9 (ko 1 7 9 11));
  ob 0 2; eq_ty (ke 21 6 22); eq_ty (ko 0 17 21 23); says (ko 0 17 21 23) (down_ (ke 21 6 22) 6 (ko 1 7 6 8))].
Definition kappa : eq_ := path (ke 13 9 14) [pre_ kb kod; turn (ke 21 6 22)].
Definition over_kappa s := under Dla (eq_ty (ko 0 17 13 19)) (v 19) (pf (path (post_ kappa kp) [ko 0 17 21 23])) s.
Theorem Ec_ok : ok_ctx name T Ec. Proof. apply closed_sound. vmc. Qed.
Theorem transport_cell_ok : ok_tm name T Ec Tcg Tq. Proof. apply ctm_sound. vmc. Qed.
Theorem over_cell_ok : ok_tm name T Ec Ocg Oq. Proof. apply ctm_sound. vmc. Qed.
Theorem Dmo_ok : ok_ctx name T (ctx_of Dmo). Proof. apply closed_sound. vmc. Qed.
Theorem Dla_ok : ok_ctx name T (ctx_of Dla). Proof. apply closed_sound. vmc. Qed.
Theorem along_o_ok : ok_tm name T (ctx_of Dmo) (along_o (Row 0 13)) (eqv (eq_ty (yc (v 4) (v 9))) (v 9) (pf (hc (v 11) (yc (v 5) (v 7))))). Proof. apply ctm_sound. vmc. Qed.
Theorem over_kappa_ok : ok_tm name T (ctx_of Dla) (over_kappa (Row 0 25)) (eqv (eq_ty (ko 0 17 13 19)) (v 19) (pf (path (post_ kappa kp) [ko 0 17 21 23]))). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions over_cell_ok. Print Assumptions over_kappa_ok.
