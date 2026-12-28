(* The transport of a fibration along a cell commutes with base change.

   Let E over X have the data of Fib(X), r : u → w a cell between maps S → X, and h : W → S. The transport of E along r
   is a map T(r) : u*E → E: the lift [up ; down ; w ; (its cell, then down ◃ r)] into the comma object, followed by α. Then
     T(h ◃ r) ≡ b_h ; T(r),   for the map of base change b_h : (h ; u)*E → u*E    ([base_change_ok]).
   For the family F over X this is (h ◃ r) ▹ F ≡ h ◃ (r ▹ F). It is no coherence of whiskering, since the two sides are lifts
   into last structures; it follows from the uniqueness of these lifts (Core/PullLifts.v, Core/CommaMaps.v).
   "Full over ⋆" needs it to say what h ◃ d lies over (notes/structures-over-a-base.md §2). That T is the transport of
   Design/OverSort.v is checked in Design/OverSortFull.v.
   Not here: that the cell goes to the one over X under p. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts Core.CommaMaps.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Fib(X) at 0 to 8; S, u, w : S → X, r : u → w; W, h : W → S *)
Definition Bc : Ctx name := fold_left (@extend name) [star; ob 9 0; ob 9 0; arr (ob 9 0) (v 10) (v 11); star; ob 13 9] (fib_ctx n_st n_cell (extend empty star) (v 0)).
Definition psC := [v 1; v 0; v 2].                       (* the comma object of p *)
Definition psP := [v 1; v 0; v 2; v 9; v 10].            (* u*E *)
Definition hu := comp (v 13) (v 9) (v 14) (v 0) (v 10). Definition hw := comp (v 13) (v 9) (v 14) (v 0) (v 11).
Definition hrr := lwhisker (v 13) (v 9) (v 14) (v 0) (v 10) (v 11) (v 12).
Definition psP' := [v 1; v 0; v 2; v 13; hu].            (* (h ; u)*E *)
Definition Pg ps i := nt (last_all n_st 5 PS ps) i.
Definition P_ := Pg psP 0. Definition up_ := Pg psP 1. Definition dn_ := Pg psP 2. Definition ce_ := Pg psP 3.
Definition P' := Pg psP' 0. Definition up' := Pg psP' 1. Definition dn' := Pg psP' 2. Definition ce' := Pg psP' 3.
Definition z_ := comp P_ (v 1) up_ (v 0) (v 2). Definition z' := comp P' (v 1) up' (v 0) (v 2).
Definition k_ := comp P' (v 13) dn' (v 9) (v 14).
Local Notation ar := (arrow_of n_cell).
(* the arguments of a transport: z ≡ d ; u, then d ◃ r *)
Definition tcell P S_ d X z u w c r := comp2 P X z (comp P S_ d X u) (ar (hom P X) z (comp P S_ d X u) c) (comp P S_ d X w) (lwhisker P S_ d X u w r).
Definition c0_ P W d S_ h X z u c := path (eqn P X z (comp P W d X (comp W S_ h X u)) c) [turn (assoc (mp P W d) (mp W S_ h) (mp S_ X u))].
Definition c0' := c0_ P' (v 13) dn' (v 9) (v 14) (v 0) z' (v 10) ce'.
Definition sP := [P'; up'; k_; pf c0'].
Definition hb := last_lift n_st 5 PS psP sP.
Definition tC := [P_; up_; comp P_ (v 9) dn_ (v 0) (v 11); tcell P_ (v 9) dn_ (v 0) z_ (v 10) (v 11) ce_ (v 12)].
Definition sC0 := [P'; up'; comp P' (v 9) k_ (v 0) (v 11); tcell P' (v 9) k_ (v 0) z' (v 10) (v 11) (pf c0') (v 12)].
Definition sC := [P'; up'; comp P' (v 13) dn' (v 0) hw; tcell P' (v 13) dn' (v 0) z' hu hw ce' hrr].
Definition lC a := last_lift n_st 3 CS psC a. Definition TC := Uo 3 CS psC.
(* 2. [σ₀] ≡ b_h ; [τ] *)
Definition ue1 := lk 5 PS psP sP 6 (v 1). Definition uk1 := lk 5 PS psP sP 7 (v 9).
Definition ux1_ P' P hb S_ dn k X w uk := path (post_ (eqn P' S_ k (comp P' P hb S_ dn) uk) (mp S_ X w)) [assoc (mp P' P hb) (mp P S_ dn) (mp S_ X w)].
Definition ux1 := ux1_ P' P_ hb (v 9) dn_ k_ (v 0) (v 11) (pf uk1).
(* 0 P′, 1 P, 2 b, 3 S, 4 dn, 5 X, 6 u, 7 w, 8 r, 9 z, 10 z ≡ dn ; u, 11 k, 12 k ≡ b ; dn, 13 z′, 14 z′ ≡ k ; u, 15 z′ ≡ b ; z, 16 they agree *)
Definition gc := eqn (v 0) (v 5) (v 13) (comp (v 0) (v 3) (v 11) (v 5) (v 6)) (v 14). Definition ga := eqn (v 0) (v 5) (v 13) (comp (v 0) (v 1) (v 2) (v 5) (v 9)) (v 15).
Definition gb := side (v 3) (v 5) (v 6) (mpv 0 1 2) (eqn (v 0) (v 3) (v 11) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 12)) (mpv 1 3 4).
Definition gq := buq (mpv 0 1 2) (eqn (v 1) (v 5) (v 9) (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 10)).
Definition Dk1 : list (Ty name) := [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 3 5; arr (ob 3 5) (v 6) (v 7); ob 1 5; eqv (ob 1 5) (v 9) (comp (v 1) (v 3) (v 4) (v 5) (v 6));
  ob 0 3; eqv (ob 0 3) (v 11) (comp (v 0) (v 1) (v 2) (v 3) (v 4)); ob 0 5; eq_ty gc; eq_ty ga; sol_ty gc ga gb gq].
Definition KKt P1 P2 b S_ dn X u w r z c k uk z1 c1 a1 :=
  let x := ux1_ P1 P2 b S_ dn k X w uk in let bz := comp P1 P2 b X z in let dw := comp P2 S_ dn X w in
  (arr (hom P1 X) bz (rhs x), cvd P1 X z1 (comp P1 S_ k X w) (tcell P1 S_ k X z1 u w c1 r) bz a1 (rhs x) (pf x), lwhisker P1 P2 b X z dw (tcell P2 S_ dn X z u w c r)).
Definition KK1 := let '(B, x, y) := KKt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) in
  under Dk1 B x y [P'; P_; hb; v 9; dn_; v 0; v 10; v 11; v 12; z_; ce_; k_; pf uk1; z'; pf c0'; pf (se psP sP (last_all n_st 5 PS psP) hb ue1); lift_agree psP sP].
Definition F1 := comma_fuse psC sC0 tC hb ue1 ux1 KK1.
(* 3. [σ] ≡ [σ₀]: σ₀ has (d ; h) ; w in the place of d ; (h ; w) *)
Definition ue2 := turn (one_l (mp P' (v 1) up')).
Definition ux2_ P W d S_ h X w := path (turn (assoc (mp P W d) (mp W S_ h) (mp S_ X w))) [turn (one_l (mp P X (comp P S_ (comp P W d S_ h) X w)))].
Definition ux2 := ux2_ P' (v 13) dn' (v 9) (v 14) (v 0) (v 11).
(* 0 P, 1 X, 2 z, 3 W, 4 d, 5 S, 6 h, 7 u, 8 w, 9 r, 10 z ≡ d ; (h ; u), 11 z ≡ 1 ; z, 12 it is the unit *)
Definition Kt2 P X z W d S_ h u w r c a :=
  let x := ux2_ P W d S_ h X w in let i := unit_ star P in let k := comp P W d S_ h in let oz := comp P P i X z in let hu := comp W S_ h X u in let hw := comp W S_ h X w in
  (arr (hom P X) oz (rhs x), cvd P X z (comp P W d X hw) (tcell P W d X z hu hw c (lwhisker W S_ h X u w r)) oz a (rhs x) (pf x),
   lwhisker P P i X z (comp P S_ k X w) (tcell P S_ k X z u w (pf (c0_ P W d S_ h X z u c)) r)).
Definition uz := pf (turn (one_l (mpv 0 1 2))).
Definition Dk2 : list (Ty name) := [star; star; ob 0 1; star; ob 0 3; star; ob 3 5; ob 5 1; ob 5 1; arr (ob 5 1) (v 7) (v 8); eqv (ob 0 1) (v 2) (comp (v 0) (v 3) (v 4) (v 1) (comp (v 3) (v 5) (v 6) (v 1) (v 7)));
  eqv (ob 0 1) (v 2) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)); eqv (eqv (ob 0 1) (v 2) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2))) (v 11) uz].
Definition ye2 := ye psC sC sC0 (unit_ star P') ue2.
Definition ye_one := under [star; star; ob 0 1; star; ob 1 3] (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 0) (unit_ star (v 0)) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4))))
  (pf (side (v 1) (v 3) (v 4) (id_ (v 0)) (turn (one_l (mpv 0 1 2))) (mpv 0 1 2))) (pf (turn (one_l (mp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)))))) [P'; v 1; up'; v 0; v 2].
Definition KK2 := let '(B, x, y) := Kt2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) in
  under Dk2 B x y [P'; v 0; z'; v 13; dn'; v 9; v 14; v 10; v 11; v 12; ce'; pf ye2; ye_one].
Definition F2 := comma_fuse psC sC sC0 (unit_ star P') ue2 ux2 KK2.
(* 4. The transport of h ◃ r is b_h ; the transport of r *)
Definition al_ := mp TC (v 1) (v 3).
Definition tr_ s := cmp (mp (nt s 0) TC (lC s)) al_.
Definition base_change := path (post_ (turn F2) al_) [assoc (id_ P') (mp P' TC (lC sC0)) al_; one_l (tr_ sC0); post_ (turn F1) al_; assoc (mp P' P_ hb) (mp P_ TC (lC tC)) al_].
Theorem Bc_ok : ok_ctx name T Bc. Proof. apply closed_sound. vmc. Qed.
Theorem base_change_ok : good Bc base_change. Proof. apply good_sound. vmc. Qed.
Print Assumptions base_change_ok.
