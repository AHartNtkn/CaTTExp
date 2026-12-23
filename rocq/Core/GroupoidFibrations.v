(* Every map p : E → X to a groupoid is a fibration (notes/fibrations-by-lifts.md §4).

   X is a groupoid when it has the datum c : src ≡ tgt, r : |c| ≡ ev for the universal arrow ev
   of X (Core/CarrierData.v, `grpd1`). First, every cell φ : a → b between maps W → X is then
   invertible ([every_cell_invertible]): with k : W → [⟦D¹⟧, X] the lift of (a, b, φ), there are
     a ≡ k ; src,   b ≡ k ; tgt,   φ ≡ k ◃ ev moved along these two.
   Each is one use of (nat), at the type of the cell to be found, from a unit coherence. Then
   φ̄ : a ≡ b and |φ̄| ≡ φ are coherences over these cells, c and r.
   Second, the cell uni of the lax comma of p is one of them, so its lift is the one of
   Core/InvertibleLiftEquiv.v, which has all the entries of Fib(X) ([groupoid_fibration]).
   Everything is checked in the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.InvertibleLiftEquiv.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).

(* (nat) at the signature Ep of arrows in X, and at a type C over X, σ, τ, h: σ is W, s, t, u at
   1 … 4, τ is at 5 … 8 and h at 9 … 12 *)
Definition ep_nat (C : Ty name) (sg ta h : list (Tm name)) (X p : Tm name) : Tm name :=
  former (n_st (mk_st s_nat true 1 0)) (d_ctx Ep [] (d_ty C d_nil)) (list_sub ([X] ++ sg ++ ta ++ h ++ [p])).
Definition ep_beta (C : Ty name) (sg : list (Tm name)) (X p : Tm name) : Tm name :=
  former (n_st (mk_st s_nat_beta true 1 0)) (d_ctx Ep [] (d_ty C d_nil)) (list_sub ([X] ++ sg ++ [p])).
(* f ≡ 1 ; f *)
Definition unit_r (a b f : Tm name) := under [star; star; ob 0 1] (ob 0 1) (v 2) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) [a; b; f].
(* σ_s ≡ h ; τ_s, for s at i = 2 and t at i = 3 *)
Definition C_end (i : nat) : Ty name := eqv (ob 1 0) (v i) (comp (v 1) (v 5) (v 9) (v 0) (v (4 + i))).
Definition end_eq (i : nat) (sg ta h : list (Tm name)) (X : Tm name) : Tm name := ep_nat (C_end i) sg ta h X (unit_r (nt sg 0) X (nt sg (i - 1))).
(* s ≡ a and t ≡ b carry m : a → b to s → t *)
Definition carry (W X s t a b es et m : Tm name) : Tm name :=
  comp2 W X s a (arrow_of n_cell (hom W X) s a es) t (comp2 W X a b m t (arrow_of n_cell (hom W X) b t (sym_ n_cell W X t b et))).
(* σ_u ≡ h ◃ τ_u, carried *)
Definition C_cell : Ty name := let sg := map v [1; 2; 3; 4] in let ta := map v [5; 6; 7; 8] in let h := map v [9; 10; 11; 12] in
  eqv (arr (ob 1 0) (v 2) (v 3)) (v 4) (carry (v 1) (v 0) (v 2) (v 3) (comp (v 1) (v 5) (v 9) (v 0) (v 6)) (comp (v 1) (v 5) (v 9) (v 0) (v 7))
    (end_eq 2 sg ta h (v 0)) (end_eq 3 sg ta h (v 0)) (lwhisker (v 1) (v 5) (v 9) (v 0) (v 6) (v 7) (v 8))).
Definition one_f (i : nat) := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v i).
Definition cell_base (s : list (Tm name)) : Tm name :=
  under [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (one_f 2); eqv (eqv (ob 0 1) (v 2) (one_f 2)) (v 5) (unit_r (v 0) (v 1) (v 2));
         eqv (ob 0 1) (v 3) (one_f 3); eqv (eqv (ob 0 1) (v 3) (one_f 3)) (v 7) (unit_r (v 0) (v 1) (v 3))]
    (arr (ob 0 1) (v 2) (v 3)) (v 4) (carry (v 0) (v 1) (v 2) (v 3) (one_f 2) (one_f 3) (v 5) (v 7) (lwhisker (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) (v 3) (v 4))) s.
Definition ones (sg : list (Tm name)) (X : Tm name) : list (Tm name) := map (fun i => subst_tm (one_at n_st n_cell Kernel.bare_same Kernel.multimap 1 Ep i) (list_sub (X :: sg))) [1; 2; 3; 4].
Definition cell_eq (sg ta h : list (Tm name)) (X : Tm name) : Tm name :=
  let W := nt sg 0 in let s := nt sg 1 in let t := nt sg 2 in let e i := end_eq i sg sg (ones sg X) X in let b i := ep_beta (C_end i) sg X (unit_r W X (nt sg (i - 1))) in
  ep_nat C_cell sg ta h X (cell_base [W; X; s; t; nt sg 3; e 2; b 2; e 3; b 3]).

(* X with its datum c, r, and a cell φ : a → b between maps W → X *)
Definition Gp : Ctx name := ctx_of [star; datum_c n_st (v 0); datum_r n_st n_cell (v 0) 1; star; ob 3 0; ob 3 0; arr (ob 3 0) (v 4) (v 5)].
Definition sgp := [v 3; v 4; v 5; v 6].
Definition C_ := cot n_st (v 0).
Definition tap := [C_; end_a n_st (v 0); end_b n_st (v 0); ucell n_st (v 0)].
Definition hp_ := last_lifts n_st 1 Ep [v 0] sgp.
Definition kk := nt hp_ 0.
Definition e_a := end_eq 2 sgp tap hp_ (v 0).
Definition e_b := end_eq 3 sgp tap hp_ (v 0).
Definition e_u := cell_eq sgp tap hp_ (v 0).
(* W, C, k, X, src, tgt, c : src ≡ tgt, a, b, a ≡ k ; src, b ≡ k ; tgt give a ≡ b *)
Definition Dq : list (Ty name) := let en i := comp (v 0) (v 1) (v 2) (v 3) (v i) in
  [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5); ob 0 3; ob 0 3; eqv (ob 0 3) (v 7) (en 4); eqv (ob 0 3) (v 8) (en 5);
   arr (ob 1 3) (v 4) (v 5); eqv (arr (ob 1 3) (v 4) (v 5)) (arrow_of n_cell (ob 1 3) (v 4) (v 5) (v 6)) (v 11); arr (ob 0 3) (v 7) (v 8);
   eqv (arr (ob 0 3) (v 7) (v 8)) (v 13) (carry (v 0) (v 3) (v 7) (v 8) (en 4) (en 5) (v 9) (v 10) (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 11)))].
Definition bar (s : list (Tm name)) := under (firstn 11 Dq) (ob 0 3) (v 7) (v 8) s.
Definition bar_arrow (s : list (Tm name)) := under Dq (arr (ob 0 3) (v 7) (v 8)) (arrow_of n_cell (ob 0 3) (v 7) (v 8) (bar (map v (seq 0 11)))) (v 13) s.
Definition qs := [v 3; C_; kk; v 0; end_a n_st (v 0); end_b n_st (v 0); v 1; v 4; v 5; e_a; e_b; ucell n_st (v 0); v 2; v 6; e_u].
Definition phi_bar := bar (firstn 11 qs).
Definition phi_eq := bar_arrow qs.
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).
Theorem ends_of_lift : (ok_tm name T Gp e_a (eqv (ob 3 0) (v 4) (comp (v 3) C_ kk (v 0) (end_a n_st (v 0)))) *
  ok_tm name T Gp e_b (eqv (ob 3 0) (v 5) (comp (v 3) C_ kk (v 0) (end_b n_st (v 0)))))%type.
Proof. split; computed. Qed.
Theorem every_cell_invertible : (ok_ctx name T Gp * ok_tm name T Gp phi_bar (eqv (ob 3 0) (v 4) (v 5)) *
  ok_tm name T Gp phi_eq (eqv (arr (ob 3 0) (v 4) (v 5)) (arrow_of n_cell (ob 3 0) (v 4) (v 5) phi_bar) (v 6)))%type.
Proof. repeat split; [apply ctx_checked; vm_compute; reflexivity|computed|computed]. Qed.

(* X with its datum, E and p : E → X *)
Definition Ge : Ctx name := ctx_of [star; datum_c n_st (v 0); datum_r n_st n_cell (v 0) 1; star; ob 3 0].
Definition Te := comma n_st (v 3) (v 0) (v 4).
Definition ge := pr n_st (v 3) (v 0) (v 4).
Definition fe := cod n_st (v 3) (v 0) (v 4).
Definition ue := uni n_st (v 3) (v 0) (v 4).
Definition to_Gp : Sub name := list_sub [v 0; v 1; v 2; Te; comp Te (v 3) ge (v 0) (v 4); fe; ue].
Definition to_D : Sub name := list_sub [v 3; v 0; v 4; Te; ge; fe; ue; subst_tm phi_bar to_Gp; subst_tm phi_eq to_Gp].
Definition fibration : Sub name := list_sub [v 0; v 3; v 4; ge; subst_tm phi_bar to_Gp; subst_tm l_ to_D; subst_tm c_ to_D; subst_tm inv_l to_D; subst_tm inv_a to_D].
Lemma cast_tm G t A B : ok_tm name T G t A -> A = B -> ok_tm name T G t B. Proof. now intros d <-. Qed.
Theorem groupoid_fibration : ok_sub name T Ge fibration F.
Proof.
  assert (wG : ok_ctx name T Ge) by (apply ctx_checked; vm_compute; reflexivity).
  assert (d1 : ok_sub name T Ge to_Gp Gp).
  { unfold to_Gp, Gp, list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|apply ck_tm; vm_compute; reflexivity]). constructor. }
  destruct every_cell_invertible as [[wP e1] e2].
  pose proof (Kernel.kernel_subst _ _ Gp Ge to_Gp _ _ wP d1 e1) as f1. pose proof (Kernel.kernel_subst _ _ Gp Ge to_Gp _ _ wP d1 e2) as f2.
  assert (d2 : ok_sub name T Ge to_D D).
  { unfold to_D, D, inv_cell_sig, list_sub, ctx_of. cbn [fold_left].
    apply ok_snoc; [apply ok_snoc; [repeat (apply ok_snoc; [|apply ck_tm; vm_compute; reflexivity]); constructor|]|].
    - apply (cast_tm _ _ _ _ f1). vm_compute. reflexivity.
    - apply (cast_tm _ _ _ _ f2). vm_compute. reflexivity. }
  destruct invertible_lift as [[[[wD x1] x2] x3] x4].
  pose proof (Kernel.kernel_subst _ _ D Ge to_D _ _ wD d2 x1) as y1. pose proof (Kernel.kernel_subst _ _ D Ge to_D _ _ wD d2 x2) as y2.
  pose proof (Kernel.kernel_subst _ _ D Ge to_D _ _ wD d2 x3) as y3. pose proof (Kernel.kernel_subst _ _ D Ge to_D _ _ wD d2 x4) as y4.
  unfold fibration, F, fib, list_sub, ctx_of. cbv zeta. cbn [fold_left].
  apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [repeat (apply ok_snoc; [|apply ck_tm; vm_compute; reflexivity]); constructor|]|]|]|]|].
  - apply (cast_tm _ _ _ _ f1). vm_compute. reflexivity.
  - apply (cast_tm _ _ _ _ y1). vm_compute. reflexivity.
  - apply (cast_tm _ _ _ _ y2). vm_compute. reflexivity.
  - apply (cast_tm _ _ _ _ y3). vm_compute. reflexivity.
  - apply (cast_tm _ _ _ _ y4). vm_compute. reflexivity.
Qed.
Print Assumptions every_cell_invertible.
Print Assumptions groupoid_fibration.
