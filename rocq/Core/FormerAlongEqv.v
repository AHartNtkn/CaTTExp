(* (cong): a former moved along a cell of type ≡ in one of its arguments is a
   contraction (con) (spec/kernel-summary.md §4) with refl at f ≡ f, for a head about which nothing is known but its
   arity and type. This is the move that the D-images of the lift cell, (unit)
   and (nat) use (notes/structures-duality-d.md §2, S129). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractExamples.
Import ListNotations.
(* A former F : (X, Y : ⋆, f : X → Y) ⊢ ⋆, moved along k : f ≡ f′, and a former of a map,
   G : (X, Y : ⋆, f : X → Y) ⊢ X → Y *)
Definition TF := table_with [(ctx [star; star; o (v 0) (v 1)], star); (ctx [star; star; o (v 0) (v 1)], o (v 0) (v 1))].
Definition F x y f := former (head_ 0) d_nil (args [x; y; f]).
Definition Dk := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3)].
Definition Ak := e (F (v 0) (v 1) (v 2)) (F (v 0) (v 1) (v 3)).
Definition cong := con rule_ false Dk Ak (sub_extend (ids 5) (rf star (F (v 0) (v 1) (v 2)))).
Definition in_F G t A := checks name TF 40 G t A.
Example cong_ok : in_F Dk cong Ak = true. Proof. vm_compute. reflexivity. Qed.
(* the other way round too *)
Definition Ak' := e (F (v 0) (v 1) (v 3)) (F (v 0) (v 1) (v 2)).
Definition cong' := con rule_ false Dk Ak' (sub_extend (ids 5) (rf star (F (v 0) (v 1) (v 2)))).
Example cong_back_ok : in_F Dk cong' Ak' = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the term cong is not of type F[f] ≡ F[f] *)
Example cong_wrong : in_F Dk cong (e (F (v 0) (v 1) (v 2)) (F (v 0) (v 1) (v 2))) = false. Proof. vm_compute. reflexivity. Qed.

(* The transport: a term whose type has F[f] at one end gives one with F[f′] there. It is
   the term composed with (cong), which is a coherence (coh) over the
   context of the composite, at the arguments F[f], F[f′] and (cong). So it needs no
   row of its own. Three types: F[f] ≡ y, F[f] → y, and a cell between maps that
   contain the map former G[f]. *)
Definition Dt (A : Ty name) := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3); star; A].
Definition tr_eqv := trans (F (v 0) (v 1) (v 3)) (F (v 0) (v 1) (v 2)) cong' (v 5) (v 6).
Example tr_eqv_ok : in_F (Dt (e (F (v 0) (v 1) (v 2)) (v 5))) tr_eqv (e (F (v 0) (v 1) (v 3)) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
Example tr_eqv_wrong : in_F (Dt (e (F (v 0) (v 1) (v 2)) (v 5))) tr_eqv (e (F (v 0) (v 1) (v 2)) (v 5)) = false. Proof. vm_compute. reflexivity. Qed.
Definition tr_arr := move (F (v 0) (v 1) (v 2)) (v 5) (v 6) (F (v 0) (v 1) (v 3)) cong.
Example tr_arr_ok : in_F (Dt (o (F (v 0) (v 1) (v 2)) (v 5))) tr_arr (o (F (v 0) (v 1) (v 3)) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
Example tr_arr_wrong : in_F (Dt (o (F (v 0) (v 1) (v 2)) (v 5))) tr_arr (o (F (v 0) (v 1) (v 2)) (v 5)) = false. Proof. vm_compute. reflexivity. Qed.
(* G moved along k, at type X → Y *)
Definition G x y f := former (head_ 1) d_nil (args [x; y; f]).
Definition Gk := eqv (o (v 0) (v 1)) (G (v 0) (v 1) (v 2)) (G (v 0) (v 1) (v 3)).
Definition congG := con rule_ false Dk Gk (sub_extend (ids 5) (rf (o (v 0) (v 1)) (G (v 0) (v 1) (v 2)))).
Example congG_ok : in_F Dk congG Gk = true. Proof. vm_compute. reflexivity. Qed.
(* whiskered by g : Y → Z, at the arguments of Wh (Core/ContractExamples.v): G[f] ; g ≡ G[f′] ; g *)
Definition Dw := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3); star; o (v 1) (v 5)].
Definition whG := c_ Wh (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6)))
  (args [v 0; v 1; G (v 0) (v 1) (v 2); G (v 0) (v 1) (v 3); congG; v 5; v 6]).
Definition WhG := eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 2)) (v 6)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 3)) (v 6)).
Example whG_ok : in_F Dw whG WhG = true. Proof. vm_compute. reflexivity. Qed.
(* and a cell t : G[f] ; g ≡ h transported to G[f′] ; g ≡ h, by trans at type X → Z *)
Definition C2m := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 3) (v 5)].
Definition transm x z a b c d k := c_ C2m (eqv (o (v 0) (v 1)) (v 2) (v 5)) (args [x; z; a; b; c; d; k]).
Example transm_accepted : accepted C2m (eqv (o (v 0) (v 1)) (v 2) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
Definition Dh := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3); star; o (v 1) (v 5); o (v 0) (v 5);
  eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 2)) (v 6)) (v 7)].
Definition whG' := c_ Wh (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 3) (v 6)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)))
  (args [v 0; v 1; G (v 0) (v 1) (v 2); G (v 0) (v 1) (v 3); congG; v 5; v 6]).
Definition tr_cell := transm (v 0) (v 5) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 3)) (v 6)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 2)) (v 6)) whG' (v 7) (v 8).
Example tr_cell_ok : in_F Dh tr_cell (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 3)) (v 6)) (v 7)) = true. Proof. vm_compute. reflexivity. Qed.
Example tr_cell_wrong : in_F Dh tr_cell (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (G (v 0) (v 1) (v 2)) (v 6)) (v 7)) = false. Proof. vm_compute. reflexivity. Qed.
(* refused: (cong) for G at the type with its ends exchanged, and the whiskered one at the unwhiskered type *)
Example congG_wrong : in_F Dk congG (eqv (o (v 0) (v 1)) (G (v 0) (v 1) (v 3)) (G (v 0) (v 1) (v 2))) = false. Proof. vm_compute. reflexivity. Qed.
Example whG_wrong : in_F Dw whG Gk = false. Proof. vm_compute. reflexivity. Qed.
