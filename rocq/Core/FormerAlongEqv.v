(* (cong): a former moved along a cell of type ≡ in one of its arguments is a
   coherence of the second form (via_name, the general case of (coh′) in
   spec/kernel-summary.md §4), for a head about which nothing is known but its
   arity and type. This is the move that the D-images of the lift cell, (unit)
   and (nat) use (notes/structures-duality-d.md §2, S129). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractExamples.
Import ListNotations.
(* A former F : (X, Y : ⋆, f : X → Y) ⊢ ⋆, moved along k : f ≡ f′ *)
Definition TF := table_with [(ctx [star; star; o (v 0) (v 1)], star)].
Definition F x y f := former (head_ 0) d_nil (args [x; y; f]).
Definition Dk := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3)].
Definition Ak := e (F (v 0) (v 1) (v 2)) (F (v 0) (v 1) (v 3)).
Definition cong := via rule_ false Dk [(4, gone)] Ak (ctx [star]) (e (v 0) (v 0)) (args [F (v 0) (v 1) (v 2)]) (ids 5).
Definition in_F G t A := checks name TF 40 G t A.
Example cong_ok : in_F Dk cong Ak = true. Proof. vm_compute. reflexivity. Qed.
(* the other way round too *)
Definition Ak' := e (F (v 0) (v 1) (v 3)) (F (v 0) (v 1) (v 2)).
Definition cong' := via rule_ false Dk [(4, gone)] Ak' (ctx [star]) (e (v 0) (v 0)) (args [F (v 0) (v 1) (v 2)]) (ids 5).
Example cong_back_ok : in_F Dk cong' Ak' = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the term cong is not of type F[f] ≡ F[f] *)
Example cong_wrong : in_F Dk cong (e (F (v 0) (v 1) (v 2)) (F (v 0) (v 1) (v 2))) = false. Proof. vm_compute. reflexivity. Qed.
