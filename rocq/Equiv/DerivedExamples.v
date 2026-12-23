From Stdlib Require Import Lists.List.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules Equiv.Catt Equiv.Derived.
Import ListNotations.

Definition T := check_tm false coherence_case operation_case pasting.
Definition C := check_ctx false coherence_case operation_case pasting.

(* Over a base type A with ends: a, b, z : A, t : a → b, w : b → z,
   c : a ≡ b, d : |c| ≡ t, c' : b ≡ z, d' : |c'| ≡ w. The context Pre
   supplies A's boundary. *)
Definition ctx_for (Pre : Ctx) (A : Ty) : Ctx :=
  let k := len Pre in
  let a := var k in let b := var (k+1) in let z := var (k+2) in
  extend (extend (extend (extend (extend (extend (extend (extend (extend Pre
    A) A) A) (arr A a b)) (arr A b z)) (eqv A a b))
    (eqv (arr A a b) (bar A a b (var (k+5))) (var (k+3))))
    (eqv A b z)) (eqv (arr A b z) (bar A b z (var (k+7))) (var (k+4))).

Definition goal (Pre : Ctx) (A : Ty) : bool :=
  let k := len Pre in
  let G := ctx_for Pre A in
  let a := var k in let b := var (k+1) in let z := var (k+2) in
  let t := var (k+3) in let w := var (k+4) in
  let c := var (k+5) in let d := var (k+6) in let c' := var (k+7) in let d' := var (k+8) in
  C G
  && T G (Inv_comp_cell G A a b z c c') (eqv A a z)
  && T G (Inv_comp_data G A a b z t w c d c' d')
       (eqv (arr A a z) (bar A a z (Inv_comp_cell G A a b z c c')) (comp A a b z t w)).

(* objects *)
Example inv_comp_objects : goal empty star = true. Proof. vm_compute. reflexivity. Qed.
(* 1-cells between x, y : ⋆ *)
Example inv_comp_cells :
  goal (extend (extend empty star) star) (arr star (var 0) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused: the same data claimed for w ; t, and d' used in place of d. *)
Definition G0 := ctx_for empty star.
Example inv_comp_wrong_order :
  T G0 (Inv_comp_data G0 star (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    (eqv (arr star (var 0) (var 2)) (bar star (var 0) (var 2) (Inv_comp_cell G0 star (var 0) (var 1) (var 2) (var 5) (var 7)))
         (comp star (var 0) (var 1) (var 2) (var 4) (var 3))) = false.
Proof. vm_compute. reflexivity. Qed.
Example inv_comp_wrong_data :
  T G0 (Inv_comp_data G0 star (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 8) (var 7) (var 8))
    (eqv (arr star (var 0) (var 2)) (bar star (var 0) (var 2) (Inv_comp_cell G0 star (var 0) (var 1) (var 2) (var 5) (var 7)))
         (comp star (var 0) (var 1) (var 2) (var 3) (var 4))) = false.
Proof. vm_compute. reflexivity. Qed.

(* Every instance by substitution is derivable (Equiv/Subst.v). *)
Lemma inv_comp_objects_derivable :
  derivable false coherence_case operation_case pasting G0
    (Inv_comp_data G0 star (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    (eqv (arr star (var 0) (var 2)) (bar star (var 0) (var 2) (Inv_comp_cell G0 star (var 0) (var 1) (var 2) (var 5) (var 7)))
         (comp star (var 0) (var 1) (var 2) (var 3) (var 4))).
Proof. apply check_derivable; vm_compute; reflexivity. Qed.

(* Inverse data from Inv(t), and back to Inv(t) by (path): data_of_Inv. *)
Definition inv_goal (Pre : Ctx) (A : Ty) : bool :=
  let k := len Pre in
  let G := ctx_for Pre A in
  let a := var k in let b := var (k+1) in let t := var (k+3) in
  let c := var (k+5) in let d := var (k+6) in
  T G (inverse G A a b c) (arr A b a)
  && T G (inv_l G A a b t c d) (eqv (arr A b b) (comp A b a b (inverse G A a b c) t) (unit A b))
  && T G (inv_r G A a b t c d) (eqv (arr A a a) (comp A a b a t (inverse G A a b c)) (unit A a))
  && T G (path t (data_of_Inv G A a b t c d)) (eqv A a b)
  (* the inverse is invertible (DES-inv): (sym c, refl). Inv holds by refl,
     since inverse is |sym c|; the content is that sym c typechecks. *)
  && T G (refl (inverse G A a b c)) (eqv (arr A b a) (bar A b a (sym G A a b c)) (inverse G A a b c)).
Example inverse_objects : inv_goal empty star = true. Proof. vm_compute. reflexivity. Qed.
Example inverse_cells : inv_goal (extend (extend empty star) star) (arr star (var 0) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
