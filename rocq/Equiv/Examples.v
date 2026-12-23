(* Examples for the kernel without marks, with globular CaTT's side
   conditions. Everything is decided by vm_compute. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules Equiv.Catt.
Import ListNotations.

Definition C := check_ctx false coherence_case operation_case pasting.
Definition T := check_tm false coherence_case operation_case pasting.
(* the first version of the rules: coherences of the coherence case at ≡ *)
Definition T1 := check_tm true coherence_case operation_case pasting.

Definition x := var 0.  Definition y := var 1.  Definition f := var 2.
Definition g := var 3.  Definition g' := var 4. Definition l := var 5.
Definition r := var 6.  Definition l_arrow := var 7. Definition e := var 8.

(* x, y : ⋆, f : x → y, g, g' : y → x, l : g ; f ≡ 1_y, r : f ; g' ≡ 1_x,
   l_arrow : g ; f → 1_y, e : x ≡ y *)
Definition Gam : Ctx :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend empty
    star) star) (arr star x y)) (arr star y x)) (arr star y x))
    (eqv (arr star y y) (comp star y x y g f) (unit star y)))
    (eqv (arr star x x) (comp star x y x f g') (unit star x)))
    (arr (arr star y y) (comp star y x y g f) (unit star y)))
    (eqv star x y).

Example ctx_ok : C Gam = true. Proof. vm_compute. reflexivity. Qed.
Example unit_ok : T Gam (unit star x) (arr star x x) = true. Proof. vm_compute. reflexivity. Qed.
Example comp_ok : T Gam (comp star x y x f g') (arr star x x) = true. Proof. vm_compute. reflexivity. Qed.

(* (inv): path from two-sided inverse data, and its comparison |path| ≡ f *)
Definition w := wdata g g' l r.
Example inv_ok : T Gam (path f w) (eqv star x y) = true. Proof. vm_compute. reflexivity. Qed.
Example inv_co_ok : T Gam (path_co f w) (eqv (arr star x y) (bar star x y (path f w)) f) = true.
Proof. vm_compute. reflexivity. Qed.

(* |·| at a variable e : x ≡ y *)
Example bar_ok : T Gam (bar star x y e) (arr star x y) = true. Proof. vm_compute. reflexivity. Qed.
(* |·| at a 1-cell: an ≡ between parallel arrows, made from the unit laws *)
Example bar_2_ok :
  T Gam (bar (arr star x x) (comp star x x x (unit star x) (unit star x)) (unit star x)
           (path (coh (extend empty star) (arr (arr star (var 0) (var 0))
                     (comp star (var 0) (var 0) (var 0) (unit star (var 0)) (unit star (var 0)))
                     (unit star (var 0))) (sub_extend sub_empty x)) wcoh))
    (arr (arr star x x) (comp star x x x (unit star x) (unit star x)) (unit star x)) = true.
Proof. vm_compute. reflexivity. Qed.

(* (coh≡) = path(κ; coh) for κ in the coherence case *)
Example coh_wit_ok : T Gam (path (unit star x) wcoh) (eqv star x x) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: a composite is in the operation case, not a witness *)
Example coh_wit_op_refused : T Gam (path (comp star x y x f g') wcoh) (eqv star x x) = false.
Proof. vm_compute. reflexivity. Qed.
(* refused: a variable is not a coherence *)
Example coh_wit_var_refused : T Gam (path f wcoh) (eqv star x y) = false.
Proof. vm_compute. reflexivity. Qed.
(* refused (P12): an arrow l : g ; f → 1_y in place of an ≡-cell *)
Example data_arrow_refused : T Gam (path f (wdata g g' l_arrow r)) (eqv star x y) = false.
Proof. vm_compute. reflexivity. Qed.

(* (coh) at ≡ is refused in the adopted basis, and allowed in the first version *)
Definition coh_eqv := coh (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty x).
Example coh_eqv_refused : T Gam coh_eqv (eqv star x x) = false. Proof. vm_compute. reflexivity. Qed.
Example coh_eqv_first : T1 Gam coh_eqv (eqv star x x) = true. Proof. vm_compute. reflexivity. Qed.

(* refused (P11): a coherence whose type mentions |refl| *)
Example coh_impure_refused :
  T Gam (coh (extend empty star)
           (arr (arr star (var 0) (var 0)) (unit star (var 0)) (bar star (var 0) (var 0) (refl (var 0))))
           (sub_extend sub_empty x))
    (arr (arr star x x) (unit star x) (bar star x x (refl x))) = false.
Proof. vm_compute. reflexivity. Qed.

(* (ind): symmetry, with motive b ≡ a over Θ = (a : ⋆) *)
Definition sym (c : Tm) (a b : Tm) :=
  ind (extend empty star) star (var 0) (eqv star (var 1) (var 0)) (sub_extend sub_empty a)
      (refl a) b c.
Example sym_ok : T Gam (sym e x y) (eqv star y x) = true. Proof. vm_compute. reflexivity. Qed.
Example sym_comp_ok :
  T Gam (ind_comp (extend empty star) star (var 0) (eqv star (var 1) (var 0)) (sub_extend sub_empty x) (refl x))
    (eqv (eqv star x x) (sym (refl x) x x) (refl x)) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused (P9): a motive of type ⋆ *)
Example motive_star_refused :
  T Gam (ind (extend empty star) star (var 0) star (sub_extend sub_empty x) x y e) star = false.
Proof. vm_compute. reflexivity. Qed.
(* refused: the base at refl must have the motive at (a, refl a) *)
Example ind_base_refused :
  T Gam (ind (extend empty star) star (var 0) (eqv star (var 1) (var 0)) (sub_extend sub_empty x) (refl y) y e)
    (eqv star y x) = false.
Proof. vm_compute. reflexivity. Qed.

(* The three ends of the theorem: check_tm decides has_ty soundly. *)
Lemma inv_derivable : derivable false coherence_case operation_case pasting Gam (path f w) (eqv star x y).
Proof. apply check_derivable; [exact ctx_ok|exact inv_ok]. Qed.
