(* The coherence rule over contexts with invertible cells, on the examples of
   notes/invertible-cells-by-coherence.md §3, accepted and refused. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Coherence.
Import ListNotations.

Local Notation K := coh_name.
Definition fuel := 60.
Definition accepts := coh_checks fuel 60.
Definition ok D A := accept (fun c => c) Some fuel D A.
Definition C := coh_name.
Local Notation mcoh := (mcoh (fun c : C => c)).
Local Notation v := (@var C).
Definition o : Ty C := star.
Definition ext := @extend C.
Definition emp := @empty C.

(* x, y, c : x ≡ y *)
Definition one := ext (ext (ext emp o) o) (eqv o (v 0) (v 1)).
(* x, y, c : x ≡ y, z, d : y ≡ z *)
Definition two := ext (ext one o) (eqv o (v 1) (v 3)).

Example inverse : ok one (eqv o (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example refl_object : ok (ext emp o) (eqv o (v 0) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example composite : ok two (eqv o (v 0) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example as_arrow : ok one (arr o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.

(* the inverse and the composite as terms, and (c · d)⁻¹ ≡ d⁻¹ · c⁻¹ *)
Definition inv_ (a b c : Tm C) := mcoh one (eqv o (v 1) (v 0)) (sub_extend (sub_extend (sub_extend sub_empty a) b) c).
Definition cat_ (a b c d e : Tm C) := mcoh two (eqv o (v 0) (v 3))
  (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty a) b) c) d) e).
Example inverse_of_composite :
  ok two (eqv (eqv o (v 3) (v 0)) (inv_ (v 0) (v 3) (cat_ (v 0) (v 1) (v 2) (v 3) (v 4)))
                                  (cat_ (v 3) (v 1) (inv_ (v 1) (v 3) (v 4)) (v 0) (inv_ (v 0) (v 1) (v 2)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* x, y, f, f' : x → y, c : f ≡ f', z, g : y → z; f ; g ≡ f' ; g *)
Definition wh := ext (ext (ext (ext (ext (ext (ext emp o) o) (arr o (v 0) (v 1))) (arr o (v 0) (v 1)))
  (eqv (arr o (v 0) (v 1)) (v 2) (v 3))) o) (arr o (v 1) (v 5)).
Example whiskering : ok wh (eqv (arr o (v 0) (v 5)) (then_ o (v 0) (v 1) (v 5) (v 2) (v 6)) (then_ o (v 0) (v 1) (v 5) (v 3) (v 6))) = true.
Proof. vm_compute. reflexivity. Qed.

(* x, z, f : x → z, y, c : x ≡ y; y → z *)
Definition mv := ext (ext (ext (ext (ext emp o) o) (arr o (v 0) (v 1))) o) (eqv o (v 0) (v 3)).
Example moving : ok mv (arr o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.

(* associator: x, y, f, z, g, w, h *)
Definition path3 := ext (ext (ext (ext (ext (ext (ext emp o) o) (arr o (v 0) (v 1))) o) (arr o (v 1) (v 3))) o) (arr o (v 3) (v 5)).
Example associator : ok path3 (eqv (arr o (v 0) (v 5))
  (then_ o (v 0) (v 3) (v 5) (then_ o (v 0) (v 1) (v 3) (v 2) (v 4)) (v 6))
  (then_ o (v 0) (v 1) (v 5) (v 2) (then_ o (v 1) (v 3) (v 5) (v 4) (v 6)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused *)
Definition arrow := ext (ext (ext emp o) o) (arr o (v 0) (v 1)).
Example no_inverse_of_arrow : ok arrow (arr o (v 1) (v 0)) = false. Proof. vm_compute. reflexivity. Qed.
Example no_equiv_from_arrow : ok arrow (eqv o (v 0) (v 1)) = false. Proof. vm_compute. reflexivity. Qed.
(* a loop c : x ≡ x does not contract, so c ≡ refl_x is refused *)
Definition loop := ext (ext emp o) (eqv o (v 0) (v 0)).
Example no_loop_refl : ok loop (eqv (eqv o (v 0) (v 0)) (v 1) (refl_m (fun c : C => c) o (v 0))) = false.
Proof. vm_compute. reflexivity. Qed.
(* two cells c, d : x ≡ y; c ≡ d *)
Definition par := ext one (eqv o (v 0) (v 1)).
Example no_parallel : ok par (eqv (eqv o (v 0) (v 1)) (v 2) (v 3)) = false. Proof. vm_compute. reflexivity. Qed.

(* Typed terms, by the checker: refl at an object, and the inverse applied *)
Definition pt := ext emp o.
Example refl_typed : accepts (ext (ext pt o) (arr o (v 0) (v 1))) (refl_m (fun c : C => c) o (v 0)) (eqv o (v 0) (v 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example inverse_typed : accepts one (inv_ (v 0) (v 1) (v 2)) (eqv o (v 1) (v 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example inverse_wrong_type : accepts one (inv_ (v 0) (v 1) (v 2)) (eqv o (v 0) (v 1)) = false.
Proof. vm_compute. reflexivity. Qed.
(* Two points are not invertibly joined *)
Example no_equiv_points : ok (ext (ext emp o) o) (eqv o (v 0) (v 1)) = false. Proof. vm_compute. reflexivity. Qed.

(* (eqv): an arrow with inverse data (two inverses) gives x ≡ y, and its arrow is t *)
Definition E := eqv_ctx o.
Definition the_eqv := former (eqv_name false) (d_ty o d_nil) (ids 7).
Example eqv_typed : accepts E the_eqv (eqv o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example eqv_co_typed : accepts E (former (eqv_name true) (d_ty o d_nil) (ids 7))
  (eqv (arr o (v 0) (v 1)) (bar_m (fun c : C => c) o (v 0) (v 1) the_eqv) (v 2)) = true.
Proof. vm_compute. reflexivity. Qed.
(* |c| is accepted, and an arrow is not an invertible cell by (coh) alone *)
Example bar_accepted : ok one (arr o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example eqv_not_by_coh : ok E (eqv o (v 0) (v 1)) = false. Proof. vm_compute. reflexivity. Qed.

(* A disk at the type of its top cell, for → and ≡, in dimensions 1 to 3 *)
Definition d1 := ext (ext (ext emp o) o) (arr o (v 0) (v 1)).
Definition o1 := arr o (v 0) (v 1).
Definition d2 := ext (ext d1 o1) (arr o1 (v 2) (v 3)).
Definition o2 := arr o1 (v 2) (v 3).
Definition d3 := ext (ext d2 o2) (arr o2 (v 4) (v 5)).
Example disk1_arr : ok d1 o1 = true. Proof. vm_compute. reflexivity. Qed.
Example disk2_arr : ok d2 o2 = true. Proof. vm_compute. reflexivity. Qed.
Example disk3_arr : ok d3 (arr o2 (v 4) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
Example disk1_eqv : ok one (eqv o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example disk2_eqv : ok (ext (ext d1 o1) (eqv o1 (v 2) (v 3))) (eqv o1 (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example disk3_eqv : ok (ext (ext d2 o2) (eqv o2 (v 4) (v 5))) (eqv o2 (v 4) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
(* ≡ all the way down: x, y, c, d : x ≡ y, e : c ≡ d *)
Definition e1 := eqv o (v 0) (v 1).
Definition ee := ext (ext one e1) (eqv e1 (v 2) (v 3)).
Example disk2_eqv_eqv : ok ee (eqv e1 (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.

(* The general form and (coh-β): y ≡ x over one, through itself at ρ = (x, x, refl_x) *)
Definition rho := sub_extend (sub_extend (sub_extend sub_empty (v 0)) (v 0)) (refl_m (fun c : C => c) o (v 0)).
Definition kap := rho.
Example via_typed : accepts one (via (fun c : C => c) one (eqv o (v 1) (v 0)) one (eqv o (v 1) (v 0)) rho (ids 3)) (eqv o (v 1) (v 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example via_beta_typed : accepts pt (via_beta (fun c : C => c) one (eqv o (v 1) (v 0)) one (eqv o (v 1) (v 0)) rho (ids 1))
  (eqv (eqv o (v 0) (v 0)) (via (fun c : C => c) one (eqv o (v 1) (v 0)) one (eqv o (v 1) (v 0)) rho kap)
     (mcoh one (eqv o (v 1) (v 0)) rho)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: a pattern whose instance is not literally the contracted type *)
Example via_wrong_instance : accepts one (via (fun c : C => c) one (eqv o (v 1) (v 0)) one (eqv o (v 0) (v 1))
  (sub_extend (sub_extend (sub_extend sub_empty (v 0)) (v 1)) (v 2)) (ids 3)) (eqv o (v 1) (v 0)) = false.
Proof. vm_compute. reflexivity. Qed.
