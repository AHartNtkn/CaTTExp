(* Pullbacks and partially lax limits as last structures (Core/Structures.v). A
   diagram is a context of parameters. The signature has the apex, a leg for each
   object and a cell for each arrow. Marking an arrow of the diagram writes its
   cell with ≡ in place of →, so the pullback, the lax and the partially lax limit
   are one rule. The lift takes the whole cone at once: its row is a tuple with
   one entry for each entry of the signature, and there is no lifting rule for
   each kind of limit. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel Core.StructuresExamples.
Import ListNotations.

(* A, B, C, f : A → C, g : B → C *)
Definition cospan := ctx [star; star; star; ar 0 2; ar 1 2].
Definition head_ k i E := hd k false 5 i E.
Definition all_checks G := forallb (fun '(t, A) => checks G t A).

(* The pullback: X, p : X → A, q : X → B, e : p ; f ≡ q ; g *)
Definition square := eqv (ar 5 2) (comp (var 5) (var 0) (var 6) (var 2) (var 3)) (comp (var 5) (var 1) (var 7) (var 2) (var 4)).
Definition Epb := ctx [star; star; star; ar 0 2; ar 1 2; star; ar 5 0; ar 5 1; square].
Definition PB := head_ s_form 5 Epb (ids 5).
Definition legA := head_ s_gen 6 Epb (ids 5).
Definition legB := head_ s_gen 7 Epb (ids 5).
Example pullback_formed : all_checks cospan [
  (PB, star); (legA, arr star PB (var 0)); (legB, arr star PB (var 1));
  (head_ s_gen 8 Epb (ids 5), eqv (arr star PB (var 2)) (comp PB (var 0) legA (var 2) (var 3)) (comp PB (var 1) legB (var 2) (var 4)))] = true.
Proof. vm_compute. reflexivity. Qed.
(* A cone (X, p, q, e) gives ⟨p, q, e⟩ : X → PB, with its cells p ≡ ⟨p, q, e⟩ ; legA and q ≡ ⟨p, q, e⟩ ; legB *)
Definition cone := head_ s_lift 5 Epb (ids 9).
Example cone_lifts : all_checks Epb [
  (cone, arr star (var 5) PB);
  (usual false 5 6 (sig Epb), eqv (ar 5 0) (var 6) (comp (var 5) PB cone (var 0) legA));
  (usual false 5 7 (sig Epb), eqv (ar 5 1) (var 7) (comp (var 5) PB cone (var 1) legB))] = true.
Proof. vm_compute. reflexivity. Qed.
(* The cell at e says that ⟨p, q, e⟩ carries the universal square to e. *)
Definition typed_eqv G t : bool := match infer name T (check_premises name T 60) G t with Some (eqv _ _ _) => true | _ => false end.
Example cone_square : typed_eqv Epb (head_ s_lift_cell 8 Epb (ids 9)) = true.
Proof. vm_compute. reflexivity. Qed.
Example pullback_unit : checks cospan (uunit false 5 5 (sig Epb))
  (eqv (arr star PB PB) (head_ s_lift 5 Epb (subs [var 0; var 1; var 2; var 3; var 4; PB; legA; legB; head_ s_gen 8 Epb (ids 5)])) (one PB)) = true.
Proof. vm_compute. reflexivity. Qed.

(* The limit of the same diagram with a leg to C as well, with the cell over f marked and the
   cell over g lax: X, a : X → A, b : X → B, c : X → C, u : a ; f ≡ c, v : b ; g → c *)
Definition over_f (R : Ty name -> Tm name -> Tm name -> Ty name) := R (ar 5 2) (comp (var 5) (var 0) (var 6) (var 2) (var 3)) (var 8).
Definition over_g (R : Ty name -> Tm name -> Tm name -> Ty name) := R (ar 5 2) (comp (var 5) (var 1) (var 7) (var 2) (var 4)) (var 8).
Definition weighted R S := ctx [star; star; star; ar 0 2; ar 1 2; star; ar 5 0; ar 5 1; ar 5 2; over_f R; over_g S].
Definition partly := weighted eqv arr_last.
Example partly_lax : all_checks cospan [(head_ s_form 5 partly (ids 5), star)] &&
  (all_checks partly [(head_ s_lift 5 partly (ids 11), arr star (var 5) (head_ s_form 5 partly (ids 5)))] &&
   forallb (fun i => typed_eqv partly (head_ s_lift_cell i partly (ids 11))) [6; 7; 8; 9; 10]) = true.
Proof. vm_compute. reflexivity. Qed.
(* The marks are read: a cone with a directed cell over f is one over the lax limit, and none over the partly lax one. *)
Definition lax := weighted arr_last arr_last.
Example marks_are_read : (checks lax (head_ s_lift 5 lax (ids 11)) (arr star (var 5) (head_ s_form 5 lax (ids 5))),
  match infer name T (check_premises name T 60) lax (head_ s_lift 5 partly (ids 11)) with Some _ => true | None => false end) = (true, false).
Proof. vm_compute. reflexivity. Qed.
