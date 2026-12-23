(* Coinductive objects: last structures with the carrier in a target
   (spec/kernel-summary.md §6, "Notation"), on Core/Structures.v. Streams over
   A, the last structure of (A; X; h : X → A; t : X → X): its head and tail,
   the corecursor as the lift at a coalgebra with its two cells, and (unit). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.StructuresExamples.
Import ListNotations.

Definition typed G t := infer name T (check_premises name T 60) G t.
Definition Ax := ctx [star].
Definition Es := ctx [star; star; ar 1 0; ar 1 1].
Definition Str := hd s_form false 1 1 Es (ids 1).
Definition head := hd s_gen false 1 2 Es (ids 1).
Definition tail := hd s_gen false 1 3 Es (ids 1).
Example str_formed : checks Ax Str star = true.
Proof. vm_compute. reflexivity. Qed.
Example str_ops : (checks Ax head (arr star Str (var 0)), checks Ax tail (arr star Str Str)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* the corecursor at a coalgebra (A; Y; h; t), and h ≡ [σ] ; head, t ; [σ] ≡ [σ] ; tail *)
Definition corec := hd s_lift false 1 1 Es (ids 4).
Definition StrE := hd s_form false 1 1 Es (subs [var 0]).
Example corec_typed : checks Es corec (arr star (var 1) StrE) = true.
Proof. vm_compute. reflexivity. Qed.
Definition headE := hd s_gen false 1 2 Es (subs [var 0]).
Definition tailE := hd s_gen false 1 3 Es (subs [var 0]).
Example corec_head : checks Es (hd s_lift_cell false 1 2 Es (ids 4))
  (eqv (ar 1 0) (var 2) (comp (var 1) StrE corec (var 0) headE)) = true.
Proof. vm_compute. reflexivity. Qed.
Example corec_tail : checks Es (hd s_lift_cell false 1 3 Es (ids 4))
  (eqv (arr star (var 1) StrE) (comp (var 1) (var 1) (var 3) StrE corec) (comp (var 1) StrE corec StrE tailE)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): the corecursor at the universal coalgebra is the identity *)
Example str_unit : checks Ax (hd s_unit false 1 1 Es (ids 1))
  (eqv (arr star Str Str) (hd s_lift false 1 1 Es (subs [var 0; Str; head; tail])) (one Str)) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: an entry whose source is not the carrier, (A; X; c : A → X), has no last structure here *)
Example no_last_from_A : typed Ax (hd s_form false 1 1 (ctx [star; star; ar 0 1]) (ids 1)) = None.
Proof. vm_compute. reflexivity. Qed.
