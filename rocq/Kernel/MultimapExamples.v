From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax Kernel.Multimap Kernel.Names.
Import ListNotations.

(* Planar substitution at the middle slot: f : ⟪A, X, B⟫ → Z and g : ⟪C, D⟫ → X
   give ⟪A, C, D, B⟫ → Z. Variables are levels: A X B C D Z f g = 0 … 7. *)
Local Notation K := kernel_name.
Definition lst (vs : list nat) : Tm K := objlist multimap vs.
Definition hom vs z : Ty K := arr star (lst vs) (var z).
Definition objects : Ctx K := stars 6.
Definition G : Ctx K := extend (extend objects (hom [0; 1; 2] 5)) (hom [3; 4] 1).
Definition args : Sub K := sub_of [0; 1; 2; 3; 4; 5; 6; 7].
Definition composite : Tm K := former (multimap (mm_psub 1 1 1)) d_nil args.

Example composite_typed : infer_term 1 no_definitions [] G composite = Some (hom [0; 3; 4; 2] 5).
Proof. vm_compute. reflexivity. Qed.

(* The same with f's input list in the wrong order is rejected. *)
Definition G_bad : Ctx K := extend (extend objects (hom [1; 0; 2] 5)) (hom [3; 4] 1).
Example wrong_slot_rejected : infer_term 1 no_definitions [] G_bad composite = None.
Proof. vm_compute. reflexivity. Qed.

(* A singleton list is the object itself: substituting g : ⟪C, D⟫ → X into
   f : X → Z (a = c = 0) gives ⟪C, D⟫ → Z. Variables X C D Z f g = 0 … 5. *)
Definition G1 : Ctx K := extend (extend (stars 4) (hom [0] 3)) (hom [1; 2] 0).
Definition unary : Tm K := former (multimap (mm_psub 0 1 0)) d_nil (sub_of [0; 1; 2; 3; 4; 5]).
Example unary_typed : infer_term 1 no_definitions [] G1 unary = Some (hom [1; 2] 3).
Proof. vm_compute. reflexivity. Qed.

(* The list former is never applied to one object: mm_list 0 has two inputs. *)
Definition one : Tm K := former (multimap (mm_list 0)) d_nil (sub_of [0]).
Example singleton_rejected : infer_term 1 no_definitions [] (stars 1) one = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions composite_typed.
