(* Examples for the scheme mark [scheme n] (Syntax.v): it comes from the
   context's marks only. Here cocart is scheme 1 and cart is scheme 2. *)
From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks DesArity DesHeads
  Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Names Kernel.Certificates.
Import ListNotations.

Local Abbreviation K := kernel_name.
Definition cocart : mark := scheme 1.
Definition cart : mark := scheme 2.

(* (X : ⋆) (E : ⋆) (p : E → X)^cocart *)
Definition fib : Ctx K := extend (extend (extend empty star) star) (arr star (var 1) (var 0)).
Definition fib_world := kernel_world [(2, cocart)] fib.
Definition kit := cert_kit kernel_names primitive_kit [].

Example fib_checks : check_ctx kernel_names kit (premises_ok kernel_names kit false 1) fib_world fib = true.
Proof. vm_compute. reflexivity. Qed.
Example p_cocart : satisfies_mark kernel_names kit fib_world fib (var 2) cocart = true.
Proof. vm_compute. reflexivity. Qed.
(* Negative controls: another scheme, an unmarked world, and the identity of
   p's source, which no rule makes cocart. *)
Example p_not_cart : satisfies_mark kernel_names kit fib_world fib (var 2) cart = false.
Proof. vm_compute. reflexivity. Qed.
Example unmarked_not_cocart :
  satisfies_mark kernel_names kit (kernel_world [] fib) fib (var 2) cocart = false.
Proof. vm_compute. reflexivity. Qed.
Example scheme_not_inv : jinv (kernel_judge kernel_names kit fib_world fib (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
Example identity_not_cocart :
  satisfies_mark kernel_names kit fib_world fib (identity 0 sub_empty (var 1)) cocart = false.
Proof. vm_compute. reflexivity. Qed.
