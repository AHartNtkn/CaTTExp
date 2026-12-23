(* Examples for the gap mark [mix lo gap hi] (Syntax.v), chapter 8's
   mix(P|Q): for now it comes from the context's marks only. *)
From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks DesArity DesHeads
  Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Multimap Kernel.Names Kernel.Certificates.
Import ListNotations.

Local Abbreviation K := kernel_name.
Definition lst vs : Tm K := objlist multimap vs.

(* (A W Z : ⋆) (t : ⟪A, W⟫ → Z)^mix(A|W) *)
Definition ctx : Ctx K := extend (extend (extend (extend empty star) star) star) (arr star (lst [0; 1]) (var 2)).
Definition marked := kernel_world [(3, mix 0 1 2)] ctx.
Definition kit := cert_kit kernel_names primitive_kit [].

Example ctx_checks : check_ctx kernel_names kit (premises_ok kernel_names kit false 1) marked ctx = true.
Proof. vm_compute. reflexivity. Qed.
Example t_mixed : satisfies_mark kernel_names kit marked ctx (var 3) (mix 0 1 2) = true.
Proof. vm_compute. reflexivity. Qed.
(* Negative controls: other blocks, an unmarked world, and other marks. *)
Example other_blocks : satisfies_mark kernel_names kit marked ctx (var 3) (mix 0 1 1) = false.
Proof. vm_compute. reflexivity. Qed.
Example unmarked : satisfies_mark kernel_names kit (kernel_world [] ctx) ctx (var 3) (mix 0 1 2) = false.
Proof. vm_compute. reflexivity. Qed.
Example mix_not_inv : jinv (kernel_judge kernel_names kit marked ctx (var 3)) = false.
Proof. vm_compute. reflexivity. Qed.
Example mix_not_scheme : satisfies_mark kernel_names kit marked ctx (var 3) (scheme 1%positive) = false.
Proof. vm_compute. reflexivity. Qed.
