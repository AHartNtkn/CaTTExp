From CaTTExp Require Import Syntax Kernel.Names Naturality.Cylinder Naturality.Lid.
From CaTTExp Require Export Naturality.TopFillerCore.

(* In the kernel, opposites are (DES) inverses. *)
Definition kernel_filler : nat -> filler (K:=kernel_name) :=
  top_filler kernel_name_eqb (fun c => fst (linv c)).
