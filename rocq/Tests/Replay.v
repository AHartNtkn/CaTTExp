(* Extract the verified checker and definition admission for replay. *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import KernelDecidable RegistrySound.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.

Set Warnings "-extraction".
Extraction "kernel.ml" check_kernel check_kernel_definition eqty eqtm eqentry
  whisk view at_arrow tensor_sg res_sg core_sg based postc.
