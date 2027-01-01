(* The complete Def 19 fixture uses the standard test verdict and a checked
   replay of the ordinary formation judgment. *)
From CaTTExp.Tests Require Import Common TestCorpus Def19FillerRegistry Def19TensorFixtureCheck.
From CaTTExp.Facts Require Import KernelDecidable.
From Stdlib Require Import List.
Import ListNotations.

Local Opaque check_full_el_tensor_exact check_kernel
  compact_filler_registry full_el_tensor_exact_judgment.

Local Lemma exact_el_tensor_result u :
  check_full_el_tensor_exact u =
    check_kernel (compact_filler_registry u) (full_el_tensor_exact_judgment u).
Proof. destruct u. exact check_full_el_tensor_exact_correspondence. Qed.

Definition exact_el_tensor_group (_ : unit) : list test :=
  [fun _ => Check_corresponding_judgment compact_filler_registry full_el_tensor_exact_judgment
    check_full_el_tensor_exact exact_el_tensor_result].

Definition extracted_fast_groups (_ : unit) : list (bool * (unit -> list test)) :=
  groups tt ++ [(true, exact_el_tensor_group)].
