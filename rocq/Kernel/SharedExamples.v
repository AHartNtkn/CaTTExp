From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax DagTable GrayMarks Kernel.Names DagOperations Kernel.Shared Kernel.Examples.
Import ListNotations.

(* The nested certificate of Kernel.Examples, checked by the shared checker:
   each row once, in the order below. World (true, 3) is the root's (x y : ⋆,
   f : x → y, with f's marks); world (false, 3) is the coherence head's,
   whose context is the same row 7, checked alone. *)
Local Open Scope positive_scope.

Definition nested_schedule : list kaction :=
  [kcheck_context true 3 4; kcheck_context true 3 5; kcheck_context true 3 6;
   kcheck_claim true 3 6 1 rstar; kcheck_claim true 3 6 2 rstar; kcheck_context true 3 7;
   kcheck_context false 3 4; kcheck_context false 3 5; kcheck_context false 3 6;
   kcheck_claim false 3 6 1 rstar; kcheck_claim false 3 6 2 rstar; kcheck_context false 3 7;
   kcheck_claim false 3 7 1 rstar; kcheck_claim false 3 7 2 rstar;
   kcheck_claim false 3 7 3 (rarr rstar 1 2); kcheck_head 15;
   kcheck_claim true 3 7 1 rstar; kcheck_claim true 3 7 2 rstar;
   kcheck_claim true 3 7 3 (rarr rstar 1 2);
   kcheck_claim true 3 7 10 (rarr rstar 1 2);
   kcheck_claim true 3 7 11 (rarr rstar 2 1);
   kcheck_claim true 3 7 14 (rarr rstar 2 1);
   kcheck_claim true 3 7 16 (rarr (rarr rstar 2 1) 14 14)].

Example nested_shared_accepted :
  check_shared nested_certificate nested_schedule nested_query arrow_marks
    (Some {| jinv := true; jps := true |}) = true.
Proof. vm_compute. reflexivity. Qed.

(* Without f's mark, (DES) at the opaque copy of f has no inv argument. *)
Example nested_shared_rejects_unmarked_argument :
  check_shared nested_certificate nested_schedule nested_query [] None = false.
Proof. vm_compute. reflexivity. Qed.

(* A schedule that uses a claim before it is made is refused. *)
Example nested_shared_rejects_unordered :
  check_shared nested_certificate (rev nested_schedule) nested_query arrow_marks None = false.
Proof. vm_compute. reflexivity. Qed.
