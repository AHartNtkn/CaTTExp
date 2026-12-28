(* Certificates for (coh) (Core/Dag.v): an accepted certificate of the
   pure-CaTT checker, which reads no marks, is a derivation in this table. *)
From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import Core.Syntax Core.Typing Core.ContractExamples.
From CaTTExp Require DagTable DagSchedule DagGray Core.Dag.
Import ListNotations.
Local Open Scope positive_scope.
Definition certificates := Core.Dag.check_scheduled_gray_core T
  (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl).
(* 1_f : f → f over x, y : ⋆ and f : x → y. Ids count from 1. *)
Definition unit_items : list DagTable.item :=
  [DagTable.item_var 0%nat; DagTable.item_var 1%nat; DagTable.item_var 2%nat; DagTable.item_empty;
   DagTable.item_extend 4 DagTable.rstar; DagTable.item_extend 5 DagTable.rstar;
   DagTable.item_extend 6 (DagTable.rarr DagTable.rstar 1 2);
   DagTable.item_head 7 (DagTable.rarr (DagTable.rarr DagTable.rstar 1 2) 3 3);
   DagTable.item_coh 8 [3; 2; 1]].
(* Contexts are checked in order, and the ends of an arrow type are claims first. *)
Definition unit_claim A := [DagSchedule.check_context 4; DagSchedule.check_context 5; DagSchedule.check_context 6;
  DagSchedule.check_term_claim 6 1 DagTable.rstar; DagSchedule.check_term_claim 6 2 DagTable.rstar;
  DagSchedule.check_context 7; DagSchedule.check_term_claim 7 1 DagTable.rstar;
  DagSchedule.check_term_claim 7 2 DagTable.rstar; DagSchedule.check_term_claim 7 3 (DagTable.rarr DagTable.rstar 1 2);
  DagSchedule.check_coherence_head 8; DagSchedule.check_term_claim 7 9 A].
Definition unit_ty := DagTable.rarr (DagTable.rarr DagTable.rstar 1 2) 3 3.
Definition unit_query := {| DagTable.query_ctx := 7; DagTable.query_term := 9; DagTable.query_ty := unit_ty |}.
Example unit_certificate : DagGray.check_scheduled_gray unit_items (unit_claim unit_ty) unit_query = true.
Proof. vm_compute. reflexivity. Qed.
Definition unit_derivation := certificates _ _ _ unit_certificate.
(* Refused: the same coherence claimed at x → y *)
Example unit_wrong_type :
  DagGray.check_scheduled_gray unit_items (unit_claim (DagTable.rarr DagTable.rstar 1 2))
    {| DagTable.query_ctx := 7; DagTable.query_term := 9; DagTable.query_ty := DagTable.rarr DagTable.rstar 1 2 |} = false.
Proof. vm_compute. reflexivity. Qed.
