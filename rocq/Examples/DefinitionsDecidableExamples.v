(* Examples of Core/DefinitionsDecidable.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.CheckerComplete Core.RuleDecidable.
Import ListNotations.
From CaTTExp Require Import Core.RegistryExamples.
From CaTTExp Require Import Core.DefinitionsDecidable.
Local Notation same := (same_name K base).
Local Notation T := (kernel_table eq_name eq_sound).
Local Notation dec := (definitions_dec Nat.eqb same_nat_sound).

Example lists : (dec listed, dec [(defined 0, sym_def); (defined 1, twice_def)]) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* An arity that is not a context is refused where it is written, also when its body does not use the bad entry. *)
Example bad_arity_refused : dec [(defined 0, {| def_arity := extend edge (eqv star (var 7) (var 9)); def_result := def_result sym_def; def_body := def_body sym_def |})] = false.
Proof. vm_compute. reflexivity. Qed.
Example over_the_list : let t := former (defined 1) d_nil (ids 3) in let d := typed_over Nat.eqb same_nat_sound listed edge t in
  (d (eqv star (var 0) (var 1)), d (eqv star (var 1) (var 0))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
