(* Examples of Core/RegistryExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Maps Core.Definitions Core.Registry Core.ContractTable.
Import ListNotations.
From CaTTExp Require Import Core.RegistryExamples.
Local Notation N := (named nat).

Example twice_unfolds : option_map def_body (registered T listed (defined 1)) =
  Some (map_tm (unfold T (registered T [(defined 0, sym_def)])) (def_body twice_def)).
Proof. reflexivity. Qed.
Example unfolded_checked : match registered T listed (defined 1) with
  | Some d => checks N T 9 edge (def_body d) (eqv star (var 0) (var 1)) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: a wrong type, a definition used before it is made, a body that uses
   its own name, and the name of a rule *)
Example wrong_type_refused : checks_list [(defined 0, {| def_arity := edge; def_result := eqv star (var 0) (var 1); def_body := def_body sym_def |})] = false.
Proof. vm_compute. reflexivity. Qed.
Example too_early_refused : checks_list [(defined 0, sym_def); (defined 1, twice_def)] = false. Proof. vm_compute. reflexivity. Qed.
Example itself_refused : checks_list [(defined 0, {| def_arity := edge; def_result := eqv star (var 1) (var 0); def_body := sym (var 0) (var 1) (var 2) |})] = false.
Proof. vm_compute. reflexivity. Qed.
Example rule_name_refused : checks_list [(rule plain_name, sym_def)] = false. Proof. vm_compute. reflexivity. Qed.
(* A later entry may take a name again. The earlier body was unfolded when it was checked, so this is harmless. *)
Example name_again : checks_list [(defined 0, twice_def); (defined 0, sym_def)] = true. Proof. vm_compute. reflexivity. Qed.
