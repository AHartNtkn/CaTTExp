(* Definitions over the rules for ≡: symmetry, and its square, which uses it *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Maps Core.Definitions Core.Registry Core.CellsTable.
Import ListNotations.

Local Notation N := (named nat).
Definition same_nat_sound : forall a b, Nat.eqb a b = true -> a = b := fun a b => proj1 (Nat.eqb_eq a b).
Definition T : table N := kernel_table Nat.eqb same_nat_sound.
Definition cell_ (c : cell_name) : N := rule c.

(* x, y : ⋆, e : x ≡ y *)
Definition edge : Ctx N := extend (extend (extend empty star) star) (eqv star (var 0) (var 1)).
Definition sym_def : definition := {| def_arity := edge; def_result := eqv star (var 1) (var 0);
  def_body := ind cell_ (extend empty star) star (var 0) (eqv star (var 1) (var 0)) (sub_extend sub_empty (var 0)) (refl cell_ star (var 0)) (var 1) (var 2) |}.
Definition sym (x y e : Tm N) : Tm N := former (defined 0) d_nil (sub_extend (sub_extend (sub_extend sub_empty x) y) e).
Definition twice_def : definition := {| def_arity := edge; def_result := eqv star (var 0) (var 1);
  def_body := sym (var 1) (var 0) (sym (var 0) (var 1) (var 2)) |}.
Definition listed := [(defined 1, twice_def); (defined 0, sym_def)].
Definition checks_list := check_list T is_rule 9.
Example listed_checked : checks_list listed = true. Proof. vm_compute. reflexivity. Qed.
(* So the list is conservative, and the second body unfolds to a term without definitions. *)
Definition listed_ok : ok_list T is_rule listed := check_list_sound T is_rule 9 listed listed_checked.
Definition listed_conservative G t A := definitions_conservative Nat.eqb same_nat_sound Nat.eqb_refl listed G t A listed_ok.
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
Example rule_name_refused : checks_list [(rule refl_name, sym_def)] = false. Proof. vm_compute. reflexivity. Qed.
(* A later entry may take a name again. The earlier body was unfolded when it was checked, so this is harmless. *)
Example name_again : checks_list [(defined 0, twice_def); (defined 0, sym_def)] = true. Proof. vm_compute. reflexivity. Qed.
