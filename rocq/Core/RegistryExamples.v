(* Definitions over the coherence rule for ≡: symmetry, and its square, which uses it *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Maps Core.Definitions Core.Registry Core.ContractTable.
Import ListNotations.

Local Notation N := (named nat).
Definition same_nat_sound : forall a b, Nat.eqb a b = true -> a = b := fun a b => proj1 (Nat.eqb_eq a b).
Definition T : table N := kernel_table Nat.eqb same_nat_sound.
Definition cell_ (c : coh_name) : N := rule c.

(* x, y : ⋆, e : x ≡ y *)
Definition edge : Ctx N := extend (extend (extend empty star) star) (eqv star (var 0) (var 1)).
Definition sym_def : definition := {| def_arity := edge; def_result := eqv star (var 1) (var 0);
  def_body := coh_ cell_ edge (eqv star (var 1) (var 0)) (ids 3) |}.
Definition sym (x y e : Tm N) : Tm N := former (defined 0) d_nil (sub_extend (sub_extend (sub_extend sub_empty x) y) e).
Definition twice_def : definition := {| def_arity := edge; def_result := eqv star (var 0) (var 1);
  def_body := sym (var 1) (var 0) (sym (var 0) (var 1) (var 2)) |}.
Definition listed := [(defined 1, twice_def); (defined 0, sym_def)].
Definition checks_list := check_list T is_rule 9.
Example listed_checked : checks_list listed = true. Proof. vm_compute. reflexivity. Qed.
(* So the list is conservative, and the second body unfolds to a term without definitions. *)
Definition listed_ok : ok_list T is_rule listed := check_list_sound T is_rule 9 listed listed_checked.
Definition listed_conservative G t A := definitions_conservative Nat.eqb same_nat_sound Nat.eqb_refl listed G t A listed_ok.

