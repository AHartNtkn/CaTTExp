(* Terms with names, judged after expansion (Core/Abbreviations.v): symmetry and its square, a name inside a
   coherence, and a body that is a variable. The table with opaque definitions
   refuses the last two. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Definitions Core.Registry Core.ContractTable Core.RegistryExamples Core.Abbreviations.
Import ListNotations.
Local Notation N := (named nat).

(* f : x → y, and the composite of the one arrow f *)
Definition arrow : Ctx N := extend (extend (extend empty star) star) (arr star (var 0) (var 1)).
Definition same_def : definition := {| def_arity := arrow; def_result := arr star (var 0) (var 1); def_body := coh arrow (arr star (var 0) (var 1)) (ids 3) |}.
Definition same_as (x y f : Tm N) : Tm N := former (defined 2) d_nil (sub_extend (sub_extend (sub_extend sub_empty x) y) f).
(* f is the composite of f, with the composite written by its name inside the coherence *)
Definition unary : Tm N := coh arrow (arr (arr star (var 0) (var 1)) (same_as (var 0) (var 1) (var 2)) (var 2)) (ids 3).
Definition unary_def : definition := {| def_arity := arrow; def_result := arr (arr star (var 0) (var 1)) (same_as (var 0) (var 1) (var 2)) (var 2); def_body := unary |}.
(* A name for a variable *)
Definition last_def : definition := {| def_arity := arrow; def_result := arr star (var 0) (var 1); def_body := var 2 |}.

Definition names := [(defined 4, last_def); (defined 3, unary_def); (defined 2, same_def); (defined 1, twice_def); (defined 0, sym_def)].
Example names_checked : library_checks T 9 names = true. Proof. vm_compute. reflexivity. Qed.
Example opaque_accepts : checks_list [(defined 2, same_def)] = true. Proof. vm_compute. reflexivity. Qed.
Example opaque_refuses_in_coherence : checks_list [(defined 3, unary_def); (defined 2, same_def)] = false. Proof. vm_compute. reflexivity. Qed.
Example opaque_refuses_variable : checks_list [(defined 4, last_def)] = false. Proof. vm_compute. reflexivity. Qed.

(* Refused: a wrong type, and a name used before it is there *)
Example wrong_type : library_checks T 9 [(defined 0, {| def_arity := edge; def_result := eqv star (var 0) (var 1); def_body := def_body sym_def |})] = false.
Proof. vm_compute. reflexivity. Qed.
Example too_early : library_checks T 9 [(defined 0, sym_def); (defined 1, twice_def)] = false. Proof. vm_compute. reflexivity. Qed.
