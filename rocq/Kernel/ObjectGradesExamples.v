From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks Kernel.Rules Kernel.Worlds Kernel.Brep
  Kernel.BrepExamples Kernel.ObjectGrades.
Import ListNotations.

(* The grpd grades of initial algebras, computed by the hook of
   Kernel/ObjectGrades.v over the names of Kernel/BrepExamples.v. *)
Definition as_brep (k : name) := match k with n_brep b => Some b | n_des _ => None end.
Definition grades ms t := all_grades names name_eqb as_brep (fun _ _ => []) (fun _ _ _ => []) ms t.

(* ℕ with its zero out of A: grpd_g when A is, and at least grpd_1. *)
Example nat_grpd3 : grades [(0, grpd 3)] (N (var 0)) = [3]. Proof. reflexivity. Qed.
Example nat_grpd0 : grades [(0, grpd 0)] (N (var 0)) = [1]. Proof. reflexivity. Qed.
Example nat_unmarked : grades [] (N (var 0)) = []. Proof. reflexivity. Qed.
(* Nested: ℕ over ℕ over A *)
Example nat_nested : grades [(0, grpd 2)] (N (N (var 0))) = [2]. Proof. reflexivity. Qed.
(* A successor marked inv is X → X, so ℤ-like algebras keep the grade. *)
Example int_grpd2 : grades [(0, grpd 2)] (all_ nat_sig [(3, inv)] 1 1 (subs [var 0])) = [2].
Proof. reflexivity. Qed.
(* An inv mark on the zero A → X is outside the fragment: no grade. *)
Example zero_inv : grades [(0, grpd 2)] (all_ nat_sig [(2, inv)] 1 1 (subs [var 0])) = [].
Proof. reflexivity. Qed.
