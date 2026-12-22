From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax GrayMarks.
From CaTTExp.Design Require Import HeadKernel.
Import ListNotations.
Import GrayMarks (jinv).

(* Checks for notes/reviews/rocq-kernel-design-reading-2026-12-22.md.
   Like HeadKernel, this file only computes. *)

Definition ctx := fold_left extend.

(* (BREP-mark): an unbased sort X with an operation d : X -> X marked inv. *)
Definition e1 := ctx [star; obs 0 0] empty.
Definition m1 : marks := [(1, inv)].
Definition all1 := forall_at e1 m1 0 0 nil_sub.
Definition leg1 := leg_at e1 m1 0 0 (model empty 0 nil_sub e1).
Definition body1 := comp all1 (var 0) leg1 (var 0) (var 1).      (* π ; d over X, d *)
Definition gen_d := app (lam 0 0 0) (ictx empty [] (ictx e1 m1 (isub nil_sub (itm all1 (itm body1 inil))))) nil_sub.

(* The generic model's operation d_G : ∀ -> ∀ is formed... *)
Example gen_d_typed : checks [] empty gen_d (arr star all1 all1) = true.
Proof. vm_compute. reflexivity. Qed.

(* ...but no field of the record makes it inv, as (BREP-mark) requires: lam
   has no lifts. *)
Example gen_d_not_inv : jinv (judge 60 [] gen_d) = false.
Proof. vm_compute. reflexivity. Qed.

(* Making lam a lift of its body would not help: the body π ; d is not inv
   when d is, because the leg π is not. So (BREP-mark) needs a field of its
   own, not the lifts field. *)
Example body_not_inv : jinv (judge 60 m1 body1) = false.
Proof. vm_compute. reflexivity. Qed.
