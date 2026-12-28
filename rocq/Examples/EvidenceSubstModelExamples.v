(* Examples of Schemes/EvidenceSubstModel.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith Bool.
From CaTTExp Require Import Schemes.EvidenceSubstModel.

(** The type of λ at evidence, [des e t ; t]: the evidence sits only in
    the (DES) argument, and the second [t] is the bare term. *)
Example lambda_type (e : Ev) (t : Tm) (σ : CSub) :
  tsub (app 0 (des e t) t) σ = app 0 (des (esub e σ) (tsub t σ)) (tsub t σ).
Proof. reflexivity. Qed.
Example lambda_type_var (m : nat) (σ : CSub) :
  tsub (app 0 (des (vmark 0 m) (var 0)) (var 0)) σ =
  app 0 (des (sk σ 0 m) (st σ 0)) (st σ 0).
Proof. reflexivity. Qed.
