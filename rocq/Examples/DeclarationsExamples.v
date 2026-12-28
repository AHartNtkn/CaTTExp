(* Examples of Schemes/Declarations.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax.
Import ListNotations.
From CaTTExp Require Import Schemes.Declarations.

Example curry_refused : ok [(1%positive, curry)] = false. Proof. reflexivity. Qed.
Example mutual_refused : ok [(1%positive, mutual1); (2%positive, mutual2)] = false. Proof. reflexivity. Qed.
(* A block given in part passes, so the caller must give the whole component. *)
Example part_of_block_passes : ok [(1%positive, mutual1)] = true. Proof. reflexivity. Qed.
Example hidden_refused : ok [(1%positive, mutual1); (2%positive, asks)] = false. Proof. reflexivity. Qed.
Example former_in_params : ok [(1%positive, mk_decl [] [all [(arr star (var 0) (full_at P), [])] (var 2) inv])] = false.
Proof. reflexivity. Qed.
Example index_in_params : ok [(1%positive, mk_decl [] [all [(arr star (bound_at P) (var 0), [])] (var 2) inv])] = false.
Proof. reflexivity. Qed.
Example former_in_clause : ok [(1%positive, mk_decl [mk_ex (arr star (full_at P) (var 0)) []] [])] = false.
Proof. reflexivity. Qed.
Example former_in_subject : ok [(1%positive, mk_decl [] [all [] (bound_at P) inv])] = false. Proof. reflexivity. Qed.
(* Accepted: a recursive ∃-clause mark (as Inv has), a recursive conclusion,
   mutual conclusions (as cocart and cart have), an older scheme anywhere. *)
Example recursive_mark : ok [(1%positive, mk_decl [mk_ex hom [P]] [])] = true. Proof. reflexivity. Qed.
Example recursive_conclusion : ok [(1%positive, mk_decl [] [all [(hom, [inv])] (var 3) P])] = true. Proof. reflexivity. Qed.
Example mutual_conclusions :
  ok [(1%positive, mk_decl [] [all [] (var 2) Q]); (2%positive, mk_decl [] [all [] (var 2) P])] = true.
Proof. reflexivity. Qed.
Example older_anywhere :
  ok [(1%positive, mk_decl [mk_ex (arr star (full_at Old) (var 0)) []] [all [(hom, [Old])] (var 2) inv])] = true.
Proof. reflexivity. Qed.
Example collapse_declared : ok [(1%positive, collapse)] = true. Proof. reflexivity. Qed.
Example collapse_no_coh1 : coh1 [] [(1%positive, collapse)] = false. Proof. reflexivity. Qed.
(* [asks] names scheme 1. It is refused while 1 is not accepted, and passes once it is. *)
Example names_not_accepted : coh1 [] [(2%positive, asks)] = false. Proof. reflexivity. Qed.
Example names_accepted : coh1 [1%positive] [(2%positive, asks)] = true. Proof. reflexivity. Qed.
(* Declared together with [collapse], the block is refused because [collapse] is in it. *)
Example block_with_collapse : coh1 [] [(1%positive, collapse); (2%positive, asks)] = false. Proof. reflexivity. Qed.
Example free_clause_declared : ok [(1%positive, free_clause)] = true. Proof. reflexivity. Qed.
Example free_clause_no_coh1 : coh1 [] [(1%positive, free_clause)] = false. Proof. reflexivity. Qed.
Example free_clause_owed : owed free_clause = Some [at_term (var 2) inv]. Proof. reflexivity. Qed.
Example free_clause_prop : prop_needs (mk_decl [] [all [] (var 2) Q]) = [Q]. Proof. reflexivity. Qed.
Example collapse_owed : owed collapse = None. Proof. reflexivity. Qed.
Example names_inside : coh1 [] [(2%positive, asks_inside)] = false. Proof. reflexivity. Qed.
Example names_inside_done : coh1 [1%positive] [(2%positive, asks_inside)] = true. Proof. reflexivity. Qed.
Example recursive_coh1 : coh1 [] [(1%positive, mk_decl [mk_ex hom [P]] [])] = true. Proof. reflexivity. Qed.
(** One direction is harmless: with [out] alone, the empty family is a model.
    The kernel has only [out] ((S-∀)), since ∀-clauses with parameters have no
    introduction rule. *)
Example only_out_is_harmless (Cell : Type) (R : Cell -> Cell -> Type)
  (Inv2 : forall y t, R y t -> Type) (Good : Cell -> Type) :
  let X := fun _ : Cell => Empty_set in
  forall t, X t -> forall y, X y -> forall c : R y t, Inv2 y t c -> Good t.
Proof. intros X t []. Qed.
