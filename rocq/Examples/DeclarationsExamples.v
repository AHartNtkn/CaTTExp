(* Examples of Schemes/Declarations.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax.
Import ListNotations.
From CaTTExp Require Import Schemes.Declarations.

(** * Examples, over the disc context (u v : ⋆) (t : u → v) = levels 0, 1, 2 *)
Section Examples.
(* One head, standing for FULL: its name lists the marks it asks for. *)
Definition Kx := list mark.
Definition marks_ofx (k : Kx) : list mark := k.
Abbreviation P := (scheme 1). Abbreviation Q := (scheme 2). Abbreviation Old := (scheme 9).
Definition hom : Ty Kx := arr star (var 0) (var 1).
Definition all ps s R : @all_clause Kx := mk_all ps s R.
Abbreviation ok := (block_ok marks_ofx). Abbreviation coh1 := (coh1_ok marks_ofx).

(* Curry: ∀ (y : u → v)^P (c : y → t)^inv. t carries inv *)
Definition curry : decl := mk_decl [] [all [(hom, [P]); (arr hom (var 3) (var 2), [inv])] (var 2) inv].
Example curry_refused : ok [(1%positive, curry)] = false. Proof. reflexivity. Qed.
(* Two schemes that mark each other's parameters. *)
Definition mutual1 : decl := mk_decl [] [all [(hom, [Q])] (var 2) inv].
Definition mutual2 : decl := mk_decl [] [all [(hom, [P])] (var 2) inv].
Example mutual_refused : ok [(1%positive, mutual1); (2%positive, mutual2)] = false. Proof. reflexivity. Qed.
(* A block given in part passes, so the caller must give the whole component. *)
Example part_of_block_passes : ok [(1%positive, mutual1)] = true. Proof. reflexivity. Qed.
(* The name hidden one step away: P's parameter carries Q, and Q asks for P. *)
Definition asks : decl := mk_decl [mk_ex hom [P]] [].
Example hidden_refused : ok [(1%positive, mutual1); (2%positive, asks)] = false. Proof. reflexivity. Qed.
(* In a former's name (FULL at the mark P) or in its index (a context with a
   marked variable), in a parameter's type, a clause's type and a term. *)
Definition full_at (m : mark) : Tm Kx := former [m] d_nil sub_empty.
Definition bound_at (m : mark) : Tm Kx := former [] (d_ctx (extend empty star) [(0, m)] d_nil) sub_empty.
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

(* (S-coh₁): "every arrow out of v is inv" has no ∃-clause, so a check that
   looks at clause cells only would pass it, and 1_v would make every arrow
   out of v invertible. It has a parameter, so it is refused, and so is a
   scheme that names it. *)
Definition collapse : decl := mk_decl [] [all [(star, []); (arr star (var 1) (var 3), [])] (var 4) inv].
Example collapse_declared : ok [(1%positive, collapse)] = true. Proof. reflexivity. Qed.
Example collapse_no_coh1 : coh1 [] [(1%positive, collapse)] = false. Proof. reflexivity. Qed.
(* [asks] names scheme 1. It is refused while 1 is not accepted, and passes once it is. *)
Example names_not_accepted : coh1 [] [(2%positive, asks)] = false. Proof. reflexivity. Qed.
Example names_accepted : coh1 [1%positive] [(2%positive, asks)] = true. Proof. reflexivity. Qed.
(* Declared together with [collapse], the block is refused because [collapse] is in it. *)
Example block_with_collapse : coh1 [] [(1%positive, collapse); (2%positive, asks)] = false. Proof. reflexivity. Qed.
(* The same collapse without parameters, over the 2-disc (x y : ⋆) (u v : x → y)
   (t : u → v) = levels 0 to 4: "the source u of t is inv". At t = 1_u it holds
   for every arrow u, so (S-coh₁) would make every arrow invertible. (The note
   has "u ; 1_y is inv"; u itself is enough.) The clause has no cell, so
   (S-coh₁) proves nothing for it. (S-intro) owes its evidence, and (PROP)
   looks at its conclusion. *)
Definition free_clause : decl := mk_decl [] [all [] (var 2) inv].
Example free_clause_declared : ok [(1%positive, free_clause)] = true. Proof. reflexivity. Qed.
Example free_clause_no_coh1 : coh1 [] [(1%positive, free_clause)] = false. Proof. reflexivity. Qed.
Example free_clause_owed : owed free_clause = Some [at_term (var 2) inv]. Proof. reflexivity. Qed.
Example free_clause_prop : prop_needs (mk_decl [] [all [] (var 2) Q]) = [Q]. Proof. reflexivity. Qed.
Example collapse_owed : owed collapse = None. Proof. reflexivity. Qed.
(* A scheme named inside a former in a clause's type must be accepted first. *)
Definition asks_inside : decl := mk_decl [mk_ex (arr star (full_at P) (var 0)) []] [].
Example names_inside : coh1 [] [(2%positive, asks_inside)] = false. Proof. reflexivity. Qed.
Example names_inside_done : coh1 [1%positive] [(2%positive, asks_inside)] = true. Proof. reflexivity. Qed.
Example recursive_coh1 : coh1 [] [(1%positive, mk_decl [mk_ex hom [P]] [])] = true. Proof. reflexivity. Qed.
End Examples.

(** One direction is harmless: with [out] alone, the empty family is a model.
    The kernel has only [out] ((S-∀)), since ∀-clauses with parameters have no
    introduction rule. *)
Example only_out_is_harmless (Cell : Type) (R : Cell -> Cell -> Type)
  (Inv2 : forall y t, R y t -> Type) (Good : Cell -> Type) :
  let X := fun _ : Cell => Empty_set in
  forall t, X t -> forall y, X y -> forall c : R y t, Inv2 y t c -> Good t.
Proof. intros X t []. Qed.
