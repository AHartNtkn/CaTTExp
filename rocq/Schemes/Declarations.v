(** Which scheme declarations are allowed (spec ch. 3 §3.9; notes/scheme-declarations.md).

    A block of schemes is declared at once. A name of the block may be the
    mark of an ∃-clause or the conclusion of a ∀-clause. It may occur nowhere
    else: not in the parameters of a ∀-clause (types or marks), not in the
    type of a clause, not in a term, and not inside a former there. This file
    has the check ([block_ok]), examples on both sides, the reason for it
    ([no_self_marking]: such a scheme has no towers), and the check that a
    scheme needs before (S-coh₁) may be used ([coh1_ok]).

    The kernel has no scheme declarations yet ([scheme n] in Syntax.v is only
    a name), so nothing here is wired into the judgment. *)

From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax.
Import ListNotations.

Section Check.
Context {K : Type} (marks_of : K -> list mark). (* the marks in a head's name, as for FULL *)

Definition in_block (blk : list positive) (m : mark) : bool :=
  match m with scheme n => existsb (Pos.eqb n) blk | _ => false end.
Definition marks_mention blk (ms : list mark) : bool := existsb (in_block blk) ms.

Fixpoint ty_mentions blk (A : Ty K) : bool :=
  match A with
  | star => false
  | arr B t u => ty_mentions blk B || (tm_mentions blk t || tm_mentions blk u)
  end
with tm_mentions blk (t : Tm K) : bool :=
  match t with
  | var _ => false
  | coh D A s => ctx_mentions blk D || (ty_mentions blk A || sub_mentions blk s)
  | cst k => marks_mention blk (marks_of k)
  | former k d s => marks_mention blk (marks_of k) || (data_mentions blk d || sub_mentions blk s)
  end
with ctx_mentions blk (G : Ctx K) : bool :=
  match G with empty => false | extend G A => ctx_mentions blk G || ty_mentions blk A end
with sub_mentions blk (s : Sub K) : bool :=
  match s with sub_empty => false | sub_extend s t => sub_mentions blk s || tm_mentions blk t end
with data_mentions blk (d : Data K) : bool :=
  match d with
  | d_nil => false
  | d_ctx G ms d => ctx_mentions blk G || (marks_mention blk (map snd ms) || data_mentions blk d)
  | d_ty A d => ty_mentions blk A || data_mentions blk d
  | d_tm t d => tm_mentions blk t || data_mentions blk d
  | d_sub s d => sub_mentions blk s || data_mentions blk d
  end.

(** "∃ c : A, with these marks" and "∀ Π (with these marks), s carries R".
    The parameters are the entries that Π adds to the base; a clause without
    parameters is a parameter-free mark clause. *)
Record ex_clause := mk_ex { ex_type : Ty K; ex_marks : list mark }.
Record all_clause := mk_all { params : list (Ty K * list mark); subject : Tm K; concludes : mark }.
Record decl := mk_decl { exs : list ex_clause; alls : list all_clause }.

Definition ex_ok blk c := negb (ty_mentions blk (ex_type c)).
Definition all_ok blk c :=
  forallb (fun '(A, ms) => negb (ty_mentions blk A || marks_mention blk ms)) (params c) &&
  negb (tm_mentions blk (subject c)).
Definition decl_ok blk d := forallb (ex_ok blk) (exs d) && forallb (all_ok blk) (alls d).
Definition block_ok (b : list (positive * decl)) : bool :=
  forallb (fun '(_, d) => decl_ok (map fst b) d) b.

(** (S-intro), certificates and (S-coh₁) may conclude a scheme only if it has
    no ∀-clause with parameters. For (S-coh₁) the same is asked of every scheme
    that its clauses name; [done] is the list of schemes already accepted. *)
Definition no_params (d : decl) : bool :=
  forallb (fun c => match params c with [] => true | _ => false end) (alls d).
Definition named (d : decl) : list mark := flat_map ex_marks (exs d) ++ map concludes (alls d).
Definition coh1_ok (done : list positive) (b : list (positive * decl)) : bool :=
  forallb (fun '(_, d) => no_params d &&
    forallb (fun m => match m with scheme n => existsb (Pos.eqb n) (map fst b ++ done) | _ => true end) (named d)) b.
End Check.

(** * Examples, over the disc context (u v : ⋆) (t : u → v) = levels 0, 1, 2 *)
Section Examples.
(* One head, standing for FULL: its name lists the marks it asks for. *)
Definition Kx := list mark.
Definition marks_ofx (k : Kx) : list mark := k.
Abbreviation P := (scheme 1). Abbreviation Q := (scheme 2). Abbreviation Old := (scheme 9).
Definition hom : Ty Kx := arr star (var 0) (var 1).
Definition all ps s R : @all_clause Kx := mk_all ps s R.
Abbreviation ok := (block_ok marks_ofx).

(* Curry: ∀ (y : u → v)^P (c : y → t)^inv. t carries inv *)
Definition curry : decl := mk_decl [] [all [(hom, [P]); (arr hom (var 3) (var 2), [inv])] (var 2) inv].
Example curry_refused : ok [(1%positive, curry)] = false. Proof. reflexivity. Qed.
(* Two schemes that mark each other's parameters. *)
Definition mutual1 : decl := mk_decl [] [all [(hom, [Q])] (var 2) inv].
Definition mutual2 : decl := mk_decl [] [all [(hom, [P])] (var 2) inv].
Example mutual_refused : ok [(1%positive, mutual1); (2%positive, mutual2)] = false. Proof. reflexivity. Qed.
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
Example collapse_no_coh1 : coh1_ok [] [(1%positive, collapse)] = false. Proof. reflexivity. Qed.
Example names_collapse : coh1_ok [] [(2%positive, asks)] = false. Proof. reflexivity. Qed.
Example recursive_coh1 : coh1_ok [] [(1%positive, mk_decl [mk_ex hom [P]] [])] = true. Proof. reflexivity. Qed.
End Examples.

(** * Why: the declaration [curry] has no towers *)

(** Whatever family [X] interprets P, if P-evidence for t is the same thing as
    a function from the instances (y, c, p) of the parameters to evidence that
    t is [Good], then every cell is Good. Only the logical equivalence is used,
    so this covers the product reading and the natural one. *)
Theorem no_self_marking (Cell : Type) (R : Cell -> Cell -> Type) (Good : Cell -> Type)
  (refl : forall t, R t t) (move : forall y t, R y t -> Good y -> Good t)
  (X : Cell -> Type)
  (out : forall t, X t -> forall y, X y -> R y t -> Good t)
  (into : forall t, (forall y, X y -> R y t -> Good t) -> X t) :
  forall t, Good t.
Proof.
  intros t.
  assert (good : forall y, X y -> Good y) by (intros y p; exact (out y p y p (refl y))).
  exact (good t (into t (fun y p c => move y t c (good y p)))).
Qed.

(** One direction is harmless: with [out] alone, the empty family is a model.
    The kernel has only [out] ((S-∀)), since ∀-clauses with parameters have no
    introduction rule. *)
Example only_out_is_harmless (Cell : Type) (R : Cell -> Cell -> Type) (Good : Cell -> Type) :
  let X := fun _ : Cell => Empty_set in forall t, X t -> forall y, X y -> R y t -> Good t.
Proof. intros X t []. Qed.
