(** Which scheme declarations are allowed, in the extension of the kernel by
    user-declared marks (notes/declared-marks-extension.md; notes/scheme-declarations.md).

    A block of schemes is declared at once. A name of the block may be the
    mark of an ∃-clause or the conclusion of a ∀-clause. It may occur nowhere
    else: not in the parameters of a ∀-clause (types or marks), not in the
    type of a clause, not in a term, and not inside a former there. This file
    has the check ([block_ok]), examples on both sides, the reason for it
    ([no_self_marking]: such a scheme has no towers), and the check that a
    scheme needs before (S-coh₁) may be used ([coh1_ok]).

    The kernel itself has a fixed list of marks (spec ch. 3 §3.9, ledger S97) and
    no declarations: [scheme n] in Syntax.v is only a name, and nothing here is
    wired into the judgment. *)

From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax.
Import ListNotations.

Section Check.
Context {K : Type} (marks_of : K -> list mark). (* the marks in a head's name, as for FULL *)

(** "A mark satisfying [p] occurs in …", at any depth, inside formers too. *)
Definition marks_mention (p : mark -> bool) (ms : list mark) : bool := existsb p ms.

Fixpoint ty_mentions p (A : Ty K) : bool :=
  match A with
  | star => false
  | arr B t u => ty_mentions p B || (tm_mentions p t || tm_mentions p u)
  end
with tm_mentions p (t : Tm K) : bool :=
  match t with
  | var _ => false
  | coh D A s => ctx_mentions p D || (ty_mentions p A || sub_mentions p s)
  | cst k => marks_mention p (marks_of k)
  | former k d s => marks_mention p (marks_of k) || (data_mentions p d || sub_mentions p s)
  end
with ctx_mentions p (G : Ctx K) : bool :=
  match G with empty => false | extend G A => ctx_mentions p G || ty_mentions p A end
with sub_mentions p (s : Sub K) : bool :=
  match s with sub_empty => false | sub_extend s t => sub_mentions p s || tm_mentions p t end
with data_mentions p (d : Data K) : bool :=
  match d with
  | d_nil => false
  | d_ctx G ms d => ctx_mentions p G || (marks_mention p (map snd ms) || data_mentions p d)
  | d_ty A d => ty_mentions p A || data_mentions p d
  | d_tm t d => tm_mentions p t || data_mentions p d
  | d_sub s d => sub_mentions p s || data_mentions p d
  end.

Definition in_block (blk : list positive) (m : mark) : bool :=
  match m with scheme n => existsb (Pos.eqb n) blk | _ => false end.
Definition outside (blk : list positive) (m : mark) : bool :=
  match m with scheme n => negb (existsb (Pos.eqb n) blk) | _ => false end.

(** "∃ c : A, with these marks" and "∀ Π (with these marks), s carries R".
    The parameters are the entries that Π adds to the base; a clause without
    parameters is a parameter-free mark clause. *)
Record ex_clause := mk_ex { ex_type : Ty K; ex_marks : list mark }.
Record all_clause := mk_all { params : list (Ty K * list mark); subject : Tm K; concludes : mark }.
Record decl := mk_decl { exs : list ex_clause; alls : list all_clause }.

Definition ex_ok p c := negb (ty_mentions p (ex_type c)).
Definition all_ok p c :=
  forallb (fun '(A, ms) => negb (ty_mentions p A || marks_mention p ms)) (params c) &&
  negb (tm_mentions p (subject c)).
Definition decl_ok p d := forallb (ex_ok p) (exs d) && forallb (all_ok p) (alls d).
(** A block is a strongly connected component of the declarations, given whole:
    [block_ok] looks for the names of the block only and does not check that other
    names were declared earlier. Mutual schemes split over two calls would pass.
    Finding the components and the scope of names belong to the declaration checker. *)
Definition block_ok (b : list (positive * decl)) : bool :=
  forallb (fun '(_, d) => decl_ok (in_block (map fst b)) d) b.

(** (S-intro) and certificates may conclude a scheme only if it has no
    ∀-clause with parameters. They then owe evidence for every mark that a
    clause asks for: the marks of the ∃-clauses, whose cells they supply, and
    the parameter-free mark clauses "s carries R", which have no cell.
    [owed d] lists them, and is [None] if the scheme cannot be concluded. *)
Definition no_params (d : decl) : bool :=
  forallb (fun c => match params c with [] => true | _ => false end) (alls d).
Inductive owed_at := at_cell (i : nat) (m : mark) | at_term (s : Tm K) (m : mark).
Definition owed (d : decl) : option (list owed_at) :=
  if no_params d then
    Some (concat (map (fun '(i, c) => map (at_cell i) (ex_marks c)) (combine (seq 0 (length (exs d))) (exs d)))
          ++ map (fun c => at_term (subject c) (concludes c)) (alls d))
  else None.

(** (PROP) asks that these schemes be properties: the marks of the ∃-clauses
    and the conclusion of every ∀-clause, with or without parameters. *)
Definition prop_needs (d : decl) : list mark := flat_map ex_marks (exs d) ++ map concludes (alls d).

(** (S-coh₁) chooses a cell for each ∃-clause and supplies nothing else. So the
    scheme may have no ∀-clause at all: with parameters or without, such a
    clause has no cell and would be claimed for free. The same is asked of every
    scheme that a clause names, in its marks or its type, inside formers too;
    [done] lists the schemes already accepted. This is the part of the generic
    check that reads the declaration only. The rule also asks that the cells
    can be chosen as coherences at the generic identity. *)
Definition coh1_ok (done : list positive) (b : list (positive * decl)) : bool :=
  forallb (fun '(_, d) =>
    match alls d with [] => true | _ => false end &&
    forallb (fun c => let p := outside (map fst b ++ done) in
      negb (ty_mentions p (ex_type c) || marks_mention p (ex_marks c))) (exs d)) b.
End Check.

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

(** * Why: the declaration [curry] has no towers *)

(** Whatever family [X] interprets P, if P-evidence for t is the same thing as
    a function from the instances (y, c, e, p) of the parameters, with e : [Inv2 c]
    the mark `inv` on c, to evidence that t is [Good], then every cell is Good.
    [move] carries Good along marked cells only. Only the logical equivalence is used,
    so this covers the product reading and the natural one. *)
Theorem no_self_marking (Cell : Type) (R : Cell -> Cell -> Type)
  (Inv2 : forall y t, R y t -> Type) (Good : Cell -> Type)
  (refl : forall t, R t t) (refl_inv : forall t, Inv2 t t (refl t))
  (move : forall y t (c : R y t), Inv2 y t c -> Good y -> Good t)
  (X : Cell -> Type)
  (out : forall t, X t -> forall y, X y -> forall c : R y t, Inv2 y t c -> Good t)
  (into : forall t, (forall y, X y -> forall c : R y t, Inv2 y t c -> Good t) -> X t) :
  forall t, Good t.
Proof.
  intros t.
  assert (good : forall y, X y -> Good y) by (intros y p; exact (out y p y p (refl y) (refl_inv y))).
  exact (good t (into t (fun y p c e => move y t c e (good y p)))).
Qed.

(** One direction is harmless: with [out] alone, the empty family is a model.
    The kernel has only [out] ((S-∀)), since ∀-clauses with parameters have no
    introduction rule. *)
Example only_out_is_harmless (Cell : Type) (R : Cell -> Cell -> Type)
  (Inv2 : forall y t, R y t -> Type) (Good : Cell -> Type) :
  let X := fun _ : Cell => Empty_set in
  forall t, X t -> forall y, X y -> forall c : R y t, Inv2 y t c -> Good t.
Proof. intros X t []. Qed.
