(* Executable recursion bounds for raw coherence evaluation. *)
From CaTTExp.Kernel Require Import Coherence OperationHeads.
Import ListNotations.

(* A newly generated reflexivity head has a variable-only annotation. The
   declaration levels allow room for those generated heads. *)
Definition coherence_annotation_rank (bound : ty -> nat) (D : list ty) (A : ty) : nat :=
  Nat.max (S (Nat.max (list_head_bound bound D) (bound A)))
          (2 + list_head_bound levels D).

Fixpoint coherence_type_heads (A : ty) : nat :=
  match A with
  | star => 0
  | maps inputs target =>
      Nat.max (list_head_bound coherence_term_heads inputs) (coherence_term_heads target)
  | cell _ _ B t u =>
      Nat.max (coherence_type_heads B) (Nat.max (coherence_term_heads t) (coherence_term_heads u))
  end
with coherence_term_heads (t : tm) : nat :=
  match t with
  | coh D A s =>
      Nat.max (coherence_annotation_rank coherence_type_heads D A) (list_head_bound coherence_term_heads s)
  | _ => 0
  end.

Definition coherence_template_rank := coherence_annotation_rank coherence_type_heads.

Inductive coherence_query :=
| eval_term (t : tm)
| eval_type (A : ty).

(* If the head rank stays the same, an evaluator call only enters a
   coherence argument or an endpoint. A closed annotation needs no depth
   here because evaluating it strictly decreases the head rank. *)
Fixpoint coherence_term_depth (t : tm) : nat :=
  match t with
  | coh _ _ s => S (list_head_bound coherence_term_depth s)
  | _ => 0
  end.

Definition coherence_type_depth (A : ty) : nat :=
  match A with
  | cell _ _ _ t u => S (Nat.max (coherence_term_depth t) (coherence_term_depth u))
  | _ => 0
  end.

Definition coherence_query_rank (q : coherence_query) : nat * nat :=
  match q with
  | eval_term t => (coherence_term_heads t, coherence_term_depth t)
  | eval_type A => (coherence_type_heads A, coherence_type_depth A)
  end.

(* An executable budget only needs the list of outcomes the evaluator
   actually explores. In particular it can use the list of complete traces. *)
Definition coherence_children (outcomes : list ty -> list state) (q : coherence_query) :
    list coherence_query :=
  match q with
  | eval_term (coh D A s) =>
      map (fun st => eval_type (sub_ty (kappa st) A)) (outcomes D) ++
        map eval_term (var 0 :: s)
  | eval_type (cell _ _ _ t u) => [eval_term t; eval_term u]
  | _ => []
  end.

Fixpoint coherence_fuel_by_size outcomes limit (previous : coherence_query -> nat)
    (size : nat) (q : coherence_query) : nat :=
  match size with
  | 0 => 0
  | S smaller =>
      S (list_head_bound (fun child =>
        if fst (coherence_query_rank child) <? limit then previous child
        else coherence_fuel_by_size outcomes limit previous smaller child)
        (coherence_children outcomes q))
  end.

Fixpoint coherence_fuel_by_rank outcomes limit (q : coherence_query) : nat :=
  match limit with
  | 0 => 0
  | S smaller =>
      coherence_fuel_by_size outcomes smaller (coherence_fuel_by_rank outcomes smaller)
        (S (snd (coherence_query_rank q))) q
  end.

Definition coherence_fuel outcomes q : nat :=
  coherence_fuel_by_rank outcomes (S (fst (coherence_query_rank q))) q.
